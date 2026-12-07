import os
import time
import math
import numpy as np
from numba import njit, prange
import torch
import torch.nn as nn
from torch.utils.data import TensorDataset, DataLoader

# ==============================================================================
# ЧАСТЬ 1/4: ГЕОМЕТРИЯ ДОСКИ И ДВИЖОК РУССКИХ ШАШЕК НА BITBOARDS (NUMBA @njit)
# ==============================================================================

NXT_SQ = np.full((32, 4), -1, dtype=np.int32)
SQ_TO_R = np.zeros(32, dtype=np.int32)
SQ_TO_C = np.zeros(32, dtype=np.int32)
R_C_TO_SQ = np.full((8, 8), -1, dtype=np.int32)

PST_W = np.zeros(32, dtype=np.int32)
PST_B = np.zeros(32, dtype=np.int32)
PST_K = np.zeros(32, dtype=np.int32)
PST_W_EG = np.zeros(32, dtype=np.int32)
PST_B_EG = np.zeros(32, dtype=np.int32)
PST_K_EG = np.zeros(32, dtype=np.int32)

def _init_geometry():
    idx = 0
    for r in range(8):
        for c in range(8):
            if ((r + c) & 1) == 1:
                SQ_TO_R[idx] = r
                SQ_TO_C[idx] = c
                R_C_TO_SQ[r, c] = idx
                idx += 1

    dr = (-1, -1, 1, 1)
    dc = (-1, 1, -1, 1)
    for sq in range(32):
        r, c = SQ_TO_R[sq], SQ_TO_C[sq]
        for d in range(4):
            nr, nc = r + dr[d], c + dc[d]
            if 0 <= nr <= 7 and 0 <= nc <= 7:
                NXT_SQ[sq, d] = R_C_TO_SQ[nr, nc]

        adv_w = 7 - r
        val = 200 + adv_w * 2
        if 3 <= r <= 4 and 2 <= c <= 5: val += 10
        if (c == 0 or c == 7) and r < 7: val -= 6
        if r == 7 and c == 2: val += 14
        if r == 7 and (c == 4 or c == 6): val += 8
        PST_W[sq] = val
        PST_W_EG[sq] = 215 + adv_w * 7 + (1 if adv_w >= 5 else 0) * (adv_w - 4) * 12

        adv_b = r
        val = 200 + adv_b * 2
        if 3 <= r <= 4 and 2 <= c <= 5: val += 10
        if (c == 0 or c == 7) and r > 0: val -= 6
        if r == 0 and c == 5: val += 14
        if r == 0 and (c == 1 or c == 3): val += 8
        PST_B[sq] = val
        PST_B_EG[sq] = 215 + adv_b * 7 + (1 if adv_b >= 5 else 0) * (adv_b - 4) * 12

        val = 650
        if 2 <= r <= 5 and 2 <= c <= 5: val += 14
        if r + c == 7: val += 36
        if abs(r - c) == 1: val += 18
        PST_K[sq] = val
        PST_K_EG[sq] = 730 + (55 if r + c == 7 else 0) + (28 if abs(r - c) == 1 else 0)

_init_geometry()

@njit(inline='always')
def popcnt32(x):
    x = x & 0xFFFFFFFF
    x = x - ((x >> 1) & 0x55555555)
    x = (x & 0x33333333) + ((x >> 2) & 0x33333333)
    return (((x + (x >> 4)) & 0x0F0F0F0F) * 0x01010101) >> 24

@njit
def _king_has_more_cap(sq, prev_dir, side, start_sq, wp, wk, bp, bk, vis_mask):
    my_all = (wp | wk) if side == 1 else (bp | bk)
    opp_all = (bp | bk) if side == 1 else (wp | wk)
    occ = (my_all | opp_all) & ~(np.int64(1) << start_sq)

    for d in range(4):
        if d == 3 - prev_dir:
            continue
        e_sq = NXT_SQ[sq, d]
        while e_sq != -1:
            bit_e = np.int64(1) << e_sq
            if (occ & bit_e) != 0:
                if (opp_all & bit_e) != 0 and (vis_mask & bit_e) == 0:
                    t_sq = NXT_SQ[e_sq, d]
                    if t_sq != -1 and (occ & (np.int64(1) << t_sq)) == 0:
                        return True
                break
            e_sq = NXT_SQ[e_sq, d]
    return False

@njit
def _search_cap(sq, is_king, cap_len, prev_dir, side, start_sq, wp, wk, bp, bk,
                vis_mask, cap_mask, out_fr, out_to, out_cap, out_cnt, max_moves):
    if cap_len >= 8:
        if out_cnt[0] < max_moves:
            idx = out_cnt[0]
            out_fr[idx] = start_sq
            out_to[idx] = sq
            out_cap[idx] = cap_mask
            out_cnt[0] = idx + 1
        return

    my_all = (wp | wk) if side == 1 else (bp | bk)
    opp_all = (bp | bk) if side == 1 else (wp | wk)
    occ = (my_all | opp_all) & ~(np.int64(1) << start_sq)
    found = False

    for d in range(4):
        if cap_len > 0 and d == 3 - prev_dir:
            continue
        if not is_king:
            e_sq = NXT_SQ[sq, d]
            if e_sq != -1:
                bit_e = np.int64(1) << e_sq
                if (opp_all & bit_e) != 0 and (vis_mask & bit_e) == 0:
                    t_sq = NXT_SQ[e_sq, d]
                    if t_sq != -1 and (occ & (np.int64(1) << t_sq)) == 0:
                        found = True
                        nxt_k = False
                        new_cap = cap_mask | bit_e
                        if (side == 1 and t_sq < 4) or (side == -1 and t_sq >= 28):
                            nxt_k = True
                            new_cap |= (np.int64(1) << 32)
                        _search_cap(t_sq, nxt_k, cap_len + 1, d, side, start_sq,
                                    wp, wk, bp, bk, vis_mask | bit_e, new_cap,
                                    out_fr, out_to, out_cap, out_cnt, max_moves)
        else:
            e_sq = NXT_SQ[sq, d]
            while e_sq != -1:
                bit_e = np.int64(1) << e_sq
                if (occ & bit_e) != 0:
                    if (opp_all & bit_e) != 0 and (vis_mask & bit_e) == 0:
                        new_vis = vis_mask | bit_e
                        has_branch = False
                        t_sq = NXT_SQ[e_sq, d]
                        while t_sq != -1 and (occ & (np.int64(1) << t_sq)) == 0:
                            if _king_has_more_cap(t_sq, d, side, start_sq, wp, wk, bp, bk, new_vis):
                                has_branch = True
                                break
                            t_sq = NXT_SQ[t_sq, d]

                        t_sq = NXT_SQ[e_sq, d]
                        while t_sq != -1 and (occ & (np.int64(1) << t_sq)) == 0:
                            if (not has_branch) or _king_has_more_cap(t_sq, d, side, start_sq, wp, wk, bp, bk, new_vis):
                                found = True
                                _search_cap(t_sq, True, cap_len + 1, d, side, start_sq,
                                            wp, wk, bp, bk, new_vis, cap_mask | bit_e,
                                            out_fr, out_to, out_cap, out_cnt, max_moves)
                            t_sq = NXT_SQ[t_sq, d]
                    break
                e_sq = NXT_SQ[e_sq, d]

    if (not found) and cap_len > 0:
        if out_cnt[0] < max_moves:
            idx = out_cnt[0]
            out_fr[idx] = start_sq
            out_to[idx] = sq
            out_cap[idx] = cap_mask
            out_cnt[0] = idx + 1

@njit
def gen_moves(side, wp, wk, bp, bk, caps_only, out_fr, out_to, out_cap):
    max_moves = len(out_fr)
    out_cnt = np.zeros(1, dtype=np.int32)
    my_p = wp if side == 1 else bp
    my_k = wk if side == 1 else bk
    my_all = my_p | my_k
    occ = wp | wk | bp | bk

    for sq in range(32):
        bit = np.int64(1) << sq
        if (my_all & bit) != 0:
            is_k = (my_k & bit) != 0
            _search_cap(sq, is_k, 0, -1, side, sq, wp, wk, bp, bk, np.int64(0), np.int64(0),
                        out_fr, out_to, out_cap, out_cnt, max_moves)

    if out_cnt[0] > 0:
        return out_cnt[0], True
    if caps_only:
        return 0, False

    d_start = 0 if side == 1 else 2
    d_end = 2 if side == 1 else 4

    for sq in range(32):
        bit = np.int64(1) << sq
        if (my_p & bit) != 0:
            for d in range(d_start, d_end):
                nsq = NXT_SQ[sq, d]
                if nsq != -1 and (occ & (np.int64(1) << nsq)) == 0:
                    if out_cnt[0] < max_moves:
                        idx = out_cnt[0]
                        out_fr[idx] = sq
                        out_to[idx] = nsq
                        out_cap[idx] = np.int64(0)
                        out_cnt[0] = idx + 1
        elif (my_k & bit) != 0:
            for d in range(4):
                nsq = NXT_SQ[sq, d]
                while nsq != -1 and (occ & (np.int64(1) << nsq)) == 0:
                    if out_cnt[0] < max_moves:
                        idx = out_cnt[0]
                        out_fr[idx] = sq
                        out_to[idx] = nsq
                        out_cap[idx] = np.int64(0)
                        out_cnt[0] = idx + 1
                    nsq = NXT_SQ[nsq, d]

    return out_cnt[0], False

@njit(inline='always')
def make_move(side, fr, to, cap_mask, wp, wk, bp, bk):
    bit_fr = np.int64(1) << fr
    bit_to = np.int64(1) << to
    promo = (cap_mask & (np.int64(1) << 32)) != 0
    inv_cap = ~(cap_mask & np.int64(0xFFFFFFFF))

    if side == 1:
        bp &= inv_cap
        bk &= inv_cap
        if (wk & bit_fr) != 0 or to < 4 or promo:
            wp &= ~bit_fr
            wk = (wk & ~bit_fr) | bit_to
        else:
            wp = (wp & ~bit_fr) | bit_to
    else:
        wp &= inv_cap
        wk &= inv_cap
        if (bk & bit_fr) != 0 or to >= 28 or promo:
            bp &= ~bit_fr
            bk = (bk & ~bit_fr) | bit_to
        else:
            bp = (bp & ~bit_fr) | bit_to
    return wp, wk, bp, bk
# ==============================================================================
# ЧАСТЬ 2/4: УЧИТЕЛЬСКАЯ ОЦЕНКА ПОЗИЦИИ И АЛЬФА-БЕТА ПОИСК (NUMBA @njit)
# ==============================================================================

@njit
def eval_teacher(side, wp, wk, bp, bk):
    w_p_cnt = popcnt32(wp)
    w_k_cnt = popcnt32(wk)
    b_p_cnt = popcnt32(bp)
    b_k_cnt = popcnt32(bk)

    w_cnt = w_p_cnt + w_k_cnt
    b_cnt = b_p_cnt + b_k_cnt

    if w_cnt == 0:
        return -9500 * side
    if b_cnt == 0:
        return 9500 * side

    mg = 0
    eg = 0
    wr_sum = 0; wc_sum = 0
    br_sum = 0; bc_sum = 0
    w_mob = 0; b_mob = 0

    occ = wp | wk | bp | bk
    w_all = wp | wk
    b_all = bp | bk

    for sq in range(32):
        bit = np.int64(1) << sq
        if (occ & bit) == 0:
            continue
        r2 = SQ_TO_R[sq] * 2
        c2 = SQ_TO_C[sq] * 2

        n_ul = NXT_SQ[sq, 0]
        n_ur = NXT_SQ[sq, 1]
        n_dl = NXT_SQ[sq, 2]
        n_dr = NXT_SQ[sq, 3]

        if (wp & bit) != 0:
            wr_sum += r2; wc_sum += c2
            mg += PST_W[sq]; eg += PST_W_EG[sq]
            sup = 0
            if n_dl != -1 and (w_all & (np.int64(1) << n_dl)) != 0: sup += 1
            if n_dr != -1 and (w_all & (np.int64(1) << n_dr)) != 0: sup += 1
            mg += sup * 6; eg += sup * 3
            if n_ul != -1 and (occ & (np.int64(1) << n_ul)) == 0: w_mob += 1
            if n_ur != -1 and (occ & (np.int64(1) << n_ur)) == 0: w_mob += 1
            if n_ul != -1 and n_dr != -1:
                if (b_all & (np.int64(1) << n_ul)) != 0 and (occ & (np.int64(1) << n_dr)) == 0:
                    mg -= 65; eg -= 65
            if n_ur != -1 and n_dl != -1:
                if (b_all & (np.int64(1) << n_ur)) != 0 and (occ & (np.int64(1) << n_dl)) == 0:
                    mg -= 65; eg -= 65

        elif (bp & bit) != 0:
            br_sum += r2; bc_sum += c2
            mg -= PST_B[sq]; eg -= PST_B_EG[sq]
            sup = 0
            if n_ul != -1 and (b_all & (np.int64(1) << n_ul)) != 0: sup += 1
            if n_ur != -1 and (b_all & (np.int64(1) << n_ur)) != 0: sup += 1
            mg -= sup * 6; eg -= sup * 3
            if n_dl != -1 and (occ & (np.int64(1) << n_dl)) == 0: b_mob += 1
            if n_dr != -1 and (occ & (np.int64(1) << n_dr)) == 0: b_mob += 1
            if n_dl != -1 and n_ur != -1:
                if (w_all & (np.int64(1) << n_dl)) != 0 and (occ & (np.int64(1) << n_ur)) == 0:
                    mg += 65; eg += 65
            if n_dr != -1 and n_ul != -1:
                if (w_all & (np.int64(1) << n_dr)) != 0 and (occ & (np.int64(1) << n_ul)) == 0:
                    mg += 65; eg += 65

        elif (wk & bit) != 0:
            wr_sum += r2; wc_sum += c2
            mg += PST_K[sq]; eg += PST_K_EG[sq]
            if n_ul != -1 and (occ & (np.int64(1) << n_ul)) == 0: w_mob += 2
            if n_ur != -1 and (occ & (np.int64(1) << n_ur)) == 0: w_mob += 2
            if n_dl != -1 and (occ & (np.int64(1) << n_dl)) == 0: w_mob += 2
            if n_dr != -1 and (occ & (np.int64(1) << n_dr)) == 0: w_mob += 2

        else:
            br_sum += r2; bc_sum += c2
            mg -= PST_K[sq]; eg -= PST_K_EG[sq]
            if n_ul != -1 and (occ & (np.int64(1) << n_ul)) == 0: b_mob += 2
            if n_ur != -1 and (occ & (np.int64(1) << n_ur)) == 0: b_mob += 2
            if n_dl != -1 and (occ & (np.int64(1) << n_dl)) == 0: b_mob += 2
            if n_dr != -1 and (occ & (np.int64(1) << n_dr)) == 0: b_mob += 2

    mg += (w_mob - b_mob) * 5
    eg += (w_mob - b_mob) * 9

    tot_cnt = w_cnt + b_cnt
    w_mg = min(256, (tot_cnt * 256) // 24)
    w_eg = 256 - w_mg
    scr = (mg * w_mg + eg * w_eg) // 256

    if tot_cnt <= 8:
        eg_scale = min(12, ((9 - tot_cnt) * 12) // 6)
        wr_avg = wr_sum // w_cnt
        wc_avg = wc_sum // w_cnt
        br_avg = br_sum // b_cnt
        bc_avg = bc_sum // b_cnt
        dist = abs(br_avg - wr_avg) + abs(bc_avg - wc_avg)

        w_force = w_p_cnt + w_k_cnt * 3
        b_force = b_p_cnt + b_k_cnt * 3

        geo = 0
        if b_force > w_force:
            geo -= dist * 8
            geo -= (abs(wr_avg - 7) + abs(wc_avg - 7)) * 6
            for sq in range(32):
                if (bk & (np.int64(1) << sq)) != 0:
                    if SQ_TO_R[sq] + SQ_TO_C[sq] == 7:
                        geo -= 35
                    elif abs(SQ_TO_R[sq] - SQ_TO_C[sq]) == 1:
                        geo -= 18
        elif w_force > b_force:
            geo += dist * 8
            geo += (abs(br_avg - 7) + abs(bc_avg - 7)) * 6
            for sq in range(32):
                if (wk & (np.int64(1) << sq)) != 0:
                    if SQ_TO_R[sq] + SQ_TO_C[sq] == 7:
                        geo += 35
                    elif abs(SQ_TO_R[sq] - SQ_TO_C[sq]) == 1:
                        geo += 18

        scr += (geo * eg_scale) // 10

    return scr * side

@njit
def q_search(side, alpha, beta, wp, wk, bp, bk, depth):
    stand_pat = eval_teacher(side, wp, wk, bp, bk)
    if depth <= -4:
        return stand_pat
    if stand_pat >= beta:
        return beta
    if stand_pat > alpha:
        alpha = stand_pat

    fr = np.empty(44, dtype=np.int32)
    to = np.empty(44, dtype=np.int32)
    cap = np.empty(44, dtype=np.int64)
    cnt, _ = gen_moves(side, wp, wk, bp, bk, True, fr, to, cap)
    if cnt == 0:
        return stand_pat

    for i in range(cnt):
        nwp, nwk, nbp, nbk = make_move(side, fr[i], to[i], cap[i], wp, wk, bp, bk)
        score = -q_search(-side, -beta, -alpha, nwp, nwk, nbp, nbk, depth - 1)
        if score >= beta:
            return beta
        if score > alpha:
            alpha = score
    return alpha

@njit
def alpha_beta(side, depth, alpha, beta, wp, wk, bp, bk):
    if depth <= 0:
        return q_search(side, alpha, beta, wp, wk, bp, bk, 0)

    fr = np.empty(44, dtype=np.int32)
    to = np.empty(44, dtype=np.int32)
    cap = np.empty(44, dtype=np.int64)
    cnt, _ = gen_moves(side, wp, wk, bp, bk, False, fr, to, cap)

    if cnt == 0:
        return -9000 - depth * 10

    scores = np.zeros(cnt, dtype=np.int32)
    for i in range(cnt):
        s = popcnt32(cap[i]) * 200
        if (side == 1 and to[i] < 4) or (side == -1 and to[i] >= 28):
            s += 300
        scores[i] = s

    best_val = -99999
    for step in range(cnt):
        best_idx = step
        for j in range(step + 1, cnt):
            if scores[j] > scores[best_idx]:
                best_idx = j
        if best_idx != step:
            scores[step], scores[best_idx] = scores[best_idx], scores[step]
            fr[step], fr[best_idx] = fr[best_idx], fr[step]
            to[step], to[best_idx] = to[best_idx], to[step]
            cap[step], cap[best_idx] = cap[best_idx], cap[step]

        nwp, nwk, nbp, nbk = make_move(side, fr[step], to[step], cap[step], wp, wk, bp, bk)
        ext = 1 if cnt == 1 else 0
        val = -alpha_beta(-side, depth - 1 + ext, -beta, -alpha, nwp, nwk, nbp, nbk)
        if val > best_val:
            best_val = val
        if best_val > alpha:
            alpha = best_val
        if alpha >= beta:
            break

    return best_val

# ==============================================================================
# ЧАСТЬ 3/4: ГЕНЕРАТОР ТОЧНОЙ ОБУЧАЮЩЕЙ ВЫБОРКИ (ЧИСТЫЙ УЧИТЕЛЬ, БЕЗ ШУМА)
# ==============================================================================

@njit
def encode_board_128(wp, wk, bp, bk, out_vec):
    for i in range(128):
        out_vec[i] = 0.0
    for sq in range(32):
        bit = np.int64(1) << sq
        if (wp & bit) != 0:
            out_vec[sq] = 1.0
        elif (wk & bit) != 0:
            out_vec[32 + sq] = 1.0
        elif (bp & bit) != 0:
            out_vec[64 + sq] = 1.0
        elif (bk & bit) != 0:
            out_vec[96 + sq] = 1.0

@njit
def _place_random_pieces(count, is_king, min_sq, max_sq, occ, p_mask, k_mask):
    placed = 0
    tries = 0
    while placed < count and tries < 64:
        tries += 1
        sq = np.random.randint(min_sq, max_sq)
        bit = np.int64(1) << sq
        if (occ & bit) == 0:
            occ |= bit
            if is_king:
                k_mask |= bit
            else:
                p_mask |= bit
            placed += 1
    return occ, p_mask, k_mask

@njit(parallel=True)
def play_single_game_batch(batch_games, teacher_depth, seed_offset):
    max_per_game = 20
    X_buf = np.zeros((batch_games, max_per_game, 128), dtype=np.float32)
    Y_buf = np.zeros((batch_games, max_per_game), dtype=np.float32)
    counts = np.zeros(batch_games, dtype=np.int32)

    for g in prange(batch_games):
        fr = np.empty(44, dtype=np.int32)
        to = np.empty(44, dtype=np.int32)
        cap = np.empty(44, dtype=np.int64)
        local_cnt = 0

        np.random.seed(seed_offset + g * 1337)
        r_mode = g % 10

        wp = np.int64(0); wk = np.int64(0); bp = np.int64(0); bk = np.int64(0)
        occ = np.int64(0)

        if r_mode < 4:
            bp = np.int64(0x00000FFF)
            wp = np.int64(0xFFF00000)
            side = 1
            max_plies = 70
        elif r_mode < 8:
            nw_p = np.random.randint(2, 9)
            nb_p = min(9, max(1, nw_p + np.random.randint(-2, 3)))
            nw_k = 1 if np.random.randint(0, 5) == 0 else 0
            nb_k = 1 if np.random.randint(0, 5) == 0 else 0
            occ, wp, wk = _place_random_pieces(nw_p, False, 4, 32, occ, wp, wk)
            occ, wp, wk = _place_random_pieces(nw_k, True, 0, 32, occ, wp, wk)
            occ, bp, bk = _place_random_pieces(nb_p, False, 0, 28, occ, bp, bk)
            occ, bp, bk = _place_random_pieces(nb_k, True, 0, 32, occ, bp, bk)
            side = 1 if (g & 1) == 0 else -1
            max_plies = 45
        else:
            strong_b = (g % 2 == 0)
            n_strong = np.random.randint(2, 5)
            n_weak = np.random.randint(1, 3)
            if strong_b:
                occ, bp, bk = _place_random_pieces(n_strong, True, 0, 32, occ, bp, bk)
                occ, wp, wk = _place_random_pieces(n_weak, True, 0, 32, occ, wp, wk)
                side = -1
            else:
                occ, wp, wk = _place_random_pieces(n_strong, True, 0, 32, occ, wp, wk)
                occ, bp, bk = _place_random_pieces(n_weak, True, 0, 32, occ, bp, bk)
                side = 1
            max_plies = 35

        for ply in range(max_plies):
            cnt, _ = gen_moves(side, wp, wk, bp, bk, False, fr, to, cap)
            if cnt == 0:
                break

            if r_mode < 4 and ply < 6:
                chosen = np.random.randint(0, cnt)
                wp, wk, bp, bk = make_move(side, fr[chosen], to[chosen], cap[chosen], wp, wk, bp, bk)
                side = -side
                continue

            best_idx = 0
            best_sc = -999999
            for i in range(cnt):
                nwp, nwk, nbp, nbk = make_move(side, fr[i], to[i], cap[i], wp, wk, bp, bk)
                sc = -alpha_beta(-side, 3, -99999, 99999, nwp, nwk, nbp, nbk)
                sc += np.random.randint(-15, 16)
                if sc > best_sc:
                    best_sc = sc
                    best_idx = i

            wp, wk, bp, bk = make_move(side, fr[best_idx], to[best_idx], cap[best_idx], wp, wk, bp, bk)
            side = -side

            _, next_must_cap = gen_moves(side, wp, wk, bp, bk, True, fr, to, cap)
            if (not next_must_cap) and (ply % 2 == 0) and local_cnt < max_per_game:
                val_black = alpha_beta(-1, teacher_depth, -99999, 99999, wp, wk, bp, bk)
                if val_black > 1000: val_black = 1000
                elif val_black < -1000: val_black = -1000

                encode_board_128(wp, wk, bp, bk, X_buf[g, local_cnt])
                Y_buf[g, local_cnt] = float(val_black)
                local_cnt += 1

        counts[g] = local_cnt

    total_samples = np.sum(counts)
    X_out = np.empty((total_samples, 128), dtype=np.float32)
    Y_out = np.empty(total_samples, dtype=np.float32)
    pos = 0
    for g in range(batch_games):
        c = counts[g]
        for j in range(c):
            X_out[pos] = X_buf[g, j]
            Y_out[pos] = Y_buf[g, j]
            pos += 1

    return X_out, Y_out

def generate_dataset_with_progress(total_games=5000, teacher_depth=6):
    print("[1/3] Компиляция Numba JIT и прогрев ядра...")
    t0 = time.time()
    play_single_game_batch(2, 2, 42)
    print(f"      JIT готов за {time.time() - t0:.2f} сек.")

    print(f"[2/3] Генерация {total_games} партий (глубина учителя = {teacher_depth})...")
    batch_size = 500
    num_batches = math.ceil(total_games / batch_size)
    X_list = []
    Y_list = []
    t_start = time.time()

    for b in range(num_batches):
        cur_games = min(batch_size, total_games - b * batch_size)
        xb, yb = play_single_game_batch(cur_games, teacher_depth, 10000 + b * 997)
        X_list.append(xb)
        Y_list.append(yb)

        done = min(total_games, (b + 1) * batch_size)
        pct = (done / total_games) * 100.0
        elapsed = time.time() - t_start
        total_pos = sum(len(x) for x in X_list)
        print(f"\r      Прогресс генерации: {pct:6.2f}% ({done}/{total_games} партий | {total_pos} позиций | {elapsed:.1f}с)", end="", flush=True)

    print()
    X_all = np.vstack(X_list)
    Y_all = np.concatenate(Y_list)
    print(f"      Готово! Собрано {len(X_all)} позиций за {time.time() - t_start:.1f} сек.")
    return X_all, Y_all
# ==============================================================================
# ЧАСТЬ 4/4: QUANTIZED NNUE (PYTORCH), БОЕВОЕ ОБУЧЕНИЕ И КОМПАКТНЫЙ ЭКСПОРТ
# ==============================================================================

QA = 64.0
QB = 64.0
SCALE = 256.0

class QuantizedNNUE(nn.Module):
    def __init__(self, in_features=128, hidden_size=32):
        super().__init__()
        self.fc1 = nn.Linear(in_features, hidden_size)
        self.fc2 = nn.Linear(hidden_size, 1)

        nn.init.normal_(self.fc1.weight, mean=0.0, std=0.12)
        nn.init.constant_(self.fc1.bias, 0.25)
        nn.init.normal_(self.fc2.weight, mean=0.0, std=0.12)
        nn.init.zeros_(self.fc2.bias)

    def forward(self, x):
        w1_q = torch.clamp(torch.round(self.fc1.weight * QA), -127, 127) / QA
        b1_q = torch.clamp(torch.round(self.fc1.bias * QA), -32767, 32767) / QA
        w1 = self.fc1.weight + (w1_q - self.fc1.weight).detach()
        b1 = self.fc1.bias + (b1_q - self.fc1.bias).detach()

        h = torch.nn.functional.linear(x, w1, b1)
        h = torch.clamp(h, 0.0, 127.0 / QA)

        w2_q = torch.clamp(torch.round(self.fc2.weight * QB), -127, 127) / QB
        b2_q = torch.clamp(torch.round(self.fc2.bias * QA * QB), -2147483647, 2147483647) / (QA * QB)
        w2 = self.fc2.weight + (w2_q - self.fc2.weight).detach()
        b2 = self.fc2.bias + (b2_q - self.fc2.bias).detach()

        out = torch.nn.functional.linear(h, w2, b2) * SCALE
        return out.squeeze(-1)

def _eval_pico_int(x_vec, w1_int, b1_int, w2_int, b2_int):
    acc = b1_int.copy()
    for feat in range(128):
        if x_vec[feat] > 0.5:
            acc += w1_int[feat]
    act = np.clip(acc, 0, 127)
    return (int(np.dot(act, w2_int)) + b2_int) >> 12

def train_and_export(X, Y, epochs=90, batch_size=1024, lr=0.0025, out_file="nnue_data.bas"):
    print(f"[3/3] Обучение Quantized NNUE (128 -> 32 -> 1) на {len(X)} позициях...")
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")

    perm = np.random.permutation(len(X))
    X = X[perm]
    Y = Y[perm]
    split = int(len(X) * 0.9)

    train_ds = TensorDataset(torch.from_numpy(X[:split]), torch.from_numpy(Y[:split]))
    val_ds = TensorDataset(torch.from_numpy(X[split:]), torch.from_numpy(Y[split:]))

    train_loader = DataLoader(train_ds, batch_size=batch_size, shuffle=True)
    val_loader = DataLoader(val_ds, batch_size=batch_size * 2, shuffle=False)

    model = QuantizedNNUE(128, 32).to(device)
    optimizer = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-5)
    scheduler = torch.optim.lr_scheduler.CosineAnnealingLR(optimizer, T_max=epochs, eta_min=1e-4)
    criterion = nn.HuberLoss(delta=50.0)

    t_start = time.time()
    best_val_mae = 999999.0
    best_state = None

    for epoch in range(1, epochs + 1):
        model.train()
        train_loss = 0.0
        for bx, by in train_loader:
            bx, by = bx.to(device), by.to(device)
            optimizer.zero_grad()
            pred = model(bx)
            loss = criterion(pred, by)
            loss.backward()
            optimizer.step()
            train_loss += loss.item() * len(bx)

        scheduler.step()
        train_loss /= len(train_ds)

        model.eval()
        val_mae = 0.0
        with torch.no_grad():
            for bx, by in val_loader:
                bx, by = bx.to(device), by.to(device)
                pred = model(bx)
                val_mae += torch.abs(pred - by).sum().item()
        val_mae /= len(val_ds)

        if val_mae < best_val_mae:
            best_val_mae = val_mae
            best_state = {k: v.cpu().clone() for k, v in model.state_dict().items()}

        pct = (epoch / epochs) * 100.0
        elapsed = time.time() - t_start
        print(f"\r      Обучение: {pct:6.2f}% (Эпоха {epoch:2d}/{epochs} | Loss: {train_loss:6.1f} | Val MAE: {val_mae:5.1f} сп | {elapsed:.1f}с)", end="", flush=True)

    print(f"\n      Лучшая ошибка на валидации (MAE): {best_val_mae:.1f} сантипешек.")
    model.load_state_dict(best_state)
    model.cpu()
    model.eval()

    w1_int = np.clip(np.round(model.fc1.weight.detach().numpy().T * QA), -127, 127).astype(np.int32)
    b1_int = np.clip(np.round(model.fc1.bias.detach().numpy() * QA), -32767, 32767).astype(np.int32)
    w2_int = np.clip(np.round(model.fc2.weight.detach().numpy().flatten() * QB * SCALE), -32767, 32767).astype(np.int32)
    b2_int = int(np.round(model.fc2.bias.detach().numpy()[0] * QA * QB * SCALE))

    print("      Контрольный тест понимания материальной ценности (взгляд черных):")
    v = np.zeros(128, dtype=np.float32)

    encode_board_128(np.int64(0xFFF00000), np.int64(0), np.int64(0x00000FFF), np.int64(0), v)
    print(f"        1. Стартовая позиция (равенство):      {_eval_pico_int(v, w1_int, b1_int, w2_int, b2_int):+d}")

    encode_board_128(np.int64(0xFFE00000), np.int64(0), np.int64(0x00000FFF), np.int64(0), v)
    print(f"        2. У черных +1 лишняя шашка:           {_eval_pico_int(v, w1_int, b1_int, w2_int, b2_int):+d}")

    encode_board_128(np.int64(0xFFF00000), np.int64(0), np.int64(0x000007FF), np.int64(0), v)
    print(f"        3. У черных -1 шашка (не хватает):     {_eval_pico_int(v, w1_int, b1_int, w2_int, b2_int):+d}")

    encode_board_128(np.int64(0x00100000), np.int64(0), np.int64(0), np.int64(0x00000010), v)
    print(f"        4. Черная дамка против белой шашки:    {_eval_pico_int(v, w1_int, b1_int, w2_int, b2_int):+d}")

    encode_board_128(np.int64(0), np.int64(0x00100000), np.int64(0x00000010), np.int64(0), v)
    print(f"        5. Черная шашка против белой дамки:    {_eval_pico_int(v, w1_int, b1_int, w2_int, b2_int):+d}")

    with open(out_file, "w", encoding="utf-8") as f:
        f.write("NNUEData:\n")
        for feat in range(128):
            row = w1_int[feat]
            f.write("DATA " + ", ".join(str(x) for x in row) + "\n")
        f.write("DATA " + ", ".join(str(x) for x in b1_int) + "\n")
        f.write("DATA " + ", ".join(str(x) for x in w2_int) + "\n")
        f.write(f"DATA {b2_int}\n")

    print(f"      Веса успешно сохранены в '{out_file}' (131 строка DATA, {os.path.getsize(out_file)} байт).")

if __name__ == "__main__":
    X_data, Y_data = generate_dataset_with_progress(total_games=30000, teacher_depth=6)
    train_and_export(X_data, Y_data, epochs=90, batch_size=1024, lr=0.0025, out_file="nnue_data.bas")