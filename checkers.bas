CLEAR
OPTION EXPLICIT
OPTION DEFAULT INTEGER

CONST ColrBG     = RGB(0, 0, 0)
CONST ColrPanel  = RGB(0, 18, 8)
CONST ColrDarkSq = RGB(0, 32, 14)
CONST ColrBright = RGB(40, 255, 110)
CONST ColrMid    = RGB(20, 170, 70)
CONST ColrDim    = RGB(10, 85, 35)
CONST ColrErrFg  = RGB(255, 60, 60)
CONST ColrErrBg  = RGB(45, 0, 0)

CONST BX = 10
CONST BY = 26
CONST SQ = 33

CONST MAX_STK    = 36
CONST MAX_MOV    = 44
CONST MAX_CAP    = 8
CONST AI_TIME_MS = 4000
CONST TT_MASK    = 8191

CONST MAX_BOOK_MOV = 1

DIM board(7, 7), cellFlag(7, 7)
DIM aiBoard(64)
DIM nxtSq(255)
DIM dr(3), dc(3)
dr(0) = -1 : dc(0) = -1
dr(1) = -1 : dc(1) =  1
dr(2) =  1 : dc(2) = -1
dr(3) =  1 : dc(3) =  1

DIM histW(MAX_BOOK_MOV), histB(MAX_BOOK_MOV)

DIM mFrR(MAX_MOV), mFrC(MAX_MOV), mToR(MAX_MOV), mToC(MAX_MOV)
DIM mStepR(MAX_MOV), mStepC(MAX_MOV), mStepCapR(MAX_MOV), mStepCapC(MAX_MOV), mStepPromo(MAX_MOV), mStepDir(MAX_MOV)
DIM mCapCnt(MAX_MOV), mCapR(MAX_CAP), mCapC(MAX_CAP), mPromo(MAX_MOV)
DIM aiPathR(MAX_CAP), aiPathC(MAX_CAP), aiPathPromo(MAX_CAP)
DIM mCount, mustCapture

DIM sMove(MAX_STK, MAX_MOV), sCaps(MAX_STK, MAX_MOV)
DIM sCnt(MAX_STK), sMust(MAX_STK)
DIM uPiece(MAX_STK), uCapType(MAX_STK, MAX_CAP), uHash(MAX_STK)
DIM abI(MAX_STK), abVal(MAX_STK), abBest(MAX_STK), abExt(MAX_STK), abRed(MAX_STK), abAlpha(MAX_STK), abBeta(MAX_STK), abOrigA(MAX_STK), abBestMv(MAX_STK), abTtIdx(MAX_STK)
DIM abDepth(MAX_STK), abSide(MAX_STK), abState(MAX_STK), abIsQ(MAX_STK)
DIM scBitM(MAX_CAP + 2), bitM(63)

DIM k1Mv(MAX_STK), k2Mv(MAX_STK)

DIM ttHash(TT_MASK), ttData(TT_MASK)
DIM zob(4, 63), zobSide, curHash
DIM pstW(63), pstB(63), pstK(63)
DIM pstWEG(63), pstBEG(63), pstKEG(63)
DIM nUL(63), nUR(63), nDL(63), nDR(63)
DIM dkR2(31), dkC2(31)
DIM egScaleTbl(24), wMgTbl(24), wEgTbl(24)

DIM chainVisMask, visMask
DIM tCapR(MAX_CAP), tCapC(MAX_CAP)
DIM tPathR(MAX_CAP), tPathC(MAX_CAP), tPathPromo(MAX_CAP)
DIM gSide, gStartR, gStartC, gStartSq, gDepth, trackRootStep
DIM findTargetMove, findTargetCaps, foundTargetMove

DIM scDir(MAX_CAP + 2)
DIM scFound(MAX_CAP + 2), scNxtK(MAX_CAP + 2), scNxtP(MAX_CAP + 2), scBranch(MAX_CAP + 2), scStepP(MAX_CAP + 2)

DIM aiDeadline
DIM aiAbort, curIterD, nodesCount, pvBestMv, ttBestMv
DIM ttD, ttDat, ttFlag, ttVal
DIM dkR(31), dkC(31), dkSq(31)
DIM gmIdx, gmR, gmC, gmSq, gmP, gmDir, gmNsq, gmPromo, gmIsK
DIM mmK, mmPiece, mmMv, mmCaps, mmSq, mmCapCnt, mmCapP
DIM umK, umMv, umCaps, umSq, umCapCnt
DIM ebIdx, ebSq, ebP, ebMg, ebEg, ebScr, ebWCnt, ebBCnt, ebWK, ebBK, ebWR, ebWC, ebBR, ebBC, ebWMob, ebBMob, ebSup
DIM ebTotCnt, ebEgScale, ebEgGeo
DIM curR, curC, oldR, oldC, selR, selC, hasSel, inChain, chainPrevDir
DIM turn, gameOver, winner, moveNum
DIM switched, chosenIdx, needFullRedraw, nextStepLeft
DIM k$ LENGTH 8, kAsc, i, dirI, clrR, clrC, sndOk
SUB InitTables
  LOCAL r, c, sq, nr, nc, dir, p, seed, adv, val, dkIdx
  aiBoard(64) = 99
  dkIdx = 0
  seed = 104729
  FOR sq = 0 TO 63
    bitM(sq) = 1 << sq
  NEXT sq
  FOR p = 0 TO 4
    FOR sq = 0 TO 63
      seed = (seed * 1664525 + 1013904223) AND 2147483647
      zob(p, sq) = (seed << 32) OR ((seed * 22695477 + 1) AND 4294967295)
    NEXT sq
  NEXT p
  zobSide = 651843291847291043

  FOR r = 0 TO 7
    FOR c = 0 TO 7
      sq = r * 8 + c
      FOR dir = 0 TO 3
        nr = r + dr(dir)
        nc = c + dc(dir)
        IF nr >= 0 AND nr <= 7 AND nc >= 0 AND nc <= 7 THEN
          nxtSq(sq * 4 + dir) = nr * 8 + nc
        ELSE
          nxtSq(sq * 4 + dir) = 64
        ENDIF
      NEXT dir

      adv = 7 - r
      val = 200 + adv * 2
      IF r >= 3 AND r <= 4 AND c >= 2 AND c <= 5 THEN val = val + 10
      IF (c = 0 OR c = 7) AND r < 7 THEN val = val - 6
      IF r = 7 AND c = 2 THEN val = val + 14
      IF r = 7 AND c = 6 THEN val = val + 8
      IF r = 7 AND c = 4 THEN val = val + 8
      pstW(sq) = val
      pstWEG(sq) = 215 + adv * 7 + (adv >= 5) * (adv - 4) * 12

      adv = r
      val = 200 + adv * 2
      IF r >= 3 AND r <= 4 AND c >= 2 AND c <= 5 THEN val = val + 10
      IF (c = 0 OR c = 7) AND r > 0 THEN val = val - 6
      IF r = 0 AND c = 5 THEN val = val + 14
      IF r = 0 AND c = 1 THEN val = val + 8
      IF r = 0 AND c = 3 THEN val = val + 8
      pstB(sq) = val
      pstBEG(sq) = 215 + adv * 7 + (adv >= 5) * (adv - 4) * 12

      val = 650
      IF r >= 2 AND r <= 5 AND c >= 2 AND c <= 5 THEN val = val + 14
      IF r + c = 7 THEN val = val + 32
      IF ABS(r - c) = 1 THEN val = val + 16
      pstK(sq) = val
      pstKEG(sq) = 720 + (r + c = 7) * 45 + (ABS(r - c) = 1) * 24

      IF ((r + c) AND 1) = 1 THEN
        dkR(dkIdx) = r
        dkC(dkIdx) = c
        dkSq(dkIdx) = sq
        dkIdx = dkIdx + 1
      ENDIF
    NEXT c
  NEXT r

  FOR sq = 0 TO 63
    nUL(sq) = nxtSq(sq * 4)
    nUR(sq) = nxtSq(sq * 4 + 1)
    nDL(sq) = nxtSq(sq * 4 + 2)
    nDR(sq) = nxtSq(sq * 4 + 3)
  NEXT sq

  FOR dkIdx = 0 TO 31
    dkR2(dkIdx) = dkR(dkIdx) * 2
    dkC2(dkIdx) = dkC(dkIdx) * 2
  NEXT dkIdx

  FOR p = 0 TO 24
    IF p < 9 THEN
      val = (9 - p) * 10 \ 7
      IF val > 10 THEN val = 10
      egScaleTbl(p) = val
    ELSE
      egScaleTbl(p) = 0
    ENDIF
    val = (p * 256) \ 24
    IF val > 256 THEN val = 256
    wMgTbl(p) = val
    wEgTbl(p) = 256 - val
  NEXT p
END SUB

SUB SyncBoardTo1D
  LOCAL idx
  aiBoard(64) = 99
  FOR idx = 0 TO 31
    aiBoard(dkSq(idx)) = board(dkR(idx), dkC(idx))
  NEXT idx
END SUB

FUNCTION ComputeHash()
  LOCAL idx, p, h
  h = 0
  FOR idx = 0 TO 31
    p = aiBoard(dkSq(idx))
    IF p <> 0 THEN h = h XOR zob(p + 2, dkSq(idx))
  NEXT idx
  ComputeHash = h
END FUNCTION

InitTables
InitSound
CLS ColrBG
FRAMEBUFFER CREATE
FRAMEBUFFER WRITE F
SUB InitSound
  sndOk = 0
  ON ERROR SKIP 1
  PLAY STOP
  ON ERROR SKIP 1
  PLAY BBC ENVELOPE 1, 1, 0,0,0, 0,0,0, 127, -35, 0, -127, 60, 0
  IF MM.ERRNO = 0 THEN
    ON ERROR SKIP 1
    PLAY BBC ENVELOPE 2, 1, 0,0,0, 0,0,0, 127, -15, 0, -127, 40, 0
    ON ERROR SKIP 1
    PLAY VOLUME 85, 85
    sndOk = 1
  ENDIF
END SUB

SUB ExitGame
  PLAY STOP
  FRAMEBUFFER CLOSE
  CLS ColrBG
  PAUSE 150
  RUN "explorer.bas"
END SUB

SUB PlaySfx(sfxId)
  IF sndOk = 0 THEN EXIT SUB
  ON ERROR SKIP 99
  SELECT CASE sfxId
    CASE 0
      PLAY BBC SOUND &H11, 2, 110, 1
    CASE 1
      PLAY BBC SOUND &H11, 1, 180, 2
    CASE 2
      PLAY BBC SOUND &H10, (-4), 6, 1
      PLAY BBC SOUND &H11, 1, 140, 2
    CASE 3
      PLAY BBC SOUND &H10, (-5), 4, 2
      PLAY BBC SOUND &H11, 2, 75, 3
    CASE 4
      PLAY BBC SOUND &H12, 1, 150, 2
      PLAY BBC SOUND 2, 1, 190, 2
      PLAY BBC SOUND 3, 1, 230, 4
    CASE 5
      PLAY BBC SOUND &H11, 2, 55, 3
    CASE 6
      PLAY BBC SOUND &H12, 2, 130, 3
      PLAY BBC SOUND 2, 2, 165, 3
      PLAY BBC SOUND 3, 2, 195, 5
    CASE 7
      PLAY BBC SOUND &H12, 2, 95, 4
      PLAY BBC SOUND 2, 2, 75, 6
  END SELECT
  ON ERROR ABORT
END SUB

SUB DrawHeader
  BOX 0, 0, 320, 320, 1, ColrDim, ColrBG
  BOX 0, 0, 320, 18, 0, ColrMid, ColrMid
  TEXT 8, 9, "> PICOCALC_CHK // GAME.SYS", "LM", 1, 1, ColrBG, ColrMid
  TEXT 312, 9, "[ESC] EXIT", "RM", 1, 1, ColrBG, ColrMid
END SUB

SUB UpdateStatusBar(msg$, col)
  BOX 4, 302, 312, 15, 1, ColrDim, ColrPanel
  TEXT 10, 309, "SYS> " + msg$, "LM", 1, 1, col, ColrPanel
  TEXT 310, 309, "[ENTER] GO", "RM", 1, 1, ColrMid, ColrPanel
END SUB

SUB InitBoard
  MATH SET 0, board()
  LOCAL r, c
  FOR r = 0 TO 7
    FOR c = 0 TO 7
      IF ((r + c) AND 1) = 1 THEN
        IF r <= 2 THEN board(r, c) = -1
        IF r >= 5 THEN board(r, c) =  1
      ENDIF
    NEXT c
  NEXT r
  chainVisMask = 0
  curR = 5 : curC = 0
  selR = -1 : selC = -1 : hasSel = 0 : inChain = 0 : chainPrevDir = -1
  turn = 1
  gameOver = 0 : winner = 0
  moveNum = 1
  needFullRedraw = 1
END SUB
SUB GenMoves(side, d, capsOnly)
  LOCAL dirStart, dirEnd
  sCnt(d) = 0
  sMust(d) = 0

  FOR gmIdx = 0 TO 31
    gmSq = dkSq(gmIdx)
    gmP = aiBoard(gmSq)
    IF gmP * side > 0 THEN
      gSide = side : gStartR = dkR(gmIdx) : gStartC = dkC(gmIdx) : gStartSq = gmSq : gDepth = d
      gmIsK = (gmP * side = 2)
      visMask = 0
      SearchCap(gmSq, gmIsK, 0, 0)
    ENDIF
  NEXT gmIdx

  IF sCnt(d) > 0 THEN
    sMust(d) = 1
    IF sCnt(d) > 1 AND trackRootStep = 0 THEN SortMoves(d)
    EXIT SUB
  ENDIF

  IF capsOnly = 1 THEN EXIT SUB

  IF side = 1 THEN
    dirStart = 0 : dirEnd = 1
  ELSE
    dirStart = 2 : dirEnd = 3
  ENDIF

  FOR gmIdx = 0 TO 31
    gmSq = dkSq(gmIdx)
    gmP = aiBoard(gmSq)
    IF gmP * side > 0 THEN
      gmIsK = (gmP * side = 2)
      IF gmIsK = 0 THEN
        FOR gmDir = dirStart TO dirEnd
          gmNsq = nxtSq(gmSq * 4 + gmDir)
          IF aiBoard(gmNsq) = 0 THEN
            gmPromo = 0
            IF (side = 1 AND gmNsq < 8) OR (side = -1 AND gmNsq > 55) THEN gmPromo = 1
            IF trackRootStep = 1 THEN
              tPathR(0) = gmNsq \ 8 : tPathC(0) = gmNsq AND 7 : tPathPromo(0) = gmPromo
            ENDIF
            AddMove(d, dkR(gmIdx), dkC(gmIdx), gmNsq \ 8, gmNsq AND 7, 0, gmPromo)
          ENDIF
        NEXT gmDir
      ELSE
        FOR gmDir = 0 TO 3
          gmNsq = nxtSq(gmSq * 4 + gmDir)
          DO WHILE aiBoard(gmNsq) = 0
            IF trackRootStep = 1 THEN
              tPathR(0) = gmNsq \ 8 : tPathC(0) = gmNsq AND 7 : tPathPromo(0) = 0
            ENDIF
            AddMove(d, dkR(gmIdx), dkC(gmIdx), gmNsq \ 8, gmNsq AND 7, 0, 0)
            gmNsq = nxtSq(gmNsq * 4 + gmDir)
          LOOP
        NEXT gmDir
      ENDIF
    ENDIF
  NEXT gmIdx

  IF sCnt(d) > 1 AND trackRootStep = 0 THEN SortMoves(d)
END SUB

SUB SearchCap(sq, isKing, capLen, promoFlag)
  LOCAL okDir, capP, eSq, tSq
  IF capLen >= MAX_CAP THEN
    AddMove(gDepth, gStartR, gStartC, sq \ 8, sq AND 7, capLen, promoFlag)
    EXIT SUB
  ENDIF

  scFound(capLen) = 0
  scDir(capLen) = 0
scLoop:
  IF scDir(capLen) > 3 THEN GOTO scEnd
  dirI = scDir(capLen)
  okDir = 1
  IF capLen = 0 THEN
    IF inChain = 1 THEN
      IF dirI = 3 - chainPrevDir THEN okDir = 0
    ENDIF
  ELSE
    IF dirI = 3 - scDir(capLen - 1) THEN okDir = 0
  ENDIF

  IF okDir = 1 THEN
    IF isKing = 0 THEN
      eSq = nxtSq(sq * 4 + dirI)
      capP = aiBoard(eSq)
      IF capP <> 99 AND capP * gSide < 0 THEN
        tSq = nxtSq(eSq * 4 + dirI)
        IF aiBoard(tSq) = 0 OR tSq = gStartSq THEN
          scBitM(capLen) = bitM(eSq)
          IF (visMask AND scBitM(capLen)) = 0 THEN
            scFound(capLen) = 1
            visMask = visMask OR scBitM(capLen)
            tCapR(capLen) = eSq \ 8 : tCapC(capLen) = eSq AND 7
            scNxtK(capLen) = 0 : scNxtP(capLen) = promoFlag : scStepP(capLen) = 0
            IF (gSide = 1 AND tSq < 8) OR (gSide = -1 AND tSq > 55) THEN
              scNxtK(capLen) = 1 : scNxtP(capLen) = 1 : scStepP(capLen) = 1
            ENDIF
            IF trackRootStep = 1 THEN
              tPathR(capLen) = tSq \ 8 : tPathC(capLen) = tSq AND 7 : tPathPromo(capLen) = scStepP(capLen)
            ENDIF
            SearchCap(tSq, scNxtK(capLen), capLen + 1, scNxtP(capLen))
            dirI = scDir(capLen)
            visMask = visMask AND (NOT scBitM(capLen))
          ENDIF
        ENDIF
      ENDIF
    ELSE
      eSq = nxtSq(sq * 4 + dirI)
      DO WHILE aiBoard(eSq) <> 99
        IF eSq <> gStartSq THEN
          capP = aiBoard(eSq)
          IF capP <> 0 THEN
            scBitM(capLen) = bitM(eSq)
            IF capP * gSide < 0 AND (visMask AND scBitM(capLen)) = 0 THEN
              visMask = visMask OR scBitM(capLen)
              scBranch(capLen) = 0
              tSq = nxtSq(eSq * 4 + dirI)
              DO WHILE aiBoard(tSq) = 0 OR tSq = gStartSq
                IF HasKingMoreCap(tSq, dirI) = 1 THEN scBranch(capLen) = 1
                tSq = nxtSq(tSq * 4 + dirI)
              LOOP

              tSq = nxtSq(eSq * 4 + dirI)
              DO WHILE aiBoard(tSq) = 0 OR tSq = gStartSq
                IF scBranch(capLen) = 0 OR HasKingMoreCap(tSq, dirI) = 1 THEN
                  scFound(capLen) = 1
                  tCapR(capLen) = eSq \ 8 : tCapC(capLen) = eSq AND 7
                  IF trackRootStep = 1 THEN
                    tPathR(capLen) = tSq \ 8 : tPathC(capLen) = tSq AND 7 : tPathPromo(capLen) = 0
                  ENDIF
                  SearchCap(tSq, 1, capLen + 1, promoFlag)
                  dirI = scDir(capLen)
                ENDIF
                tSq = nxtSq(tSq * 4 + dirI)
              LOOP
              visMask = visMask AND (NOT scBitM(capLen))
            ENDIF
            EXIT DO
          ENDIF
        ENDIF
        eSq = nxtSq(eSq * 4 + dirI)
      LOOP
    ENDIF
  ENDIF
  scDir(capLen) = scDir(capLen) + 1
  GOTO scLoop
scEnd:

  IF scFound(capLen) = 0 AND capLen > 0 THEN
    AddMove(gDepth, gStartR, gStartC, sq \ 8, sq AND 7, capLen, promoFlag)
  ENDIF
END SUB

FUNCTION HasKingMoreCap(sq, prevDir)
  LOCAL dir, eSq, tSq, capP
  HasKingMoreCap = 0
  FOR dir = 0 TO 3
    IF dir <> 3 - prevDir THEN
      eSq = nxtSq(sq * 4 + dir)
      DO WHILE aiBoard(eSq) <> 99
        IF eSq <> gStartSq THEN
          capP = aiBoard(eSq)
          IF (visMask AND bitM(eSq)) <> 0 THEN EXIT DO
          IF capP <> 0 THEN
            IF capP * gSide < 0 THEN
              tSq = nxtSq(eSq * 4 + dir)
              IF aiBoard(tSq) = 0 OR tSq = gStartSq THEN
                HasKingMoreCap = 1
                EXIT FUNCTION
              ENDIF
            ENDIF
            EXIT DO
          ENDIF
        ENDIF
        eSq = nxtSq(eSq * 4 + dir)
      LOOP
    ENDIF
  NEXT dir
END FUNCTION
SUB AddMove(d, fr, fc, tr, tc, capLen, promo)
  LOCAL idx, k, capsPacked, mv
  idx = sCnt(d)
  IF idx >= MAX_MOV THEN EXIT SUB
  IF capLen > MAX_CAP THEN capLen = MAX_CAP

  mv = (fr * 8 + fc) OR ((tr * 8 + tc) << 6) OR (capLen << 12) OR (promo << 16)
  sMove(d, idx) = mv

  capsPacked = 0
  FOR k = 0 TO capLen - 1
    capsPacked = capsPacked OR ((tCapR(k) * 8 + tCapC(k)) << (k * 6))
  NEXT k
  sCaps(d, idx) = capsPacked

  IF trackRootStep = 1 THEN
    mStepR(idx) = tPathR(0) : mStepC(idx) = tPathC(0)
    mStepPromo(idx) = tPathPromo(0) : mStepDir(idx) = scDir(0)
    IF capLen > 0 THEN
      mStepCapR(idx) = tCapR(0) : mStepCapC(idx) = tCapC(0)
    ELSE
      mStepCapR(idx) = -1 : mStepCapC(idx) = -1
    ENDIF
    IF findTargetMove > 0 AND (mv AND 131071) = findTargetMove AND capsPacked = findTargetCaps AND foundTargetMove = 0 THEN
      foundTargetMove = 1
      IF capLen = 0 THEN
        aiPathR(0) = tr : aiPathC(0) = tc : aiPathPromo(0) = promo
      ELSE
        FOR k = 0 TO capLen - 1
          aiPathR(k) = tPathR(k) : aiPathC(k) = tPathC(k) : aiPathPromo(k) = tPathPromo(k)
        NEXT k
      ENDIF
    ENDIF
  ENDIF
  sCnt(d) = idx + 1
END SUB

SUB SortMoves(d)
  LOCAL i, j, k, cnt, tmpMv, tmpCap, tmpScr, tr, tc, mv, caps, sq, capCnt, promo, mvFromTo
  cnt = sCnt(d)
  FOR i = 0 TO cnt - 1
    mv = sMove(d, i) AND 131071
    caps = sCaps(d, i)

    mvFromTo = mv AND 4095
    sq = (mv >> 6) AND 63 : tr = sq \ 8 : tc = sq AND 7
    capCnt = (mv >> 12) AND 15
    promo = (mv >> 16) AND 1

    tmpScr = 1000 + capCnt * 250 + promo * 400
    FOR k = 0 TO capCnt - 1
      sq = (caps >> (k * 6)) AND 63
      IF ABS(aiBoard(sq)) = 2 THEN tmpScr = tmpScr + 450
    NEXT k

    IF mv = ttBestMv THEN
      tmpScr = tmpScr + 5000
    ELSEIF d = 0 AND mv = pvBestMv THEN
      tmpScr = tmpScr + 5000
    ELSEIF capCnt = 0 THEN
      IF mvFromTo = k1Mv(d) THEN
        tmpScr = tmpScr + 150
      ELSEIF mvFromTo = k2Mv(d) THEN
        tmpScr = tmpScr + 120
      ENDIF
    ENDIF

    IF tr >= 3 AND tr <= 4 AND tc >= 2 AND tc <= 5 THEN tmpScr = tmpScr + 22
    IF tr + tc = 7 THEN tmpScr = tmpScr + 12
    sMove(d, i) = mv OR (tmpScr << 32)
  NEXT i

  FOR i = 1 TO cnt - 1
    tmpMv = sMove(d, i)
    tmpCap = sCaps(d, i)
    tmpScr = tmpMv >> 32
    j = i - 1
    DO
      IF j < 0 THEN EXIT DO
      IF (sMove(d, j) >> 32) >= tmpScr THEN EXIT DO
      sMove(d, j + 1) = sMove(d, j)
      sCaps(d, j + 1) = sCaps(d, j)
      j = j - 1
    LOOP
    sMove(d, j + 1) = tmpMv
    sCaps(d, j + 1) = tmpCap
  NEXT i
END SUB

SUB StoreKiller(d, mIdx)
  LOCAL mv, mvFromTo
  mv = sMove(d, mIdx)
  IF ((mv >> 12) AND 15) > 0 THEN EXIT SUB
  mvFromTo = mv AND 4095
  IF mvFromTo = k1Mv(d) THEN EXIT SUB
  k2Mv(d) = k1Mv(d)
  k1Mv(d) = mvFromTo
END SUB

SUB SyncPlayerMoves
  LOCAL i, mv, sq
  SyncBoardTo1D
  trackRootStep = 1 : findTargetMove = 0
  GenMoves(turn, 0, 0)
  trackRootStep = 0
  mCount = sCnt(0)
  mustCapture = sMust(0)
  FOR i = 0 TO mCount - 1
    mv = sMove(0, i)
    sq = mv AND 63 : mFrR(i) = sq \ 8 : mFrC(i) = sq AND 7
    sq = (mv >> 6) AND 63 : mToR(i) = sq \ 8 : mToC(i) = sq AND 7
    mCapCnt(i) = (mv >> 12) AND 15 : mPromo(i) = (mv >> 16) AND 1
  NEXT i
END SUB

SUB GenChainMoves(r, c)
  LOCAL i, isKing, mv, sq
  SyncBoardTo1D
  sCnt(0) = 0
  sMust(0) = 0
  gSide = 1 : gStartR = r : gStartC = c : gStartSq = r * 8 + c : gDepth = 0
  isKing = (ABS(board(r, c)) = 2)
  visMask = chainVisMask
  trackRootStep = 1 : findTargetMove = 0
  SearchCap(gStartSq, isKing, 0, 0)
  trackRootStep = 0
  mCount = sCnt(0)
  mustCapture = 1
  FOR i = 0 TO mCount - 1
    mv = sMove(0, i)
    sq = mv AND 63 : mFrR(i) = sq \ 8 : mFrC(i) = sq AND 7
    sq = (mv >> 6) AND 63 : mToR(i) = sq \ 8 : mToC(i) = sq AND 7
    mCapCnt(i) = (mv >> 12) AND 15 : mPromo(i) = (mv >> 16) AND 1
  NEXT i
END SUB
FUNCTION EvalBoard(side)
  LOCAL dist, wForce, bForce, sq, pUL, pUR, pDL, pDR
  ebMg = 0 : ebEg = 0 : ebWCnt = 0 : ebBCnt = 0 : ebWK = 0 : ebBK = 0
  ebWR = 0 : ebWC = 0 : ebBR = 0 : ebBC = 0 : ebWMob = 0 : ebBMob = 0

  FOR ebIdx = 0 TO 31
    sq = dkSq(ebIdx)
    ebP = aiBoard(sq)
    IF ebP <> 0 THEN
      pUL = aiBoard(nUL(sq))
      pUR = aiBoard(nUR(sq))
      pDL = aiBoard(nDL(sq))
      pDR = aiBoard(nDR(sq))
      IF ebP = 1 THEN
        ebWCnt = ebWCnt + 1 : ebWR = ebWR + dkR2(ebIdx) : ebWC = ebWC + dkC2(ebIdx)
        ebMg = ebMg + pstW(sq)
        ebEg = ebEg + pstWEG(sq)
        ebSup = (pDL > 0 AND pDL <> 99) + (pDR > 0 AND pDR <> 99)
        ebMg = ebMg + ebSup * 6
        ebEg = ebEg + ebSup * 3
        ebWMob = ebWMob + (pUL = 0) + (pUR = 0)
        IF (pUL < 0 AND pDR = 0) OR (pUR < 0 AND pDL = 0) THEN
          ebMg = ebMg - 65
          ebEg = ebEg - 65
        ENDIF
      ELSEIF ebP = -1 THEN
        ebBCnt = ebBCnt + 1 : ebBR = ebBR + dkR2(ebIdx) : ebBC = ebBC + dkC2(ebIdx)
        ebMg = ebMg - pstB(sq)
        ebEg = ebEg - pstBEG(sq)
        ebSup = (pUL < 0) + (pUR < 0)
        ebMg = ebMg - ebSup * 6
        ebEg = ebEg - ebSup * 3
        ebBMob = ebBMob + (pDL = 0) + (pDR = 0)
        IF (pDL > 0 AND pDL <> 99 AND pUR = 0) OR (pDR > 0 AND pDR <> 99 AND pUL = 0) THEN
          ebMg = ebMg + 65
          ebEg = ebEg + 65
        ENDIF
      ELSEIF ebP = 2 THEN
        ebWCnt = ebWCnt + 1 : ebWK = ebWK + 1
        ebMg = ebMg + pstK(sq)
        ebEg = ebEg + pstKEG(sq)
        ebWR = ebWR + dkR2(ebIdx) : ebWC = ebWC + dkC2(ebIdx)
      ELSE
        ebBCnt = ebBCnt + 1 : ebBK = ebBK + 1
        ebMg = ebMg - pstK(sq)
        ebEg = ebEg - pstKEG(sq)
        ebBR = ebBR + dkR2(ebIdx) : ebBC = ebBC + dkC2(ebIdx)
      ENDIF
    ENDIF
  NEXT ebIdx

  IF ebWCnt = 0 THEN EvalBoard = -9500 * side : EXIT FUNCTION
  IF ebBCnt = 0 THEN EvalBoard =  9500 * side : EXIT FUNCTION

  ebMg = ebMg + (ebWMob - ebBMob) * 5
  ebEg = ebEg + (ebWMob - ebBMob) * 8

  ebTotCnt = ebWCnt + ebBCnt
  ebScr = (ebMg * wMgTbl(ebTotCnt) + ebEg * wEgTbl(ebTotCnt)) \ 256

  IF ebTotCnt < 9 THEN
    ebEgScale = egScaleTbl(ebTotCnt)

    ebWR = ebWR \ ebWCnt : ebWC = ebWC \ ebWCnt
    ebBR = ebBR \ ebBCnt : ebBC = ebBC \ ebBCnt
    dist = ABS(ebBR - ebWR) + ABS(ebBC - ebWC)

    wForce = ebWCnt + ebWK * 2
    bForce = ebBCnt + ebBK * 2

    ebEgGeo = 0
    IF bForce > wForce THEN
      ebEgGeo = dist * 5
    ELSEIF wForce > bForce THEN
      ebEgGeo = -dist * 5
    ENDIF

    ebEgGeo = ebEgGeo - (ABS(ebWR - 7) + ABS(ebWC - 7)) * 4
    ebEgGeo = ebEgGeo + (ABS(ebBR - 7) + ABS(ebBC - 7)) * 4

    ebScr = ebScr + (ebEgGeo * ebEgScale) \ 10
  ENDIF

  EvalBoard = ebScr * side
END FUNCTION

SUB MakeMove(d, mIdx)
  mmMv = sMove(d, mIdx)
  mmCaps = sCaps(d, mIdx)
  uHash(d) = curHash

  mmSq = mmMv AND 63
  mmPiece = aiBoard(mmSq)
  uPiece(d) = mmPiece
  aiBoard(mmSq) = 0
  curHash = curHash XOR zob(mmPiece + 2, mmSq)

  mmCapCnt = (mmMv >> 12) AND 15
  FOR mmK = 0 TO mmCapCnt - 1
    mmSq = (mmCaps >> (mmK * 6)) AND 63
    mmCapP = aiBoard(mmSq)
    uCapType(d, mmK) = mmCapP
    aiBoard(mmSq) = 0
    curHash = curHash XOR zob(mmCapP + 2, mmSq)
  NEXT mmK

  IF ((mmMv >> 16) AND 1) = 1 THEN mmPiece = SGN(mmPiece) * 2
  mmSq = (mmMv >> 6) AND 63
  aiBoard(mmSq) = mmPiece
  curHash = curHash XOR zob(mmPiece + 2, mmSq) XOR zobSide
END SUB

SUB UnmakeMove(d, mIdx)
  umMv = sMove(d, mIdx)
  umCaps = sCaps(d, mIdx)

  umSq = (umMv >> 6) AND 63
  aiBoard(umSq) = 0

  umCapCnt = (umMv >> 12) AND 15
  FOR umK = 0 TO umCapCnt - 1
    umSq = (umCaps >> (umK * 6)) AND 63
    aiBoard(umSq) = uCapType(d, umK)
  NEXT umK

  umSq = umMv AND 63
  aiBoard(umSq) = uPiece(d)
  curHash = uHash(d)
END SUB
FUNCTION SearchAB(startD, depthLeft, alpha, beta, side)
  LOCAL d, retVal, ttSaveD
  d = startD
  abDepth(d) = depthLeft
  abAlpha(d) = alpha
  abBeta(d) = beta
  abSide(d) = side
  abState(d) = 0

NodeEnter:
  nodesCount = nodesCount + 1
  IF curIterD > 3 AND ((nodesCount AND 2047) = 0) THEN
    IF TIMER > aiDeadline THEN aiAbort = 1
  ENDIF
  IF aiAbort = 1 THEN retVal = EvalBoard(abSide(d)) : GOTO NodeExit
  IF d >= MAX_STK - 1 THEN retVal = EvalBoard(abSide(d)) : GOTO NodeExit

  abOrigA(d) = abAlpha(d)
  abIsQ(d) = 0
  ttBestMv = 0

  IF abDepth(d) > 0 THEN GOTO NormalNode

  abIsQ(d) = 1
  GenMoves(abSide(d), d, 1)
  IF sCnt(d) = 0 THEN retVal = EvalBoard(abSide(d)) : GOTO NodeExit
  abBest(d) = -99999
  abI(d) = 0
  GOTO MoveLoop

NormalNode:
  abTtIdx(d) = curHash AND TT_MASK
  IF ttHash(abTtIdx(d)) <> curHash THEN GOTO SkipTT
  ttDat = ttData(abTtIdx(d))
  ttD = (ttDat >> 36) AND 31
  ttFlag = (ttDat >> 34) AND 3
  ttVal = ((ttDat >> 17) AND 131071) - 65536
  ttBestMv = ttDat AND 131071
  IF ttD < abDepth(d) THEN GOTO SkipTT
  IF ttFlag = 1 THEN retVal = ttVal : GOTO NodeExit
  IF ttFlag = 2 AND ttVal > abAlpha(d) THEN abAlpha(d) = ttVal
  IF ttFlag = 3 AND ttVal < abBeta(d) THEN abBeta(d) = ttVal
  IF abAlpha(d) >= abBeta(d) THEN retVal = ttVal : GOTO NodeExit

SkipTT:
  GenMoves(abSide(d), d, 0)
  IF sCnt(d) = 0 THEN retVal = -8800 + d * 25 : GOTO NodeExit

  IF abDepth(d) = 1 AND sMust(d) = 0 AND ABS(abAlpha(d)) < 8000 THEN
    abVal(d) = EvalBoard(abSide(d))
    IF abVal(d) + 550 <= abAlpha(d) THEN retVal = abVal(d) : GOTO NodeExit
  ENDIF

  abExt(d) = 0
  IF sCnt(d) = 1 AND d < MAX_STK - 3 THEN abExt(d) = 1

  abBest(d) = -99999
  abBestMv(d) = sMove(d, 0) AND 131071
  abI(d) = 0

MoveLoop:
  IF abI(d) >= sCnt(d) THEN GOTO NodeDone

  IF abIsQ(d) = 0 THEN GOTO NormalMove
  mmMv = sMove(d, abI(d))
  mmCaps = sCaps(d, abI(d))
  uHash(d) = curHash
  mmSq = mmMv AND 63
  mmPiece = aiBoard(mmSq)
  uPiece(d) = mmPiece
  aiBoard(mmSq) = 0
  curHash = curHash XOR zob(mmPiece + 2, mmSq)
  mmCapCnt = (mmMv >> 12) AND 15
  FOR mmK = 0 TO mmCapCnt - 1
    mmSq = (mmCaps >> (mmK * 6)) AND 63
    mmCapP = aiBoard(mmSq)
    uCapType(d, mmK) = mmCapP
    aiBoard(mmSq) = 0
    curHash = curHash XOR zob(mmCapP + 2, mmSq)
  NEXT mmK
  IF ((mmMv >> 16) AND 1) = 1 THEN mmPiece = SGN(mmPiece) * 2
  mmSq = (mmMv >> 6) AND 63
  aiBoard(mmSq) = mmPiece
  curHash = curHash XOR zob(mmPiece + 2, mmSq) XOR zobSide

  abState(d) = 3
  d = d + 1
  abDepth(d) = 0
  abAlpha(d) = -abBeta(d - 1)
  abBeta(d) = -abAlpha(d - 1)
  abSide(d) = -abSide(d - 1)
  GOTO NodeEnter

NormalMove:
  abRed(d) = 0
  IF abI(d) >= 5 AND abDepth(d) >= 4 AND sMust(d) = 0 AND abExt(d) = 0 AND ABS(abAlpha(d)) < 7000 THEN
    IF ((sMove(d, abI(d)) >> 16) AND 1) = 0 THEN
      IF aiBoard(sMove(d, abI(d)) AND 63) * abSide(d) = 1 THEN abRed(d) = 1
    ENDIF
  ENDIF

  mmMv = sMove(d, abI(d))
  mmCaps = sCaps(d, abI(d))
  uHash(d) = curHash
  mmSq = mmMv AND 63
  mmPiece = aiBoard(mmSq)
  uPiece(d) = mmPiece
  aiBoard(mmSq) = 0
  curHash = curHash XOR zob(mmPiece + 2, mmSq)
  mmCapCnt = (mmMv >> 12) AND 15
  FOR mmK = 0 TO mmCapCnt - 1
    mmSq = (mmCaps >> (mmK * 6)) AND 63
    mmCapP = aiBoard(mmSq)
    uCapType(d, mmK) = mmCapP
    aiBoard(mmSq) = 0
    curHash = curHash XOR zob(mmCapP + 2, mmSq)
  NEXT mmK
  IF ((mmMv >> 16) AND 1) = 1 THEN mmPiece = SGN(mmPiece) * 2
  mmSq = (mmMv >> 6) AND 63
  aiBoard(mmSq) = mmPiece
  curHash = curHash XOR zob(mmPiece + 2, mmSq) XOR zobSide

  IF abRed(d) = 0 THEN GOTO FullMove
  abState(d) = 1
  d = d + 1
  abDepth(d) = abDepth(d - 1) - 2
  abAlpha(d) = -abAlpha(d - 1) - 1
  abBeta(d) = -abAlpha(d - 1)
  abSide(d) = -abSide(d - 1)
  GOTO NodeEnter

FullMove:
  abState(d) = 2
  d = d + 1
  abDepth(d) = abDepth(d - 1) - 1 + abExt(d - 1)
  abAlpha(d) = -abBeta(d - 1)
  abBeta(d) = -abAlpha(d - 1)
  abSide(d) = -abSide(d - 1)
  GOTO NodeEnter

ChildReturn:
  umMv = sMove(d, abI(d))
  umCaps = sCaps(d, abI(d))
  umSq = (umMv >> 6) AND 63
  aiBoard(umSq) = 0
  umCapCnt = (umMv >> 12) AND 15
  FOR umK = 0 TO umCapCnt - 1
    umSq = (umCaps >> (umK * 6)) AND 63
    aiBoard(umSq) = uCapType(d, umK)
  NEXT umK
  umSq = umMv AND 63
  aiBoard(umSq) = uPiece(d)
  curHash = uHash(d)

  IF aiAbort = 1 THEN retVal = abBest(d) : GOTO NodeExit

  IF abState(d) <> 1 OR abVal(d) <= abAlpha(d) THEN GOTO SkipReSearch
  mmMv = sMove(d, abI(d))
  mmCaps = sCaps(d, abI(d))
  uHash(d) = curHash
  mmSq = mmMv AND 63
  mmPiece = aiBoard(mmSq)
  uPiece(d) = mmPiece
  aiBoard(mmSq) = 0
  curHash = curHash XOR zob(mmPiece + 2, mmSq)
  mmCapCnt = (mmMv >> 12) AND 15
  FOR mmK = 0 TO mmCapCnt - 1
    mmSq = (mmCaps >> (mmK * 6)) AND 63
    mmCapP = aiBoard(mmSq)
    uCapType(d, mmK) = mmCapP
    aiBoard(mmSq) = 0
    curHash = curHash XOR zob(mmCapP + 2, mmSq)
  NEXT mmK
  IF ((mmMv >> 16) AND 1) = 1 THEN mmPiece = SGN(mmPiece) * 2
  mmSq = (mmMv >> 6) AND 63
  aiBoard(mmSq) = mmPiece
  curHash = curHash XOR zob(mmPiece + 2, mmSq) XOR zobSide

  abState(d) = 2
  d = d + 1
  abDepth(d) = abDepth(d - 1) - 1
  abAlpha(d) = -abBeta(d - 1)
  abBeta(d) = -abAlpha(d - 1)
  abSide(d) = -abSide(d - 1)
  GOTO NodeEnter

SkipReSearch:
  IF abVal(d) > abBest(d) THEN
    abBest(d) = abVal(d)
    IF abIsQ(d) = 0 THEN abBestMv(d) = sMove(d, abI(d)) AND 131071
  ENDIF
  IF abBest(d) > abAlpha(d) THEN abAlpha(d) = abBest(d)
  IF abAlpha(d) < abBeta(d) THEN GOTO NextMove
  IF abIsQ(d) = 0 THEN StoreKiller(d, abI(d))
  GOTO NodeDone

NextMove:
  abI(d) = abI(d) + 1
  GOTO MoveLoop

NodeDone:
  IF abIsQ(d) = 0 AND aiAbort = 0 AND abBest(d) > -30000 AND abBest(d) < 30000 THEN
    ttFlag = 1
    IF abBest(d) <= abOrigA(d) THEN ttFlag = 3
    IF abBest(d) >= abBeta(d) THEN ttFlag = 2
    ttSaveD = abDepth(d)
    IF ttSaveD > 31 THEN ttSaveD = 31
    ttHash(abTtIdx(d)) = curHash
    ttData(abTtIdx(d)) = abBestMv(d) OR ((abBest(d) + 65536) << 17) OR (ttFlag << 34) OR (ttSaveD << 36)
  ENDIF
  retVal = abBest(d)

NodeExit:
  IF d = startD THEN SearchAB = retVal : EXIT FUNCTION
  d = d - 1
  abVal(d) = -retVal
  GOTO ChildReturn
END FUNCTION
SUB TryOpeningBook(foundBook)
  LOCAL mN, i, k, ok, candCount, candIdx(16), checkVal, mv, sq, sFrR0, sFrC0, sToR0, sToC0
  LOCAL bW(4), bB(4), replyMove, rFrR, rFrC, rToR, rToC

  foundBook = -1
  IF moveNum > MAX_BOOK_MOV OR sMust(0) = 1 THEN EXIT SUB

  RESTORE OpeningBookData
  candCount = 0

  DO
    READ mN
    IF mN = -1 THEN EXIT DO

    FOR k = 1 TO mN
      READ bW(k)
      IF k < mN THEN READ bB(k)
    NEXT k
    READ replyMove

    IF mN = moveNum THEN
      ok = 1
      FOR k = 1 TO mN
        IF bW(k) <> 0 AND bW(k) <> histW(k) THEN ok = 0 : EXIT FOR
        IF k < mN THEN
          IF bB(k) <> 0 AND bB(k) <> histB(k) THEN ok = 0 : EXIT FOR
        ENDIF
      NEXT k

      IF ok = 1 THEN
        rFrR = replyMove \ 1000
        rFrC = (replyMove \ 100) MOD 10
        rToR = (replyMove \ 10) MOD 10
        rToC = replyMove MOD 10

        FOR i = 0 TO sCnt(0) - 1
          mv = sMove(0, i)
          sq = mv AND 63 : sFrR0 = sq \ 8 : sFrC0 = sq AND 7
          sq = (mv >> 6) AND 63 : sToR0 = sq \ 8 : sToC0 = sq AND 7
          IF sFrR0 = rFrR AND sFrC0 = rFrC AND sToR0 = rToR AND sToC0 = rToC THEN
            MakeMove(0, i)
            aiAbort = 0 : curIterD = 2
            checkVal = SearchAB(1, 2, -99999, 99999, 1)
            IF checkVal < 165 THEN
              IF candCount < 16 THEN
                candIdx(candCount) = i
                candCount = candCount + 1
              ENDIF
            ENDIF
            UnmakeMove(0, i)
            EXIT FOR
          ENDIF
        NEXT i
      ENDIF
    ENDIF
  LOOP

  IF candCount > 0 THEN
    foundBook = candIdx(INT(RND() * candCount))
  ENDIF
END SUB

OpeningBookData:
DATA 1, 5041, 2534
DATA 1, 5241, 2334
DATA 1, 5241, 2534
DATA 1, 5243, 2332
DATA 1, 5243, 2334
DATA 1, 5443, 2332
DATA 1, 5443, 2334
DATA 1, 5445, 2132
DATA 1, 5445, 2332
DATA 1, 5445, 2534
DATA 1, 5645, 2332
DATA 1, 5647, 2132
DATA 1, 5647, 2332
DATA -1

SUB ExecuteAITurn
  LOCAL r, c, i, bestIdx, iterBestIdx, iterBestVal, val, cnt, iterD, bookIdx, mv, caps, sq
  LOCAL alpha, beta, prevScore, rootTtIdx
  UpdateStatusBar("AI_THINKING...", ColrBright)
  DrawSideHUD
  FRAMEBUFFER COPY F, N

  MATH SET -1, k1Mv()
  MATH SET -1, k2Mv()
  pvBestMv = 0

  SyncBoardTo1D
  curHash = ComputeHash()
  ttBestMv = 0
  rootTtIdx = curHash AND TT_MASK
  IF ttHash(rootTtIdx) = curHash THEN
    ttBestMv = ttData(rootTtIdx) AND 131071
  ENDIF

  GenMoves(-1, 0, 0)
  IF sCnt(0) = 0 THEN
    gameOver = 1 : winner = 1
    EXIT SUB
  ENDIF

  TryOpeningBook(bookIdx)
  IF sCnt(0) = 1 THEN
    bestIdx = 0
  ELSEIF bookIdx >= 0 THEN
    bestIdx = bookIdx
    PAUSE 180
  ELSE
    aiDeadline = INT(TIMER) + AI_TIME_MS
    aiAbort = 0
    nodesCount = 0
    bestIdx = 0
    prevScore = 0
    FOR iterD = 2 TO 24
      curIterD = iterD
      IF iterD > 3 AND (TIMER > aiDeadline - INT(AI_TIME_MS * 0.42)) THEN EXIT FOR
      IF iterD > 2 THEN
        ttBestMv = pvBestMv
        SortMoves(0)
        bestIdx = 0
      ENDIF

      IF iterD >= 4 THEN
        alpha = prevScore - 160
        beta = prevScore + 160
      ELSE
        alpha = -99999
        beta = 99999
      ENDIF

      iterBestVal = -99999
      iterBestIdx = 0
      FOR i = 0 TO sCnt(0) - 1
        MakeMove(0, i)
        val = -SearchAB(1, iterD - 1, -beta, -alpha, 1)
        IF aiAbort = 0 AND iterD >= 4 AND (val <= alpha OR val >= beta) THEN
          val = -SearchAB(1, iterD - 1, -99999, 99999, 1)
        ENDIF
        UnmakeMove(0, i)
        IF aiAbort = 1 THEN EXIT FOR
        IF val > iterBestVal THEN
          iterBestVal = val
          iterBestIdx = i
        ENDIF
        IF iterBestVal > alpha THEN alpha = iterBestVal
      NEXT i

      IF aiAbort = 1 THEN EXIT FOR

      bestIdx = iterBestIdx
      prevScore = iterBestVal
      pvBestMv = sMove(0, bestIdx) AND 131071
      IF prevScore > 8000 OR prevScore < -8700 THEN EXIT FOR
    NEXT iterD
  ENDIF

  mv = sMove(0, bestIdx)
  caps = sCaps(0, bestIdx)

  sq = mv AND 63 : mFrR(0) = sq \ 8 : mFrC(0) = sq AND 7
  sq = (mv >> 6) AND 63 : mToR(0) = sq \ 8 : mToC(0) = sq AND 7
  mCapCnt(0) = (mv >> 12) AND 15 : mPromo(0) = (mv >> 16) AND 1

  cnt = mCapCnt(0)
  FOR i = 0 TO cnt - 1
    sq = (caps >> (i * 6)) AND 63
    mCapR(i) = sq \ 8
    mCapC(i) = sq AND 7
  NEXT i

  SyncBoardTo1D
  trackRootStep = 1 : findTargetMove = mv AND 131071 : findTargetCaps = caps : foundTargetMove = 0
  GenMoves(-1, 0, 0)
  trackRootStep = 0 : findTargetMove = 0 : findTargetCaps = 0

  IF moveNum <= MAX_BOOK_MOV THEN
    histB(moveNum) = mFrR(0) * 1000 + mFrC(0) * 100 + mToR(0) * 10 + mToC(0)
  ENDIF
  PerformAIStepChain(0)
END SUB
SUB AnimateSlide(fr, fc, tr, tc, piece)
  LOCAL stepI, ax, ay, x1, y1, x2, y2, rMin, rMax, cMin, cMax, ar, ac
  x1 = BX + fc * SQ + SQ \ 2 : y1 = BY + fr * SQ + SQ \ 2
  x2 = BX + tc * SQ + SQ \ 2 : y2 = BY + tr * SQ + SQ \ 2
  rMin = MIN(fr, tr) : rMax = MAX(fr, tr)
  cMin = MIN(fc, tc) : cMax = MAX(fc, tc)
  FOR stepI = 1 TO 6
    ax = x1 + ((x2 - x1) * stepI) \ 6
    ay = y1 + ((y2 - y1) * stepI) \ 6
    FOR ar = rMin TO rMax
      FOR ac = cMin TO cMax
        DrawCell(ar, ac)
      NEXT ac
    NEXT ar
    DrawPieceAt(ax, ay, piece)
    FRAMEBUFFER COPY F, N
    PAUSE 14
  NEXT stepI
END SUB

SUB PerformAIStepChain(mIdx)
  LOCAL curPosR, curPosC, nxtR, nxtC, piece, k, steps
  curPosR = mFrR(mIdx) : curPosC = mFrC(mIdx)
  piece = board(curPosR, curPosC)
  board(curPosR, curPosC) = 0

  IF mCapCnt(mIdx) = 0 THEN
    nxtR = mToR(mIdx) : nxtC = mToC(mIdx)
    AnimateSlide(curPosR, curPosC, nxtR, nxtC, piece)
    IF mPromo(mIdx) = 1 THEN
      piece = SGN(piece) * 2
      PlaySfx 4
    ELSE
      PlaySfx 2
    ENDIF
    board(nxtR, nxtC) = piece
  ELSE
    steps = mCapCnt(mIdx)
    FOR k = 0 TO steps - 1
      nxtR = aiPathR(k) : nxtC = aiPathC(k)
      AnimateSlide(curPosR, curPosC, nxtR, nxtC, piece)
      board(mCapR(k), mCapC(k)) = 0
      IF aiPathPromo(k) = 1 THEN
        piece = SGN(piece) * 2
        PlaySfx 4
      ELSE
        PlaySfx 3
      ENDIF
      board(nxtR, nxtC) = piece
      DrawBoard
      FRAMEBUFFER COPY F, N
      IF k < steps - 1 THEN PAUSE 110
      board(nxtR, nxtC) = 0
      curPosR = nxtR : curPosC = nxtC
    NEXT k
    board(curPosR, curPosC) = piece
  ENDIF
END SUB

SUB PerformPlayerStep(mIdx)
  LOCAL fr, fc, tr, tc, piece, savedSel, savedMCnt
  fr = mFrR(mIdx) : fc = mFrC(mIdx)
  tr = mStepR(mIdx) : tc = mStepC(mIdx)
  piece = board(fr, fc)
  board(fr, fc) = 0

  savedSel = hasSel : hasSel = 0
  savedMCnt = mCount : mCount = 0
  UpdateCellFlags
  AnimateSlide(fr, fc, tr, tc, piece)
  hasSel = savedSel
  mCount = savedMCnt

  IF mStepCapR(mIdx) >= 0 THEN
    board(mStepCapR(mIdx), mStepCapC(mIdx)) = 9
    chainVisMask = chainVisMask OR bitM(mStepCapR(mIdx) * 8 + mStepCapC(mIdx))
    PlaySfx 3
  ENDIF

  IF mStepPromo(mIdx) = 1 THEN
    piece = SGN(piece) * 2
    PlaySfx 4
  ELSEIF mStepCapR(mIdx) < 0 THEN
    PlaySfx 2
  ENDIF

  board(tr, tc) = piece
END SUB

SUB DrawPieceAt(cx, cy, p)
  LOCAL rOut, rIn
  rOut = 12 : rIn = 8
  IF p > 0 THEN
    CIRCLE cx, cy, rOut, 1, 1, ColrBright, ColrPanel
    CIRCLE cx, cy, rIn, 1, 1, ColrBright, ColrMid
    IF p = 2 THEN
      CIRCLE cx, cy, 4, 1, 1, ColrBG, ColrBright
      TEXT cx, cy, "K", "CM", 1, 1, ColrBG, ColrBright
    ENDIF
  ELSE
    CIRCLE cx, cy, rOut, 1, 1, ColrErrFg, ColrErrBg
    CIRCLE cx, cy, rIn, 1, 1, ColrErrFg, ColrBG
    IF p = -2 THEN
      CIRCLE cx, cy, 4, 1, 1, ColrErrFg, ColrErrFg
      TEXT cx, cy, "K", "CM", 1, 1, ColrBG, ColrErrFg
    ENDIF
  ENDIF
END SUB
SUB UpdateCellFlags
  MATH SET 0, cellFlag()
  LOCAL idx
  IF turn = 1 AND gameOver = 0 THEN
    FOR idx = 0 TO mCount - 1
      IF hasSel = 0 AND mustCapture = 1 THEN
        cellFlag(mFrR(idx), mFrC(idx)) = 1
      ELSEIF hasSel = 1 AND mFrR(idx) = selR AND mFrC(idx) = selC THEN
        cellFlag(mStepR(idx), mStepC(idx)) = 2
      ENDIF
    NEXT idx
  ENDIF
END SUB

SUB DrawCell(r, c)
  LOCAL sx, sy, bgCol, flg
  sx = BX + c * SQ
  sy = BY + r * SQ
  IF ((r + c) AND 1) = 0 THEN bgCol = ColrBG ELSE bgCol = ColrDarkSq
  BOX sx, sy, SQ, SQ, 1, ColrDim, bgCol

  flg = cellFlag(r, c)
  IF flg = 1 THEN
    BOX sx + 1, sy + 1, SQ - 2, SQ - 2, 1, ColrErrFg, bgCol
  ELSEIF flg = 2 THEN
    BOX sx + 2, sy + 2, SQ - 4, SQ - 4, 1, ColrBright, bgCol
    CIRCLE sx + SQ \ 2, sy + SQ \ 2, 3, 1, 1, ColrBright, ColrBright
  ENDIF

  IF hasSel = 1 AND selR = r AND selC = c THEN
    BOX sx + 1, sy + 1, SQ - 2, SQ - 2, 2, ColrBright, bgCol
  ENDIF

  IF board(r, c) <> 0 AND board(r, c) <> 9 THEN
    DrawPieceAt(sx + SQ \ 2, sy + SQ \ 2, board(r, c))
  ENDIF

  IF r = curR AND c = curC THEN
    BOX sx, sy, SQ, SQ, 2, ColrBright
  ENDIF
END SUB

SUB DrawBoard
  LOCAL r, c
  UpdateCellFlags
  BOX BX - 3, BY - 3, SQ * 8 + 6, SQ * 8 + 6, 1, ColrBright, ColrBG
  BOX BX - 1, BY - 1, SQ * 8 + 2, SQ * 8 + 2, 1, ColrMid, ColrBG
  FOR r = 0 TO 7
    FOR c = 0 TO 7
      DrawCell(r, c)
    NEXT c
  NEXT r
END SUB

SUB DrawSideHUD
  LOCAL r, c, wCnt, bCnt, wK, bK
  wCnt = 0 : bCnt = 0 : wK = 0 : bK = 0
  FOR r = 0 TO 7
    FOR c = 0 TO 7
      IF board(r, c) = 1 THEN wCnt = wCnt + 1
      IF board(r, c) = 2 THEN wK = wK + 1
      IF board(r, c) = -1 THEN bCnt = bCnt + 1
      IF board(r, c) = -2 THEN bK = bK + 1
    NEXT c
  NEXT r

  BOX 278, 23, 38, 272, 1, ColrDim, ColrPanel
  TEXT 297, 34, "TURN", "CM", 1, 1, ColrMid, ColrPanel
  TEXT 297, 48, "#" + STR$(moveNum), "CM", 1, 1, ColrBright, ColrPanel

  LINE 282, 64, 312, 64, 1, ColrDim
  TEXT 297, 78, "AI", "CM", 1, 1, ColrErrFg, ColrPanel
  TEXT 297, 94, "P:" + STR$(bCnt), "CM", 1, 1, ColrErrFg, ColrPanel
  TEXT 297, 108, "K:" + STR$(bK), "CM", 1, 1, ColrErrFg, ColrPanel

  LINE 282, 126, 312, 126, 1, ColrDim
  TEXT 297, 140, "USR", "CM", 1, 1, ColrBright, ColrPanel
  TEXT 297, 156, "P:" + STR$(wCnt), "CM", 1, 1, ColrBright, ColrPanel
  TEXT 297, 170, "K:" + STR$(wK), "CM", 1, 1, ColrBright, ColrPanel

  LINE 282, 190, 312, 190, 1, ColrDim
  TEXT 297, 206, "[R]", "CM", 1, 1, ColrMid, ColrPanel
  TEXT 297, 220, "NEW", "CM", 1, 1, ColrBright, ColrPanel

  TEXT 297, 246, "[C]", "CM", 1, 1, ColrMid, ColrPanel
  TEXT 297, 260, "CLR", "CM", 1, 1, ColrBright, ColrPanel
END SUB

SUB ShowEndModal
  IF winner = -1 THEN
    BOX 36, 98, 248, 94, 0, ColrErrBg, ColrErrBg
    BOX 38, 100, 244, 90, 1, ColrErrFg, ColrErrBg
    TEXT 160, 125, ":: DEFEAT ::", "CM", 1, 1, ColrErrFg, ColrErrBg
    TEXT 160, 148, "AI DOMINATED THE GRID", "CM", 1, 1, ColrBright, ColrErrBg
    TEXT 160, 172, "[SPACE] RETRY  [ESC] EXIT", "CM", 1, 1, ColrMid, ColrErrBg
    UpdateStatusBar("MATCH_LOST", ColrErrFg)
    PlaySfx 7
  ELSE
    BOX 36, 98, 248, 94, 0, ColrPanel, ColrPanel
    BOX 38, 100, 244, 90, 1, ColrBright, ColrPanel
    TEXT 160, 125, ":: VICTORY ::", "CM", 1, 1, ColrBright, ColrPanel
    TEXT 160, 148, "SECTOR CLEARED IN " + STR$(moveNum) + "T", "CM", 1, 1, ColrBright, ColrPanel
    TEXT 160, 172, "[SPACE] NEXT   [ESC] EXIT", "CM", 1, 1, ColrMid, ColrPanel
    UpdateStatusBar("VICTORY_CONFIRMED", ColrBright)
    PlaySfx 6
  ENDIF

  FRAMEBUFFER COPY F, N
  PAUSE 120

  DO
    k$ = INKEY$
    IF k$ <> "" THEN
      kAsc = ASC(k$)
      IF kAsc = 27 THEN ExitGame
      IF k$ = " " OR kAsc = 13 THEN EXIT DO
    ENDIF
    PAUSE 15
  LOOP
END SUB

DO
  InitBoard
  SyncPlayerMoves

  DO
    IF mCount = 0 THEN
      gameOver = 1
      winner = -turn
      EXIT DO
    ENDIF

    IF needFullRedraw = 1 THEN
      DrawHeader
      BOX 4, 21, 312, 278, 1, ColrMid, ColrBG
      DrawBoard
      DrawSideHUD
      IF inChain = 1 THEN
        UpdateStatusBar("CHAIN_JUMP_NEXT!", ColrErrFg)
      ELSEIF mustCapture = 1 THEN
        UpdateStatusBar("CAPTURE_MANDATORY!", ColrErrFg)
      ELSEIF hasSel = 1 THEN
        UpdateStatusBar("SELECT_TARGET_CELL", ColrBright)
      ELSE
        UpdateStatusBar("YOUR_TURN [USR]", ColrMid)
      ENDIF
      FRAMEBUFFER COPY F, N
      needFullRedraw = 0
    ENDIF

    k$ = INKEY$
    IF k$ <> "" THEN
      kAsc = ASC(k$)
      IF kAsc = 27 THEN ExitGame

      IF k$ = "w" OR k$ = "W" OR kAsc = 128 THEN
        oldR = curR : oldC = curC
        curR = (curR + 7) MOD 8
        DrawCell(oldR, oldC) : DrawCell(curR, curC)
        FRAMEBUFFER COPY F, N
        PlaySfx 0
      ELSEIF k$ = "s" OR k$ = "S" OR kAsc = 129 THEN
        oldR = curR : oldC = curC
        curR = (curR + 1) MOD 8
        DrawCell(oldR, oldC) : DrawCell(curR, curC)
        FRAMEBUFFER COPY F, N
        PlaySfx 0
      ELSEIF k$ = "a" OR k$ = "A" OR kAsc = 130 THEN
        oldR = curR : oldC = curC
        curC = (curC + 7) MOD 8
        DrawCell(oldR, oldC) : DrawCell(curR, curC)
        FRAMEBUFFER COPY F, N
        PlaySfx 0
      ELSEIF k$ = "d" OR k$ = "D" OR kAsc = 131 THEN
        oldR = curR : oldC = curC
        curC = (curC + 1) MOD 8
        DrawCell(oldR, oldC) : DrawCell(curR, curC)
        FRAMEBUFFER COPY F, N
        PlaySfx 0
      ELSEIF k$ = "r" OR k$ = "R" THEN
        InitBoard : SyncPlayerMoves
        PlaySfx 1
      ELSEIF k$ = "c" OR k$ = "C" THEN
        IF inChain = 0 THEN
          hasSel = 0 : selR = -1 : selC = -1
          needFullRedraw = 1
          PlaySfx 0
        ELSE
          PlaySfx 5
        ENDIF
      ELSEIF k$ = " " OR kAsc = 13 THEN
        IF hasSel = 0 THEN
          FOR i = 0 TO mCount - 1
            IF mFrR(i) = curR AND mFrC(i) = curC THEN
              hasSel = 1 : selR = curR : selC = curC
              needFullRedraw = 1
              PlaySfx 1
              EXIT FOR
            ENDIF
          NEXT i
          IF hasSel = 0 THEN PlaySfx 5
        ELSE
          switched = 0
          IF inChain = 0 THEN
            FOR i = 0 TO mCount - 1
              IF mFrR(i) = curR AND mFrC(i) = curC THEN
                selR = curR : selC = curC : switched = 1
                needFullRedraw = 1
                PlaySfx 1
                EXIT FOR
              ENDIF
            NEXT i
          ENDIF

          IF switched = 0 THEN
            chosenIdx = -1
            FOR i = 0 TO mCount - 1
              IF mFrR(i) = selR AND mFrC(i) = selC AND mStepR(i) = curR AND mStepC(i) = curC THEN
                IF chosenIdx = -1 THEN
                  chosenIdx = i
                ELSEIF mCapCnt(i) > mCapCnt(chosenIdx) THEN
                  chosenIdx = i
                ENDIF
              ENDIF
            NEXT i

            IF chosenIdx >= 0 THEN
              IF inChain = 0 AND moveNum <= MAX_BOOK_MOV THEN
                IF mCapCnt(chosenIdx) = 0 THEN
                  histW(moveNum) = mFrR(chosenIdx) * 1000 + mFrC(chosenIdx) * 100 + mToR(chosenIdx) * 10 + mToC(chosenIdx)
                ELSE
                  histW(moveNum) = -1
                ENDIF
              ENDIF
              nextStepLeft = (mCapCnt(chosenIdx) > 1)
              selR = mStepR(chosenIdx) : selC = mStepC(chosenIdx)
              chainPrevDir = mStepDir(chosenIdx)
              PerformPlayerStep(chosenIdx)

              IF nextStepLeft = 1 THEN
                inChain = 1
                hasSel = 1
                GenChainMoves(selR, selC)
                needFullRedraw = 1
              ELSE
                FOR clrR = 0 TO 7
                  FOR clrC = 0 TO 7
                    IF board(clrR, clrC) = 9 THEN board(clrR, clrC) = 0
                  NEXT clrC
                NEXT clrR
                inChain = 0 : chainPrevDir = -1
                hasSel = 0 : selR = -1 : selC = -1
                chainVisMask = 0
                turn = -1
                DrawHeader : BOX 4, 21, 312, 278, 1, ColrMid, ColrBG
                DrawBoard : DrawSideHUD
                ExecuteAITurn
                IF gameOver = 0 THEN
                  turn = 1
                  moveNum = moveNum + 1
                  SyncPlayerMoves
                  needFullRedraw = 1
                ENDIF
              ENDIF
            ELSE
              PlaySfx 5
            ENDIF
          ENDIF
        ENDIF
      ENDIF
    ENDIF

    PAUSE 15
  LOOP UNTIL gameOver = 1

  ShowEndModal
LOOP