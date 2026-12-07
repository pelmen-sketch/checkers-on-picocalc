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

CONST MAX_STK    = 30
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
DIM nnW1(127, 31), nnB1(31), nnW2(31), nnB2
DIM nnAcc(MAX_STK, 31), nnDirty(MAX_STK)
DIM nnFeatMap(4, 63)
DIM wPiecesCnt, bPiecesCnt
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
DIM curR, curC, oldR, oldC, selR, selC, hasSel, inChain, chainPrevDir
DIM turn, gameOver, winner, moveNum
DIM switched, chosenIdx, needFullRedraw, nextStepLeft
DIM k$ LENGTH 8, kAsc, i, dirI, clrR, clrC, sndOk

SUB InitTables
  LOCAL r, c, sq, nr, nc, dir, p, seed, dkIdx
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

      IF ((r + c) AND 1) = 1 THEN
        dkR(dkIdx) = r
        dkC(dkIdx) = c
        dkSq(dkIdx) = sq
        dkIdx = dkIdx + 1
      ENDIF
    NEXT c
  NEXT r

FOR dkIdx = 0 TO 31
    sq = dkSq(dkIdx)
    nnFeatMap(3, sq) = dkIdx
    nnFeatMap(4, sq) = 32 + dkIdx
    nnFeatMap(1, sq) = 64 + dkIdx
    nnFeatMap(0, sq) = 96 + dkIdx
  NEXT dkIdx

  RESTORE NNUEData
  FOR p = 0 TO 127
    FOR sq = 0 TO 31
      READ nnW1(p, sq)
    NEXT sq
  NEXT p
  FOR p = 0 TO 31
    READ nnB1(p)
  NEXT p
  FOR p = 0 TO 31
    READ nnW2(p)
  NEXT p
  READ nnB2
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

SUB SyncNNUEFromBoard
  LOCAL idx, p, sq, feat, j
  wPiecesCnt = 0 : bPiecesCnt = 0
  FOR j = 0 TO 31
    nnAcc(0, j) = nnB1(j)
  NEXT j
  FOR idx = 0 TO 31
    sq = dkSq(idx)
    p = aiBoard(sq)
    IF p <> 0 THEN
      IF p > 0 THEN wPiecesCnt = wPiecesCnt + 1 ELSE bPiecesCnt = bPiecesCnt + 1
      feat = nnFeatMap(p + 2, sq)
      FOR j = 0 TO 31
        nnAcc(0, j) = nnAcc(0, j) + nnW1(feat, j)
      NEXT j
    ENDIF
  NEXT idx
  FOR j = 0 TO 31
    nnAcc(1, j) = nnAcc(0, j)
  NEXT j
  nnDirty(0) = 0 : nnDirty(1) = 0
END SUB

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
  SyncNNUEFromBoard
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
  SyncNNUEFromBoard
END SUB

FUNCTION SearchAB(startD, depthLeft, alpha, beta, side)
  LOCAL d, retVal, ttSaveD, j, k, cD, evalMode, evScore, evV, feat, mv, caps, sq, pc, cCnt, mvFT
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
  IF aiAbort = 1 THEN evalMode = 0 : GOTO InlineEval
  IF d >= MAX_STK - 1 THEN evalMode = 0 : GOTO InlineEval

  abOrigA(d) = abAlpha(d)
  abIsQ(d) = 0
  ttBestMv = 0

  IF abDepth(d) > 0 THEN GOTO NormalNode

  abIsQ(d) = 1
  GenMoves(abSide(d), d, 1)
  IF sCnt(d) = 0 THEN evalMode = 0 : GOTO InlineEval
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
    evalMode = 1 : GOTO InlineEval
  ENDIF

AfterFutilityEval:
  abExt(d) = 0
  IF sCnt(d) = 1 AND d < MAX_STK - 3 THEN abExt(d) = 1

  abBest(d) = -99999
  abBestMv(d) = sMove(d, 0) AND 131071
  abI(d) = 0

MoveLoop:
  IF abI(d) >= sCnt(d) THEN GOTO NodeDone

  IF abIsQ(d) = 0 THEN GOTO NormalMove
  mv = sMove(d, abI(d))
  caps = sCaps(d, abI(d))
  uHash(d) = curHash
  sq = mv AND 63
  pc = aiBoard(sq)
  uPiece(d) = pc
  aiBoard(sq) = 0
  curHash = curHash XOR zob(pc + 2, sq)
  cCnt = (mv >> 12) AND 15
  IF cCnt > 0 THEN
    IF abSide(d) = 1 THEN bPiecesCnt = bPiecesCnt - cCnt ELSE wPiecesCnt = wPiecesCnt - cCnt
    FOR k = 0 TO cCnt - 1
      sq = (caps >> (k * 6)) AND 63
      uCapType(d, k) = aiBoard(sq)
      aiBoard(sq) = 0
      curHash = curHash XOR zob(uCapType(d, k) + 2, sq)
    NEXT k
  ENDIF
  IF ((mv >> 16) AND 1) = 1 THEN pc = SGN(pc) * 2
  sq = (mv >> 6) AND 63
  aiBoard(sq) = pc
  curHash = curHash XOR zob(pc + 2, sq) XOR zobSide
  nnDirty(d + 1) = 1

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

  mv = sMove(d, abI(d))
  caps = sCaps(d, abI(d))
  uHash(d) = curHash
  sq = mv AND 63
  pc = aiBoard(sq)
  uPiece(d) = pc
  aiBoard(sq) = 0
  curHash = curHash XOR zob(pc + 2, sq)
  cCnt = (mv >> 12) AND 15
  IF cCnt > 0 THEN
    IF abSide(d) = 1 THEN bPiecesCnt = bPiecesCnt - cCnt ELSE wPiecesCnt = wPiecesCnt - cCnt
    FOR k = 0 TO cCnt - 1
      sq = (caps >> (k * 6)) AND 63
      uCapType(d, k) = aiBoard(sq)
      aiBoard(sq) = 0
      curHash = curHash XOR zob(uCapType(d, k) + 2, sq)
    NEXT k
  ENDIF
  IF ((mv >> 16) AND 1) = 1 THEN pc = SGN(pc) * 2
  sq = (mv >> 6) AND 63
  aiBoard(sq) = pc
  curHash = curHash XOR zob(pc + 2, sq) XOR zobSide
  nnDirty(d + 1) = 1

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
  mv = sMove(d, abI(d))
  caps = sCaps(d, abI(d))
  sq = (mv >> 6) AND 63
  aiBoard(sq) = 0
  cCnt = (mv >> 12) AND 15
  IF cCnt > 0 THEN
    IF abSide(d) = 1 THEN bPiecesCnt = bPiecesCnt + cCnt ELSE wPiecesCnt = wPiecesCnt + cCnt
    FOR k = 0 TO cCnt - 1
      sq = (caps >> (k * 6)) AND 63
      aiBoard(sq) = uCapType(d, k)
    NEXT k
  ENDIF
  sq = mv AND 63
  aiBoard(sq) = uPiece(d)
  curHash = uHash(d)

  IF aiAbort = 1 THEN retVal = abBest(d) : GOTO NodeExit

  IF abState(d) <> 1 OR abVal(d) <= abAlpha(d) THEN GOTO SkipReSearch
  mv = sMove(d, abI(d))
  caps = sCaps(d, abI(d))
  uHash(d) = curHash
  sq = mv AND 63
  pc = aiBoard(sq)
  uPiece(d) = pc
  aiBoard(sq) = 0
  curHash = curHash XOR zob(pc + 2, sq)
  cCnt = (mv >> 12) AND 15
  IF cCnt > 0 THEN
    IF abSide(d) = 1 THEN bPiecesCnt = bPiecesCnt - cCnt ELSE wPiecesCnt = wPiecesCnt - cCnt
    FOR k = 0 TO cCnt - 1
      sq = (caps >> (k * 6)) AND 63
      uCapType(d, k) = aiBoard(sq)
      aiBoard(sq) = 0
      curHash = curHash XOR zob(uCapType(d, k) + 2, sq)
    NEXT k
  ENDIF
  IF ((mv >> 16) AND 1) = 1 THEN pc = SGN(pc) * 2
  sq = (mv >> 6) AND 63
  aiBoard(sq) = pc
  curHash = curHash XOR zob(pc + 2, sq) XOR zobSide
  nnDirty(d + 1) = 1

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
  IF abIsQ(d) = 0 THEN
    mv = sMove(d, abI(d))
    IF ((mv >> 12) AND 15) = 0 THEN
      mvFT = mv AND 4095
      IF mvFT <> k1Mv(d) THEN
        k2Mv(d) = k1Mv(d)
        k1Mv(d) = mvFT
      ENDIF
    ENDIF
  ENDIF
  GOTO NodeDone

NextMove:
  abI(d) = abI(d) + 1
  GOTO MoveLoop

InlineEval:
  IF wPiecesCnt = 0 THEN
    evScore = -9500 * abSide(d)
  ELSEIF bPiecesCnt = 0 THEN
    evScore = 9500 * abSide(d)
  ELSE
    IF nnDirty(d) = 1 THEN
      cD = d - 1
      DO WHILE nnDirty(cD) = 1
        cD = cD - 1
      LOOP
      DO WHILE cD < d
        FOR j = 0 TO 31
          nnAcc(cD + 1, j) = nnAcc(cD, j)
        NEXT j
        mv = sMove(cD, abI(cD))
        caps = sCaps(cD, abI(cD))
        feat = nnFeatMap(uPiece(cD) + 2, mv AND 63)
        FOR j = 0 TO 31
          nnAcc(cD + 1, j) = nnAcc(cD + 1, j) - nnW1(feat, j)
        NEXT j
        cCnt = (mv >> 12) AND 15
        FOR k = 0 TO cCnt - 1
          feat = nnFeatMap(uCapType(cD, k) + 2, (caps >> (k * 6)) AND 63)
          FOR j = 0 TO 31
            nnAcc(cD + 1, j) = nnAcc(cD + 1, j) - nnW1(feat, j)
          NEXT j
        NEXT k
        pc = uPiece(cD)
        IF ((mv >> 16) AND 1) = 1 THEN pc = SGN(pc) * 2
        feat = nnFeatMap(pc + 2, (mv >> 6) AND 63)
        FOR j = 0 TO 31
          nnAcc(cD + 1, j) = nnAcc(cD + 1, j) + nnW1(feat, j)
        NEXT j
        nnDirty(cD + 1) = 0
        cD = cD + 1
      LOOP
    ENDIF

    evScore = nnB2
    FOR j = 0 TO 31
      evV = nnAcc(d, j)
      IF evV > 0 THEN
        IF evV > 127 THEN evV = 127
        evScore = evScore + evV * nnW2(j)
      ENDIF
    NEXT j
    evScore = evScore \ 4096
    IF abSide(d) = 1 THEN evScore = -evScore
  ENDIF

  IF evalMode = 0 THEN
    retVal = evScore
    GOTO NodeExit
  ELSE
    abVal(d) = evScore
    IF abVal(d) + 550 <= abAlpha(d) THEN retVal = abVal(d) : GOTO NodeExit
    GOTO AfterFutilityEval
  ENDIF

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
    FOR iterD = 2 TO 20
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

NNUEData:
DATA 1, -4, -10, -17, -5, 3, -6, 2, -2, 3, 3, 2, -1, -9, -4, -1, 2, -3, 6, -3, -24, 7, -4, 6, 3, 3, 10, 9, -18, 0, 1, 1
DATA -1, -7, -6, 0, 5, -3, -5, 5, -10, 5, 1, 7, -12, -6, 13, 1, 8, -13, 9, -1, -4, 7, 2, -2, 3, 7, -3, -6, 7, 1, 11, -23
DATA -10, 8, -6, 8, 9, -1, 0, -5, 3, 4, -12, -7, -14, 1, -12, -1, -3, 11, 3, -11, -1, -12, -18, 4, 15, -1, -13, -5, 11, -10, 8, -8
DATA 5, 12, 11, 4, -5, 13, 1, 22, -4, 2, -10, -7, -12, -14, 3, 19, -17, 3, -7, 7, 13, -15, 8, 1, 8, 5, -3, -6, 9, 3, -9, -12
DATA 18, 15, 1, -26, -17, -15, -41, 12, -44, -26, -21, 17, -42, -19, 127, -10, -32, -27, -28, 8, -24, -36, -42, -14, -66, -98, -34, 53, -31, 38, -15, -16
DATA 5, 44, 26, -26, -50, 0, -46, 26, -109, -5, -15, 31, 24, -36, 72, 10, -42, -21, -19, -8, -21, -30, -3, -32, -22, -9, -23, 60, -36, 51, -31, -23
DATA -5, 38, 24, -27, -1, 8, -35, 34, -69, -8, 2, 14, 24, -36, -83, 24, -26, 23, 0, -22, -21, -20, -19, -33, 24, 7, -30, -76, -46, 49, -61, -23
DATA -12, 49, 17, -38, -26, 7, -50, 42, -50, -4, -11, 19, 3, -37, -88, 7, -41, 26, 3, 16, -21, -24, -38, -35, 30, 28, -57, -77, -45, 54, -43, -21
DATA -4, 15, -6, -27, 2, -5, -27, 29, -74, -15, -4, -6, 24, -18, 90, 6, -27, -18, -24, 3, -19, -37, -62, -27, 6, -15, -22, 60, -20, 35, -9, -24
DATA 9, 6, 6, -20, -24, -5, -40, 14, -69, -19, -4, 38, -72, -16, 29, 7, -35, -17, -19, 13, -20, -31, -80, -31, 10, -16, -26, 21, -25, 22, -4, -23
DATA 12, 7, 6, -21, -52, -2, -36, 31, -53, -20, 4, 23, 18, -14, 18, -3, -32, -20, -19, 0, -20, -22, -56, -23, 11, -36, -24, 7, -21, 28, -3, -20
DATA 14, 11, 1, -16, -25, 7, -27, 8, -8, 7, -10, 24, 4, -10, 15, 2, -17, -14, -15, 4, -16, -17, -24, -9, 9, -3, -17, 14, -21, 21, 1, -15
DATA 7, 10, 9, -11, -8, 6, -22, 0, -6, 11, -7, 2, 12, -9, 12, 1, -12, -10, -13, -2, -12, -14, -22, -10, 1, -3, -14, 6, -19, 20, -5, -12
DATA 6, 11, 9, -21, -15, 3, -27, 8, -16, -7, -10, -2, 7, -4, 12, 7, -14, -11, -12, 6, -11, -12, -27, -22, -20, -2, -15, 8, -21, 25, -11, -14
DATA 3, 9, 5, -16, -35, 3, -20, 8, -20, 10, -9, 18, 11, -7, 13, 1, -17, -12, -9, 6, -11, -13, -15, -15, -3, -3, -13, 6, -17, 22, -7, -18
DATA 2, 11, 4, -18, -18, 6, -22, 8, -16, -7, -8, 6, 5, -5, 8, 1, -13, -4, -8, 8, -9, -12, -15, -11, 6, -4, -9, 8, -18, 22, -9, -14
DATA 5, 13, 8, -15, -8, 7, -12, 4, -10, 6, -15, -2, 7, -7, 2, 8, -8, -9, -8, 0, -8, -11, -17, -17, 6, 2, -11, 1, -19, 20, -9, -14
DATA 6, 13, 3, -16, 0, 8, -18, 14, 1, -8, -27, -3, 17, -3, 2, 4, -9, -9, -8, 12, -9, -11, -18, -19, 7, 2, -14, 5, -19, 20, -9, -12
DATA 10, 12, 7, -16, -5, 14, -17, 8, -15, -5, -10, -7, 15, -7, 6, 8, -14, -9, -11, 5, -13, -11, -23, -2, 1, 1, -11, 5, -19, 22, -8, -23
DATA 13, 12, 9, -12, -10, 2, -19, 11, -11, 14, -11, 2, 9, -9, 8, 11, -12, -8, -10, 6, -11, -10, -19, -9, 7, 1, -10, 5, -19, 20, -6, -14
DATA 8, 13, 6, -13, -12, 12, -14, 4, -11, 6, -15, -1, 8, -10, 5, 6, -3, -9, -7, 7, -6, -7, -12, -21, 11, 2, -11, 5, -20, 20, -8, -14
DATA 5, 13, 5, -12, -15, 8, -7, 7, -1, 7, -16, -2, 17, -5, 5, 6, -3, -11, -9, 5, -8, -7, -11, -25, 9, 2, -12, 1, -21, 23, -10, -17
DATA 7, 14, 5, -13, -9, 14, -9, 10, -13, -11, -19, -12, 16, -5, 2, 6, -9, -8, -7, 11, -6, -9, -10, -12, 6, -1, -11, 3, -20, 20, -11, -15
DATA 7, 14, 2, -9, -11, 12, -4, 8, -19, 3, -17, 12, 9, -7, 5, 4, -12, -6, -8, 11, -9, -8, -8, -7, 8, 1, -7, 1, -19, 21, -10, -22
DATA 7, 15, 7, -10, -7, 15, -5, 6, -3, -1, -15, -7, 16, -6, 2, 6, 0, -6, -6, 12, -6, -2, -6, -24, 7, -1, -8, 0, -20, 23, -13, -15
DATA 8, 16, 10, -16, -8, 21, -7, 7, -4, -8, -23, -1, 5, -5, 2, 9, -4, -9, -6, 8, -7, -1, -5, -22, 12, 0, -11, 2, -18, 22, -12, -21
DATA 12, 17, 12, -9, -9, 21, -7, 10, -9, -3, -10, -13, 12, -12, 4, 10, -7, -7, -8, 16, -11, -5, -7, -4, 10, 0, -7, 1, -19, 21, -9, -32
DATA 16, 17, 14, -6, -8, 14, -12, 14, -15, 11, -10, 11, 13, -13, 8, 17, -8, -3, -7, 18, -9, -5, -7, -5, 9, -2, -8, 6, -17, 20, -12, -35
DATA 10, 18, 12, -5, -8, 15, -11, 14, -2, 1, -14, 0, 25, -9, 4, 11, -3, -8, -6, 15, -4, -6, -5, -28, 10, -3, -11, 5, -19, 21, -14, -15
DATA 19, 22, 20, -8, -11, 27, -11, 16, 9, -3, -27, 0, 18, -11, 4, 20, 4, -10, -7, 18, -5, -4, -6, -51, 18, -1, -10, 7, -22, 25, -14, -23
DATA 21, 19, 14, -9, -8, 23, -6, 20, 2, -2, -21, 6, 25, -10, 4, 14, -7, -9, -8, 20, -7, -9, -7, -23, 16, -7, -9, 4, -19, 22, -11, -33
DATA 38, 26, 41, 17, -11, 16, -9, 38, -1, 18, -17, 3, 3, -22, 7, 39, -14, -6, -8, 32, -11, -5, -7, -9, 33, -5, 5, 3, -24, 27, -15, -122
DATA 28, 50, 34, -51, -28, 34, -43, 48, -39, 17, -34, 13, 38, -27, -17, 29, -31, -21, -25, 1, -26, -28, -32, -25, 43, 33, -32, -20, -67, 52, -34, -37
DATA 22, 53, -27, -41, -30, 22, -37, 28, -38, 5, -41, 56, 18, -34, -12, -1, -24, -23, -25, 17, -24, -25, -29, -37, -3, 31, -30, -21, -66, 56, -37, -28
DATA 23, 54, 39, -43, -28, 26, -36, 41, -41, 4, -33, 34, 34, -37, -7, -9, -25, -21, -23, 6, -26, -20, -30, -31, 4, 22, -33, -18, -67, 54, -37, -38
DATA 16, 62, 36, -34, -22, 29, -50, 46, -22, 12, -36, 8, 18, -38, -14, 25, -15, -20, -21, 8, -23, -20, -27, -71, 38, 37, -37, -25, -70, 54, -44, -29
DATA 42, 54, 40, -53, -35, 39, -35, 51, -44, 20, -35, 23, 45, -37, -15, 33, -24, -20, -26, 1, -28, -22, -30, -20, 49, 25, -30, -21, -69, 56, -33, -75
DATA 26, 52, 41, -57, -28, 34, -40, 49, -39, 11, -36, 10, 27, -26, -16, 28, -28, -19, -28, 3, -27, -25, -30, -25, 40, 32, -33, -18, -67, 52, -35, -41
DATA 30, 51, 35, -53, -37, 31, -37, 51, -37, 8, -37, 15, 16, -26, -17, 18, -27, -27, -25, 10, -27, -21, -32, -36, 40, 29, -34, -22, -66, 56, -33, -37
DATA 16, 58, 42, -36, -23, 31, -40, 50, -22, 14, -40, 15, 18, -29, -13, 29, -22, -24, -22, 10, -25, -26, -26, -66, 35, 38, -35, -22, -70, 55, -42, -28
DATA 35, 53, 36, -57, -27, 38, -41, 42, -34, 14, -36, 35, 9, -24, -15, 34, -22, -16, -24, -3, -29, -26, -31, -24, 35, 30, -39, -19, -68, 54, -38, -50
DATA 24, 53, 40, -58, -25, 32, -42, 48, -28, 12, -32, 6, 28, -29, -13, 33, -28, -28, -28, 3, -28, -26, -32, -24, 37, 28, -32, -21, -67, 52, -36, -42
DATA 18, 57, 38, -38, -26, 28, -47, 50, -18, 13, -37, 7, 13, -27, -12, 31, -21, -22, -25, 10, -26, -24, -27, -67, 38, 37, -35, -22, -69, 56, -40, -29
DATA 37, 52, 32, -57, -30, 39, -39, 46, -26, 4, -49, 19, 37, -29, -11, 6, -28, -25, -24, 5, -25, -27, -29, -40, 41, 19, -33, -19, -70, 56, -34, -43
DATA 27, 51, 32, -54, -36, 39, -39, 41, -25, 13, -41, 32, 23, -34, -15, 20, -23, -37, -26, 11, -23, -20, -27, -36, 42, 23, -34, -22, -67, 57, -35, -38
DATA 24, 53, 34, -51, -27, 44, -39, 47, -34, 19, -36, 36, 52, -24, -14, 28, -25, -22, -23, -1, -27, -25, -29, -26, 45, 26, -34, -21, -66, 55, -35, -45
DATA 30, 55, 37, -32, -21, 36, -42, 45, -18, 10, -37, 6, 21, -28, -12, 34, -28, -28, -26, -5, -30, -28, -27, -56, 33, 34, -36, -22, -69, 54, -38, -40
DATA 33, 51, 36, -58, -39, 40, -33, 49, -31, 7, -45, 27, 32, -25, -18, 19, -27, -26, -21, 5, -25, -24, -28, -42, 44, 20, -36, -22, -69, 57, -36, -40
DATA 10, 50, 42, -53, -23, 30, -43, 45, -35, 5, -34, 26, 6, -22, -18, 25, -22, -24, -23, 8, -25, -21, -32, -31, 35, 27, -33, -22, -65, 55, -37, -36
DATA 32, 57, 37, -35, -22, 59, -35, 40, -18, 13, -50, 29, 60, -23, -13, 36, -25, -26, -27, -10, -30, -31, -25, -64, 39, 21, -36, -23, -69, 56, -38, -33
DATA 39, 53, 38, -54, -27, 42, -43, 47, -26, 11, -34, 3, 35, -26, -10, 29, -29, -28, -28, 5, -28, -31, -32, -25, 42, 25, -35, -19, -69, 51, -35, -43
DATA 36, 52, 36, -52, -19, 34, -36, 48, -26, 9, -38, 29, 24, -36, -20, 5, -27, -25, -26, 5, -30, -25, -36, -23, 35, 27, -33, -28, -67, 59, -32, -42
DATA 23, 50, 33, -51, -26, 31, -43, 45, -26, 17, -39, 23, 29, -30, -11, 16, -24, -21, -27, 9, -31, -23, -32, -37, 39, 27, -34, -19, -67, 57, -35, -29
DATA 24, 56, 38, -41, -32, 33, -44, 48, -21, 11, -41, 13, 15, -27, -9, 27, -26, -21, -25, 10, -27, -24, -24, -67, 39, 31, -34, -19, -71, 55, -39, -24
DATA 34, 53, 37, -56, -27, 51, -33, 47, -30, 19, -40, 26, 56, -25, -15, 32, -27, -22, -23, -2, -28, -29, -32, -31, 47, 27, -34, -22, -68, 56, -36, -44
DATA 26, 52, 36, -55, -25, 35, -42, 46, -37, 13, -33, 18, 27, -26, -15, 25, -31, -19, -26, 3, -28, -28, -31, -23, 40, 31, -33, -19, -68, 51, -37, -32
DATA 24, 58, 36, -40, -28, 30, -41, 47, -21, 17, -40, 9, 19, -28, -11, 32, -20, -22, -24, 11, -25, -23, -26, -67, 36, 34, -34, -20, -72, 55, -42, -31
DATA 32, 50, 46, -63, -38, 40, -38, 49, -24, 13, -43, 22, 31, -32, -11, 24, -20, -30, -25, 12, -28, -23, -30, -39, 39, 21, -33, -21, -69, 59, -35, -36
DATA 34, 53, 41, -54, -29, 43, -37, 50, -33, 18, -36, 35, 38, -24, -16, 31, -27, -19, -25, -3, -30, -26, -32, -23, 45, 29, -31, -19, -70, 56, -37, -74
DATA 45, 50, 44, -52, -26, 31, -39, 45, -31, 13, -36, 3, 39, -35, -4, 37, -33, -25, -29, 1, -31, -27, -37, -26, -16, 33, -30, -16, -71, 56, -35, -45
DATA 17, 58, 37, -31, -25, 29, -42, 50, -18, 15, -36, 6, 23, -19, -19, 28, -18, -22, -22, 16, -26, -22, -29, -79, 38, 36, -34, -21, -76, 59, -46, -31
DATA 39, 51, 32, -47, -36, 39, -38, 43, -21, 14, -47, 28, 39, -37, -3, 32, -22, -30, -22, 9, -24, -29, -27, -49, 35, 6, -31, -17, -69, 61, -35, -41
DATA 36, 51, 33, -51, -25, 46, -31, 47, -30, 3, -47, 25, 41, -30, -8, 10, -28, -22, -27, 14, -29, -29, -35, -36, 48, 9, -32, -17, -70, 60, -33, -45
DATA 44, 55, 58, -58, -33, 24, -29, 55, -34, 24, -41, 35, 3, -30, -13, 32, -31, -22, -26, -4, -29, -22, -37, -28, 36, 38, -18, -18, -75, 62, -39, -117
DATA -4, -12, -3, 15, 14, -14, 38, -6, 3, -20, 9, -16, 2, 9, -125, 3, 25, 26, 26, 0, 25, 29, 34, 10, 11, -2, 23, -21, 22, -27, 8, 5
DATA -6, -13, -6, 14, 21, -10, 34, -5, 0, -18, -3, -18, -9, 2, -24, -6, 20, 20, 18, -3, 20, 19, 30, 3, -7, 3, 21, -17, 20, -20, 3, 7
DATA -7, -12, -4, 14, 28, -9, 33, -3, 4, -18, -3, -21, -9, 6, -18, -4, 18, 18, 17, -6, 19, 19, 28, 5, -12, 3, 20, -17, 21, -21, 1, 9
DATA -7, -10, -5, 16, 20, -8, 30, -1, 5, -11, -2, -12, -3, 4, -14, -6, 13, 14, 14, -4, 15, 16, 20, -1, -9, -1, 14, -16, 18, -18, 2, 6
DATA -8, -11, -8, 13, 10, -13, 23, -4, 5, -14, 7, -16, -6, 4, -25, -7, 9, 14, 13, 4, 13, 10, 16, 6, -3, -5, 14, -11, 19, -22, 8, 6
DATA -6, -13, -9, 16, 15, -12, 20, -6, 3, -11, 5, -16, -5, 0, -24, -7, 12, 13, 12, -3, 13, 13, 12, 9, 3, -8, 14, -12, 20, -22, 12, 5
DATA -6, -13, -8, 12, 22, -11, 21, -6, 6, -18, -4, -2, -11, 7, -21, -8, 13, 15, 14, -10, 13, 13, 15, 6, -7, -4, 15, -11, 20, -21, 9, 6
DATA -5, -12, -7, 18, 15, -7, 19, -5, 6, -10, -4, -3, -8, 2, -13, -6, 12, 11, 11, -6, 11, 12, 14, 1, -10, -1, 12, -10, 18, -19, 12, 7
DATA -9, -13, -5, 18, 10, -14, 14, -5, 5, -17, 11, -19, -5, 5, -21, -7, 5, 12, 11, -3, 11, 9, 11, 6, -4, -12, 13, -8, 19, -21, 11, 11
DATA -6, -13, -7, 15, 15, -9, 17, -10, 0, -11, -3, 13, -19, 5, -19, -10, 12, 11, 9, -8, 11, 11, 11, 6, -8, -8, 14, -9, 19, -21, 12, 7
DATA -8, -15, -8, 14, 14, -10, 19, -9, 7, -14, -4, 2, -9, 7, -14, -9, 11, 9, 10, -17, 10, 11, 14, 3, -12, -4, 12, -10, 20, -20, 11, 11
DATA -10, -14, -7, 14, 14, -7, 16, -11, 2, -11, 5, -10, -11, 5, -13, -5, 9, 10, 10, -8, 10, 9, 10, 10, -11, -4, 11, -9, 19, -20, 10, 9
DATA -9, -15, -9, 12, 4, -13, 16, -17, -2, -8, 16, -14, -14, 8, -13, -9, 8, 10, 10, -13, 10, 9, 11, 12, -13, -6, 11, -8, 19, -20, 11, 14
DATA -7, -14, -10, 14, 9, -12, 12, -16, 6, -10, 9, -10, -16, 6, -21, -7, 7, 10, 9, -7, 11, 8, 9, 12, -3, -12, 11, -8, 21, -23, 13, 11
DATA -11, -14, -10, 9, 11, -7, 26, -18, 6, -7, 6, 36, -12, 2, -19, -15, 14, 7, 10, -19, 10, 11, 10, 16, -9, -4, 8, -12, 20, -19, 12, 9
DATA -6, -13, -7, 8, 13, -8, 8, -15, 7, -12, 4, -16, -11, 4, -11, -8, 12, 6, 9, -18, 10, 8, 7, 9, -12, -5, 8, -7, 20, -20, 12, 9
DATA -10, -15, -10, 8, 10, -38, 11, -5, -8, -17, -4, 7, -51, 12, -29, -9, 7, 17, 9, -24, 17, -6, 11, 22, -5, -9, 10, -8, 19, -28, 19, 19
DATA -18, -22, -18, 14, 0, -42, 8, -9, -2, -11, -22, -19, 5, 25, -20, -33, -17, 8, 5, -17, 14, -25, 7, 2, -11, -29, 10, -7, 25, -27, 17, 28
DATA -17, -22, -16, 17, 18, -26, 16, -26, 0, -15, -17, 10, -22, 23, -24, -19, 5, 8, 11, -37, 14, -8, 13, 2, -16, -28, 13, -11, 22, -29, 16, 36
DATA -15, -18, -11, 11, 9, -26, 9, -17, -4, -8, 7, -48, -17, 12, -12, -10, 7, 10, 9, -17, 13, 1, 4, 1, -16, -4, 6, -8, 20, -22, 10, 25
DATA -16, -22, -16, 7, 5, -28, 13, -17, -18, 0, 10, -5, -34, 10, -14, -10, -23, 13, 8, -16, 5, 5, 7, 40, -11, -2, 11, -13, 25, -25, 14, 21
DATA -24, -28, -45, -6, -7, -65, 29, -51, -29, 8, -23, -29, -16, 16, -26, -35, -18, 24, -10, -29, -66, 19, 17, 48, -14, -60, 5, -20, 41, -15, 20, 25
DATA -33, -25, -55, -86, 9, -71, -25, -63, -3, 5, -16, 10, -17, 35, -28, -50, 10, 16, 8, -37, 22, 39, 9, 26, -29, -69, -12, -9, 40, -16, 16, 62
DATA -32, -16, -24, -66, 27, -120, 4, 18, 66, -68, -16, -19, -30, 82, -21, -26, 13, -41, 5, -35, 11, 21, 5, 4, -28, -72, 15, -8, 42, -19, 25, 104
DATA 23, -38, -13, 2, 32, 17, 51, -24, 40, -29, 0, 10, -21, -127, -35, -19, 19, -14, 30, 35, 40, 14, 37, 42, -23, -62, 42, -18, 60, -39, 10, -123
DATA 23, -35, -25, 2, 17, 8, 54, -19, 40, -15, -11, 17, -9, -90, -42, -21, 20, 0, 29, 29, 42, 36, 25, 7, -12, -64, -3, -17, 63, -36, 8, -92
DATA -5, -33, -22, 3, 32, 7, 51, -44, 35, -20, -8, 13, -12, -92, -38, -36, 27, -3, 33, 2, 34, 39, 37, 12, -20, -67, 21, -17, 61, -39, 7, -87
DATA -38, -31, -31, -38, -2, 48, -1, -76, -56, -55, -7, -5, -119, 96, -24, -25, 23, 22, 13, -21, 14, 2, 12, 8, -29, -56, -51, -7, 31, -36, 3, 127
DATA -8, 1, 8, 5, -9, 0, 6, -13, -3, -11, -7, 6, -3, -2, -6, -1, -2, -5, -8, 5, -22, -3, -9, -7, 1, 13, 0, -6, -14, -7, 2, 5
DATA -4, -1, 10, -4, -12, 1, -4, -6, -10, 7, 7, -2, 2, -2, 14, -2, 7, -1, 5, -7, 11, 4, 0, -2, 15, 3, -11, -1, 2, 0, -14, -2
DATA -15, -3, -13, 14, -5, -2, 1, -5, 8, -2, -8, -3, -12, 10, 1, 14, -11, -9, 4, -5, -2, -2, 14, -11, -4, 3, 6, -11, -10, 1, 9, -6
DATA 6, -3, 10, 13, -2, -9, -6, -4, -5, -2, -11, -1, -5, -4, 4, -6, 1, -25, -4, 3, -6, -4, -8, -3, 0, -9, 0, 8, -10, 1, -6, -9
DATA -29, -40, -20, 20, 35, -36, 59, -36, 25, -38, 10, -13, -47, -20, -97, -18, 37, 36, 39, -19, 41, 38, 55, 16, -16, -28, 52, -24, 61, -75, 18, -9
DATA -20, -39, -23, 13, 40, -36, 53, -29, 19, -36, 9, -11, -30, -60, -51, -24, 41, 44, 38, -35, 45, 40, 60, 24, -23, -26, 50, -26, 63, -67, 16, -41
DATA -16, -39, -19, 18, 26, -32, 57, -25, 13, -39, 4, -2, -35, -54, -47, -14, 44, -4, 45, -41, 46, 45, 58, 18, -23, -29, 51, -26, 61, -67, 15, -37
DATA -17, -40, -23, 6, 63, -30, 56, -32, 48, -32, 26, -3, -26, -27, -51, -25, 45, 36, 43, -25, 45, 42, 53, 45, -26, -26, 48, -30, 60, -69, 12, -16
DATA -20, -43, -26, 22, 30, -23, 46, -44, 22, -29, 14, -5, -60, -57, -53, -22, 46, 34, 39, 14, 44, 44, 59, 14, -28, -31, 52, -24, 60, -70, 13, -32
DATA -16, -42, -20, 11, 37, -27, 57, -32, 28, -38, 6, -11, -37, -44, -57, -23, 41, 36, 38, -25, 43, 40, 54, 18, -20, -28, 54, -23, 57, -64, 15, -35
DATA -14, -41, -20, 15, 34, -29, 53, -30, 26, -42, 5, 0, -40, -63, -49, -20, 48, 43, -34, -34, 45, 44, 57, 27, -24, -30, 51, -24, 60, -63, 12, -57
DATA -13, -40, -22, 21, 61, -20, 58, -31, 52, -37, 10, -3, -26, -43, -47, -25, 45, 43, 45, -26, 45, 46, 56, 15, -21, -28, 55, -27, 57, -68, 12, -34
DATA -2, -42, -24, 15, 35, -15, 53, -35, 31, -37, 5, -3, -40, -63, -55, -19, 41, 38, 37, -20, 46, 44, 59, 19, -21, -26, 55, -24, 58, -64, 16, -58
DATA -14, -42, -24, 13, 34, -27, 60, -33, 21, -36, 7, -4, -37, -39, -58, -22, 39, 35, 42, -21, 45, 44, 56, 21, -24, -28, 51, -21, 57, -67, 16, -31
DATA -18, -41, -22, 16, 59, -20, 56, -29, 55, -40, 9, -9, -25, -45, -47, -21, 45, 40, 46, -25, 48, 46, 56, 13, -24, -28, 53, -27, 57, -67, 11, -31
DATA -11, -39, -23, 21, 42, -27, 50, -33, 32, -33, 13, -2, -36, -54, -50, -21, 38, 39, 43, -29, 41, 42, 57, 26, -29, -21, 55, -24, 63, -66, 17, -46
DATA -3, -43, -22, 15, 34, -30, 53, -29, 15, -39, 5, -16, -30, -96, -55, -22, 42, 39, 46, -33, 47, 43, 61, 16, -28, -27, 46, -25, 63, -65, 13, -79
DATA -7, -42, -23, 13, 32, -22, 52, -29, 21, -36, 2, 12, -46, -57, -54, -21, 45, 31, 43, -12, 44, 48, 56, 20, -27, -26, 53, -22, 56, -65, 16, -48
DATA -22, -42, -24, 16, 52, -20, 53, -30, 34, -42, 14, -26, -24, -37, -66, -19, 41, 35, 41, -31, 40, 43, 48, 16, -25, -25, 56, -27, 56, -71, 12, -18
DATA -10, -39, -23, 16, 44, -20, 51, -38, 38, -37, 0, -1, -33, -56, -47, -18, 32, 43, 41, -31, 44, 42, 57, 15, -24, -32, 51, -25, 61, -65, 17, -43
DATA -20, -41, -24, 13, 34, -27, 47, -30, 23, -45, -4, -9, -33, -32, -48, -25, 46, -29, 46, -33, 49, 46, 59, 20, -28, -21, 53, -24, 61, -65, 12, -21
DATA -11, -42, -25, 16, 53, -19, 54, -31, 42, -33, 13, -19, -26, -60, -48, -13, 46, 43, 44, -20, 42, 45, 52, 3, -26, -22, 57, -29, 56, -66, 1, -47
DATA -9, -42, -24, 18, 37, -26, 55, -29, 31, -37, 10, -2, -35, -41, -55, -22, 37, 35, 40, -26, 43, 46, 55, 23, -25, -24, 54, -23, 58, -65, 18, -33
DATA -9, -40, -22, 15, 41, -26, 50, -31, 17, -43, 3, -11, -32, -77, -48, -23, 47, 46, 41, -31, 45, 40, 60, 19, -28, -31, 49, -26, 63, -65, 16, -58
DATA -13, -41, -28, 12, 37, -24, 47, -36, 16, -39, 2, -2, -44, -63, -49, -13, 43, 39, 44, -26, 46, 47, 59, 16, -24, -29, 54, -24, 60, -67, 13, -54
DATA -13, -42, -20, 20, 60, -19, 57, -32, 50, -33, 10, -10, -24, -42, -49, -21, 48, 44, 45, -24, 47, 46, 56, 9, -22, -29, 53, -26, 56, -66, 8, -27
DATA -3, -41, -24, 14, 32, -18, 59, -32, 28, -35, 6, 7, -40, -47, -51, -19, 42, 32, 41, -16, 44, 45, 56, 20, -22, -30, 53, -20, 55, -62, 15, -43
DATA -8, -41, -22, 11, 35, -31, 56, -32, 16, -33, 5, -17, -36, -41, -53, -21, 43, 35, 41, -27, 42, 47, 57, 21, -21, -26, 55, -24, 58, -67, 15, -37
DATA -10, -41, -22, 22, 61, -21, 56, -30, 55, -36, 13, -10, -25, -40, -47, -20, 47, 42, 43, -26, 46, 47, 56, 18, -22, -29, 55, -27, 57, -68, 13, -32
DATA 0, -39, -22, 19, 41, -16, 54, -35, 35, -35, 6, 2, -26, -44, -49, -24, 43, 38, 41, -28, 47, 38, 60, 22, -20, -33, 50, -21, 60, -64, 16, -40
DATA -3, -41, -22, 16, 33, -15, 60, -34, 30, -34, 5, 12, -44, -56, -51, -18, 42, 37, 38, -17, 45, 45, 59, 17, -23, -26, 53, -23, 56, -62, 13, -57
DATA -17, -42, -19, 8, 32, -27, 59, -34, 19, -34, 6, -12, -34, -79, -73, -20, 49, 40, 38, -19, 42, 36, 57, 19, -25, -24, 52, -26, 60, -68, 15, -64
DATA -2, -41, -22, 10, 61, -25, 59, -26, 45, -37, 19, -8, -25, -55, -47, -18, 45, 39, 41, -26, 46, 43, 55, 36, -24, -34, 55, -31, 58, -62, 12, -42
DATA 0, -40, -25, 17, 37, -25, 50, -31, 32, -39, 5, -4, -38, -56, -48, -21, 39, 37, 42, -24, 45, 42, 57, 14, -24, -30, 54, -26, 59, -63, 14, -47
DATA 5, -43, -26, 15, 39, -15, 56, -33, 27, -36, 4, -10, -27, -80, -49, -23, 28, 41, 46, -26, 44, 44, 55, 15, -20, -28, 44, -26, 60, -63, 10, -70
DATA -15, -41, -23, 13, 31, -20, 54, -37, 27, -32, 10, -8, -54, -76, -53, -32, 45, 43, 39, 17, 39, 41, 56, 16, -23, -28, 57, -24, 59, -64, 13, -71
DATA 21, 41, 23, 25, -9, 2, 35, -6, 32, 52, 57, 27, 26, 64, 47, 22, 22, 19, 21, 26, 22, 22, -7, 35, 22, 32, 27, 61, 64, 61, 55, 36
DATA -3424, -12416, -3761, 7804, -10113, 8117, 6021, 10809, 5521, 8065, -10361, -3198, -4265, -8498, -11646, -3658, 4928, 3921, 3455, -4437, 4477, 4363, -14325, 9906, -3861, -6273, 6069, 11385, 24192, -15214, -12893, 13174
DATA -175679

