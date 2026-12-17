/* Chess AI by PewPlay — original engine and interface, written from scratch.
   Full rules: castling, en passant, promotion, check/checkmate, stalemate,
   threefold repetition, fifty-move rule, insufficient material.
   Modes: vs Computer (Easy/Normal/Hard, play White or Black), 2 players on
   this device, Online with the common PewPlay lobby (host is the referee;
   turn-based, so no realtime latency module is needed).
   Shell: chess-club look (green felt, ivory, brass), zero bars: mode
   top-left, big material scoreboard + status top-centre, red fullscreen
   + pause/sound top-right (also in the menu), mini ping bottom-left
   (online only, ping/pong probes older clients simply ignore).
   Pieces are tapped or dragged directly: no touch buttons. */
(function () {
  'use strict';
  var GAME_ID = 'chess-ai';
  function $(id) { return document.getElementById(id); }
  function store(k, v) {
    try {
      if (v === undefined) return localStorage.getItem(GAME_ID + ':' + k);
      if (v === null) localStorage.removeItem(GAME_ID + ':' + k);
      else localStorage.setItem(GAME_ID + ':' + k, v);
    } catch (e) { return null; }
  }
  var reduced = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

  /* ================= chess engine (original) =================
     Board: array of 64, index 0 = a8 ... 63 = h1. Pieces are letters:
     uppercase = White, lowercase = Black, '' = empty square. */
  var START_FEN = 'rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1';
  var GLYPH = { k: '♚', q: '♛', r: '♜', b: '♝', n: '♞', p: '♟' };
  var NAME = { k: 'king', q: 'queen', r: 'rook', b: 'bishop', n: 'knight', p: 'pawn' };
  var VALUE = { p: 100, n: 320, b: 330, r: 500, q: 900, k: 0 };
  function fileOf(i) { return i % 8; }
  function rankOf(i) { return (i / 8) | 0; }            // 0 = rank 8, 7 = rank 1
  function sqName(i) { return 'abcdefgh'[fileOf(i)] + (8 - rankOf(i)); }
  function parseSq(s) { return (8 - (+s[1])) * 8 + 'abcdefgh'.indexOf(s[0]); }
  function colorOf(p) { return p ? (p === p.toUpperCase() ? 'w' : 'b') : ''; }
  function other(c) { return c === 'w' ? 'b' : 'w'; }

  function parseFen(fen) {
    var parts = String(fen).trim().split(/\s+/);
    var rows = parts[0].split('/');
    var board = new Array(64).fill('');
    for (var r = 0; r < 8; r++) {
      var f = 0, row = rows[r] || '';
      for (var j = 0; j < row.length; j++) {
        var ch = row[j];
        if (/\d/.test(ch)) f += +ch;
        else { board[r * 8 + f] = ch; f++; }
      }
    }
    return {
      board: board,
      turn: parts[1] === 'b' ? 'b' : 'w',
      castling: (parts[2] && parts[2] !== '-') ? parts[2] : '',
      ep: (parts[3] && parts[3] !== '-') ? parseSq(parts[3]) : -1,
      half: parseInt(parts[4] || '0', 10) || 0,
      full: parseInt(parts[5] || '1', 10) || 1
    };
  }
  function toFen(S) {
    var out = [];
    for (var r = 0; r < 8; r++) {
      var row = '', empty = 0;
      for (var f = 0; f < 8; f++) {
        var p = S.board[r * 8 + f];
        if (!p) empty++;
        else { if (empty) { row += empty; empty = 0; } row += p; }
      }
      if (empty) row += empty;
      out.push(row);
    }
    return out.join('/') + ' ' + S.turn + ' ' + (S.castling || '-') + ' ' +
      (S.ep >= 0 ? sqName(S.ep) : '-') + ' ' + S.half + ' ' + S.full;
  }
  function clone(S) {
    return { board: S.board.slice(), turn: S.turn, castling: S.castling, ep: S.ep, half: S.half, full: S.full };
  }

  var KNIGHT_D = [[1,2],[2,1],[2,-1],[1,-2],[-1,-2],[-2,-1],[-2,1],[-1,2]];
  var KING_D = [[1,0],[1,1],[0,1],[-1,1],[-1,0],[-1,-1],[0,-1],[1,-1]];
  var ROOK_D = [[1,0],[-1,0],[0,1],[0,-1]];
  var BISHOP_D = [[1,1],[1,-1],[-1,1],[-1,-1]];

  function attacked(board, sq, by) {
    var f = fileOf(sq), r = rankOf(sq), i, df, dr, nf, nr, p;
    // pawns: a white pawn attacks upward (toward rank 8 = smaller rank index)
    var pr = by === 'w' ? r + 1 : r - 1;
    if (pr >= 0 && pr < 8) {
      var pawn = by === 'w' ? 'P' : 'p';
      if (f > 0 && board[pr * 8 + f - 1] === pawn) return true;
      if (f < 7 && board[pr * 8 + f + 1] === pawn) return true;
    }
    var knight = by === 'w' ? 'N' : 'n', king = by === 'w' ? 'K' : 'k';
    for (i = 0; i < 8; i++) {
      nf = f + KNIGHT_D[i][0]; nr = r + KNIGHT_D[i][1];
      if (nf >= 0 && nf < 8 && nr >= 0 && nr < 8 && board[nr * 8 + nf] === knight) return true;
      nf = f + KING_D[i][0]; nr = r + KING_D[i][1];
      if (nf >= 0 && nf < 8 && nr >= 0 && nr < 8 && board[nr * 8 + nf] === king) return true;
    }
    var rook = by === 'w' ? 'R' : 'r', bishop = by === 'w' ? 'B' : 'b', queen = by === 'w' ? 'Q' : 'q';
    var dirs = [ROOK_D, BISHOP_D];
    for (var d = 0; d < 2; d++) {
      for (i = 0; i < 4; i++) {
        df = dirs[d][i][0]; dr = dirs[d][i][1]; nf = f; nr = r;
        while (true) {
          nf += df; nr += dr;
          if (nf < 0 || nf > 7 || nr < 0 || nr > 7) break;
          p = board[nr * 8 + nf];
          if (!p) continue;
          if (p === queen || p === (d === 0 ? rook : bishop)) return true;
          break;
        }
      }
    }
    return false;
  }
  function kingSq(board, color) {
    var k = color === 'w' ? 'K' : 'k';
    for (var i = 0; i < 64; i++) if (board[i] === k) return i;
    return -1;
  }
  function inCheck(S, color) { return attacked(S.board, kingSq(S.board, color), other(color)); }

  function pseudoMoves(S) {
    var moves = [], board = S.board, turn = S.turn;
    function add(from, to, extra) {
      var m = { from: from, to: to, piece: board[from], captured: board[to] || '', promo: '', castle: '', ep: false, dbl: false };
      if (extra) for (var k in extra) m[k] = extra[k];
      moves.push(m);
    }
    for (var i = 0; i < 64; i++) {
      var p = board[i];
      if (!p || colorOf(p) !== turn) continue;
      var f = fileOf(i), r = rankOf(i), t = p.toLowerCase(), j, nf, nr, q;
      if (t === 'p') {
        var dir = turn === 'w' ? -1 : 1;
        var startRank = turn === 'w' ? 6 : 1;
        var promoRank = turn === 'w' ? 0 : 7;
        var one = i + dir * 8;
        if (one >= 0 && one < 64 && !board[one]) {
          if (rankOf(one) === promoRank) ['q', 'r', 'b', 'n'].forEach(function (pr) { add(i, one, { promo: pr }); });
          else {
            add(i, one);
            var two = i + dir * 16;
            if (r === startRank && !board[two]) add(i, two, { dbl: true });
          }
        }
        [-1, 1].forEach(function (df) {
          nf = f + df; nr = r + dir;
          if (nf < 0 || nf > 7 || nr < 0 || nr > 7) return;
          var to = nr * 8 + nf;
          if (board[to] && colorOf(board[to]) !== turn) {
            if (nr === promoRank) ['q', 'r', 'b', 'n'].forEach(function (pr) { add(i, to, { promo: pr }); });
            else add(i, to);
          } else if (to === S.ep) {
            add(i, to, { ep: true, captured: turn === 'w' ? 'p' : 'P' });
          }
        });
      } else if (t === 'n' || t === 'k') {
        var ds = t === 'n' ? KNIGHT_D : KING_D;
        for (j = 0; j < 8; j++) {
          nf = f + ds[j][0]; nr = r + ds[j][1];
          if (nf < 0 || nf > 7 || nr < 0 || nr > 7) continue;
          q = board[nr * 8 + nf];
          if (!q || colorOf(q) !== turn) add(i, nr * 8 + nf);
        }
        if (t === 'k') {
          var home = turn === 'w' ? 60 : 4;
          if (i === home && !inCheck(S, turn)) {
            var enemy = other(turn);
            var rights = turn === 'w' ? ['K', 'Q'] : ['k', 'q'];
            // kingside: squares f,g empty and not attacked; rook on h
            if (S.castling.indexOf(rights[0]) >= 0 &&
                !board[home + 1] && !board[home + 2] &&
                board[home + 3] === (turn === 'w' ? 'R' : 'r') &&
                !attacked(board, home + 1, enemy) && !attacked(board, home + 2, enemy)) {
              add(i, home + 2, { castle: rights[0] });
            }
            if (S.castling.indexOf(rights[1]) >= 0 &&
                !board[home - 1] && !board[home - 2] && !board[home - 3] &&
                board[home - 4] === (turn === 'w' ? 'R' : 'r') &&
                !attacked(board, home - 1, enemy) && !attacked(board, home - 2, enemy)) {
              add(i, home - 2, { castle: rights[1] });
            }
          }
        }
      } else {
        var slide = t === 'r' ? ROOK_D : t === 'b' ? BISHOP_D : KING_D;
        for (j = 0; j < slide.length; j++) {
          nf = f; nr = r;
          while (true) {
            nf += slide[j][0]; nr += slide[j][1];
            if (nf < 0 || nf > 7 || nr < 0 || nr > 7) break;
            q = board[nr * 8 + nf];
            if (!q) add(i, nr * 8 + nf);
            else { if (colorOf(q) !== turn) add(i, nr * 8 + nf); break; }
          }
        }
      }
    }
    return moves;
  }

  function make(S, m) {
    var N = clone(S), board = N.board;
    var piece = board[m.from];
    board[m.from] = '';
    if (m.ep) board[m.to + (S.turn === 'w' ? 8 : -8)] = '';
    board[m.to] = m.promo ? (S.turn === 'w' ? m.promo.toUpperCase() : m.promo) : piece;
    if (m.castle) {
      var home = S.turn === 'w' ? 60 : 4;
      if (m.to === home + 2) { board[home + 1] = board[home + 3]; board[home + 3] = ''; }
      else { board[home - 1] = board[home - 4]; board[home - 4] = ''; }
    }
    var rights = N.castling;
    function drop(ch) { rights = rights.replace(ch, ''); }
    if (piece === 'K') { drop('K'); drop('Q'); }
    if (piece === 'k') { drop('k'); drop('q'); }
    if (m.from === 63 || m.to === 63) drop('K');
    if (m.from === 56 || m.to === 56) drop('Q');
    if (m.from === 7 || m.to === 7) drop('k');
    if (m.from === 0 || m.to === 0) drop('q');
    N.castling = rights;
    N.ep = m.dbl ? (m.from + m.to) / 2 : -1;
    N.half = (piece.toLowerCase() === 'p' || m.captured) ? 0 : S.half + 1;
    if (S.turn === 'b') N.full = S.full + 1;
    N.turn = other(S.turn);
    return N;
  }
  function legalMoves(S) {
    return pseudoMoves(S).filter(function (m) {
      var N = make(S, m);
      return !attacked(N.board, kingSq(N.board, S.turn), N.turn);
    });
  }
  function perft(S, depth) {
    if (depth === 0) return 1;
    var moves = legalMoves(S), nodes = 0;
    for (var i = 0; i < moves.length; i++) nodes += perft(make(S, moves[i]), depth - 1);
    return nodes;
  }
  function insufficientMaterial(board) {
    var rest = [];
    for (var i = 0; i < 64; i++) {
      var p = board[i];
      if (p && p.toLowerCase() !== 'k') rest.push({ p: p.toLowerCase(), sq: i });
    }
    if (rest.length === 0) return true;
    if (rest.length === 1) return rest[0].p === 'b' || rest[0].p === 'n';
    if (rest.length === 2 && rest[0].p === 'b' && rest[1].p === 'b') {
      var c0 = (fileOf(rest[0].sq) + rankOf(rest[0].sq)) % 2;
      var c1 = (fileOf(rest[1].sq) + rankOf(rest[1].sq)) % 2;
      return c0 === c1;
    }
    return false;
  }
  function posKey(S) {
    var epPart = '-';
    if (S.ep >= 0) {
      var canEp = legalMoves(S).some(function (m) { return m.ep; });
      if (canEp) epPart = sqName(S.ep);
    }
    return S.board.map(function (p) { return p || '.'; }).join('') + S.turn + (S.castling || '-') + epPart;
  }
  // Returns null if the game goes on, else {winner:'w'|'b'|'draw', reason:'...'}
  function gameResult(S, counts) {
    var moves = legalMoves(S);
    if (moves.length === 0) {
      if (inCheck(S, S.turn)) return { winner: other(S.turn), reason: 'checkmate' };
      return { winner: 'draw', reason: 'stalemate' };
    }
    if (insufficientMaterial(S.board)) return { winner: 'draw', reason: 'insufficient material' };
    if (S.half >= 100) return { winner: 'draw', reason: 'the fifty-move rule' };
    if (counts && (counts[posKey(S)] || 0) >= 3) return { winner: 'draw', reason: 'threefold repetition' };
    return null;
  }
  function san(S, m, legal) {
    var text;
    if (m.castle) {
      text = (m.castle === 'K' || m.castle === 'k') ? 'O-O' : 'O-O-O';
    } else if (m.piece.toLowerCase() === 'p') {
      text = m.captured ? 'abcdefgh'[fileOf(m.from)] + 'x' + sqName(m.to) : sqName(m.to);
      if (m.promo) text += '=' + m.promo.toUpperCase();
    } else {
      var letter = m.piece.toUpperCase();
      var others = legal.filter(function (x) {
        return x.to === m.to && x.from !== m.from && x.piece === m.piece;
      });
      var dis = '';
      if (others.length) {
        var sameFile = others.some(function (x) { return fileOf(x.from) === fileOf(m.from); });
        var sameRank = others.some(function (x) { return rankOf(x.from) === rankOf(m.from); });
        if (!sameFile) dis = 'abcdefgh'[fileOf(m.from)];
        else if (!sameRank) dis = String(8 - rankOf(m.from));
        else dis = sqName(m.from);
      }
      text = letter + dis + (m.captured ? 'x' : '') + sqName(m.to);
    }
    var N = make(S, m);
    if (inCheck(N, N.turn)) text += legalMoves(N).length === 0 ? '#' : '+';
    return text;
  }

  /* ================= computer opponent (original) =================
     Negamax with alpha-beta pruning and a capture-only quiescence search on
     Hard. The evaluation is material plus small positional terms computed
     from formulas (advancement, centrality, king shelter) — no third-party
     tables. Easy/Normal add noise so the computer makes human-like mistakes. */
  function evaluate(S) {  // centipawns from White's point of view
    var score = 0, board = S.board, queens = 0, i, p, t, f, r;
    for (i = 0; i < 64; i++) if (board[i] && board[i].toLowerCase() === 'q') queens++;
    var endgame = queens === 0;
    for (i = 0; i < 64; i++) {
      p = board[i];
      if (!p) continue;
      t = p.toLowerCase(); f = fileOf(i); r = rankOf(i);
      var centre = (3.5 - Math.abs(f - 3.5)) + (3.5 - Math.abs(r - 3.5));  // 0..7
      var v = VALUE[t];
      if (t === 'p') {
        var advance = p === 'P' ? (6 - r) : (r - 1);          // squares advanced
        v += advance * 7 + (f >= 2 && f <= 5 ? 6 : 0);
        if (advance >= 4) v += (advance - 3) * 16;            // passed-pawn push
      } else if (t === 'n') v += centre * 5;
      else if (t === 'b') v += centre * 3;
      else if (t === 'r') v += ((p === 'R' && r === 1) || (p === 'r' && r === 6)) ? 18 : 0;
      else if (t === 'q') v += centre * 1.5;
      else if (t === 'k') {
        if (endgame) v += centre * 6;
        else {
          v -= centre * 4;                                     // stay tucked away
          var shieldDir = p === 'K' ? -1 : 1, shield = 0;
          for (var df = -1; df <= 1; df++) {
            var nf = f + df, nr = r + shieldDir;
            if (nf >= 0 && nf < 8 && nr >= 0 && nr < 8 &&
                board[nr * 8 + nf] === (p === 'K' ? 'P' : 'p')) shield++;
          }
          v += shield * 9;
        }
      }
      score += colorOf(p) === 'w' ? v : -v;
    }
    return score;
  }
  function orderMoves(moves) {
    moves.sort(function (a, b) {
      var sa = (a.captured ? VALUE[a.captured.toLowerCase()] * 10 - VALUE[a.piece.toLowerCase()] / 10 : 0) + (a.promo ? 800 : 0);
      var sb = (b.captured ? VALUE[b.captured.toLowerCase()] * 10 - VALUE[b.piece.toLowerCase()] / 10 : 0) + (b.promo ? 800 : 0);
      return sb - sa;
    });
    return moves;
  }
  var searchDeadline = 0;
  function quiesce(S, alpha, beta, ply) {
    var stand = (S.turn === 'w' ? 1 : -1) * evaluate(S);
    if (stand >= beta) return beta;
    if (stand > alpha) alpha = stand;
    if (ply > 8) return alpha;
    var moves = orderMoves(legalMoves(S).filter(function (m) { return m.captured || m.promo; }));
    for (var i = 0; i < moves.length; i++) {
      var sc = -quiesce(make(S, moves[i]), -beta, -alpha, ply + 1);
      if (sc >= beta) return beta;
      if (sc > alpha) alpha = sc;
    }
    return alpha;
  }
  function search(S, depth, alpha, beta, ply, useQ) {
    if ((ply & 1) === 0 && Date.now() > searchDeadline) throw 'timeout';
    if (S.half >= 100 || insufficientMaterial(S.board)) return 0;
    var moves = legalMoves(S);
    if (moves.length === 0) return inCheck(S, S.turn) ? -100000 + ply : 0;
    if (depth === 0) {
      return useQ ? quiesce(S, alpha, beta, ply)
                  : (S.turn === 'w' ? 1 : -1) * evaluate(S);
    }
    orderMoves(moves);
    var best = -Infinity;
    for (var i = 0; i < moves.length; i++) {
      var sc = -search(make(S, moves[i]), depth - 1, -beta, -alpha, ply + 1, useQ);
      if (sc > best) best = sc;
      if (sc > alpha) alpha = sc;
      if (alpha >= beta) break;
    }
    return best;
  }
  function cpuChoose(S, level) {
    var moves = orderMoves(legalMoves(S));
    if (!moves.length) return null;
    if (level === 0 && Math.random() < 0.22) {
      return moves[(Math.random() * moves.length) | 0];       // Easy blunders sometimes
    }
    var depth = [1, 2, 3][level];
    var noise = [170, 35, 0][level];
    searchDeadline = Date.now() + 2200;
    var best = null, bestScore = -Infinity, alpha = -Infinity;
    for (var i = 0; i < moves.length; i++) {
      var sc;
      try {
        sc = -search(make(S, moves[i]), depth - 1, -Infinity, -alpha, 1, level === 2);
      } catch (e) { break; }                                   // keep best found so far
      sc += (Math.random() * 2 - 1) * noise;
      if (sc > bestScore) { bestScore = sc; best = moves[i]; }
      if (sc > alpha) alpha = sc;
    }
    return best || moves[0];
  }

  /* ================= interface ================= */
  var startEl = $('start'), gameEl = $('game-screen'), boardEl = $('board');
  var statusEl = $('hud-status'), modeEl = $('hud-mode-name'), movesEl = $('moves');
  var hudModeEl = $('hud-mode'), hudModeSub = $('hud-mode-sub');
  var scoreEl = $('scoreboard'), pingEl = $('ping'), pingMs = $('ping-ms');
  var btnFs = $('btn-fullscreen');
  var overlayEl = $('overlay'), promoEl = $('promo');
  var level = Math.min(2, Math.max(0, parseInt(store('level') || '1', 10) || 0));
  var sidePref = store('side') === 'b' ? 'b' : 'w';
  var muted = store('muted') === '1';

  var mode = 'cpu';               // 'cpu' | 'duo' | 'online'
  var playing = false, panelOpen = false;
  var S = parseFen(START_FEN);
  var records = [];               // {san, cap, from, to, color}
  var counts = {};                // position key -> times seen
  var undoStack = [];             // snapshots before each move (offline)
  var over = null;                // {winner, reason} once finished
  var humanColor = 'w';           // vs computer
  var myColor = 'w';              // online
  var orientation = 'w';
  var selected = -1, selectedMoves = [];
  var focusSq = 52;               // e2, roving tabindex
  var cpuThinking = false, recorded = false;
  var drawOfferBy = '';           // colour that offered a draw, '' = none
  var pendingPromo = null;        // {from, to}
  var lastMove = null;            // {from, to}
  var drag = null;

  /* ----- sound (WebAudio, generated) ----- */
  var audioCtx = null;
  function tone(freq, dur, type, gain, delay) {
    if (muted) return;
    try {
      if (!audioCtx) audioCtx = new (window.AudioContext || window.webkitAudioContext)();
      if (audioCtx.state === 'suspended') audioCtx.resume();
      var t0 = audioCtx.currentTime + (delay || 0);
      var o = audioCtx.createOscillator(), g = audioCtx.createGain();
      o.type = type || 'sine'; o.frequency.value = freq;
      g.gain.setValueAtTime(gain || 0.08, t0);
      g.gain.exponentialRampToValueAtTime(0.0001, t0 + dur);
      o.connect(g); g.connect(audioCtx.destination);
      o.start(t0); o.stop(t0 + dur + 0.02);
    } catch (e) {}
  }
  function sClick() { tone(660, 0.07, 'triangle', 0.05); }
  function sMove(capture, castle, check) {
    if (castle) { tone(392, 0.1, 'triangle', 0.09); tone(523, 0.12, 'triangle', 0.09, 0.09); }
    else if (capture) { tone(220, 0.09, 'square', 0.05); tone(147, 0.14, 'triangle', 0.1, 0.03); }
    else tone(330, 0.08, 'triangle', 0.09);
    if (check) tone(880, 0.16, 'sine', 0.07, 0.1);
  }
  function sEnd(win) {
    if (win === 'draw') { tone(440, 0.18, 'sine', 0.08); tone(440, 0.24, 'sine', 0.08, 0.18); }
    else if (win) [523, 659, 784].forEach(function (f, i) { tone(f, 0.2, 'triangle', 0.09, i * 0.13); });
    else [392, 330, 262].forEach(function (f, i) { tone(f, 0.22, 'triangle', 0.08, i * 0.15); });
  }

  /* ----- board DOM ----- */
  var sqEls = [];
  for (var bi = 0; bi < 64; bi++) {
    var b = document.createElement('button');
    b.type = 'button'; b.className = 'sq'; b.setAttribute('role', 'gridcell');
    boardEl.appendChild(b); sqEls.push(b);
  }
  function displayOrder() {
    var order = [], r, f;
    if (orientation === 'w') {
      for (r = 0; r < 8; r++) for (f = 0; f < 8; f++) order.push(r * 8 + f);
    } else {
      for (r = 7; r >= 0; r--) for (f = 7; f >= 0; f--) order.push(r * 8 + f);
    }
    return order;
  }
  function colorName(c) { return c === 'w' ? 'White' : 'Black'; }
  function playerLabel(c) {
    if (mode === 'cpu') return c === humanColor ? 'You' : 'Computer';
    if (mode === 'online') return c === myColor ? 'You' : 'Rival';
    return c === 'w' ? 'Player 1' : 'Player 2';
  }
  function capturedBy(c) {
    return records.filter(function (x) { return x.color === c && x.cap; })
      .map(function (x) { return x.cap; })
      .sort(function (a, b2) { return VALUE[b2.toLowerCase()] - VALUE[a.toLowerCase()]; });
  }
  function materialDiff() {  // positive = White ahead, in pawns
    var d = 0;
    S.board.forEach(function (p) { if (p) d += (colorOf(p) === 'w' ? 1 : -1) * VALUE[p.toLowerCase()]; });
    return d / 100;
  }
  function render() {
    var order = displayOrder();
    var checkSq = inCheck(S, S.turn) ? kingSq(S.board, S.turn) : -1;
    var targets = {};
    selectedMoves.forEach(function (m) { targets[m.to] = m; });
    order.forEach(function (sq, pos) {
      var el = sqEls[pos], f = fileOf(sq), r = rankOf(sq), p = S.board[sq];
      el.dataset.sq = sq;
      el.className = 'sq ' + ((f + r) % 2 === 0 ? 'light' : 'dark') +
        (sq === selected ? ' selected' : '') +
        (lastMove && (sq === lastMove.from || sq === lastMove.to) ? ' last' : '') +
        (sq === checkSq ? ' check' : '');
      el.tabIndex = sq === focusSq ? 0 : -1;
      var html = '';
      if (pos % 8 === 0) html += '<span class="coord rank">' + (8 - r) + '</span>';
      if (pos >= 56) html += '<span class="coord file">' + 'abcdefgh'[f] + '</span>';
      if (targets[sq]) html += '<span class="marker' + (targets[sq].captured ? ' capture' : '') + '"></span>';
      if (p && !(drag && drag.active && drag.from === sq)) {
        html += '<span class="piece ' + colorOf(p) + '">' + GLYPH[p.toLowerCase()] + '</span>';
      }
      el.innerHTML = html;
      el.setAttribute('aria-label', sqName(sq) + (p ? ', ' + colorName(colorOf(p)).toLowerCase() + ' ' + NAME[p.toLowerCase()] : ', empty') +
        (targets[sq] ? ', legal move' : ''));
    });
    // player rows
    var top = other(orientation), bottom = orientation, diff = materialDiff();
    [['top', top], ['bottom', bottom]].forEach(function (pair) {
      var c = pair[1];
      $('name-' + pair[0]).innerHTML = '<span class="dot-color ' + c + '"></span>' +
        playerLabel(c) + ' · ' + colorName(c) + (S.turn === c && !over ? ' ●' : '');
      var caps = capturedBy(c);
      $('cap-' + pair[0]).innerHTML = caps.map(function (p) {
        return '<span class="c' + colorOf(p) + '">' + GLYPH[p.toLowerCase()] + '</span>';
      }).join('');
      var mine = c === 'w' ? diff : -diff;
      $('diff-' + pair[0]).textContent = mine > 0 ? '+' + mine : '';
    });
    // move list
    var html2 = '';
    for (var i = 0; i < records.length; i += 2) {
      html2 += '<li><span class="no">' + (i / 2 + 1) + '.</span>' +
        '<span class="mv' + (i === records.length - 1 ? ' now' : '') + '">' + records[i].san + '</span>' +
        (records[i + 1] ? '<span class="mv' + (i + 1 === records.length - 1 ? ' now' : '') + '">' + records[i + 1].san + '</span>' : '') +
        '</li>';
    }
    movesEl.innerHTML = html2 || '<li><span class="mv">No moves yet</span></li>';
    movesEl.scrollTop = movesEl.scrollHeight;
    updateStatus();
    $('btn-undo').disabled = mode === 'online' || !undoStack.length || cpuThinking || !!over;
    $('btn-draw').disabled = !!over || cpuThinking || drawOfferBy === myOfferColor();
    $('btn-resign').disabled = !!over;
  }
  function myOfferColor() {
    if (mode === 'cpu') return humanColor;
    if (mode === 'online') return myColor;
    return S.turn;
  }
  function statusText() {
    if (over) {
      if (over.winner === 'draw') return 'Draw — ' + over.reason;
      return colorName(over.winner) + ' wins — ' + over.reason;
    }
    if (mode === 'online' && waitingRival) return 'Waiting for your rival…';
    if (cpuThinking) return 'Computer is thinking…';
    var check = inCheck(S, S.turn) ? 'Check! ' : '';
    if (mode === 'cpu') return check + (S.turn === humanColor ? 'Your move (' + colorName(S.turn) + ')' : 'Computer to move');
    if (mode === 'online') return check + (S.turn === myColor ? 'Your move (' + colorName(S.turn) + ')' : 'Rival to move (' + colorName(S.turn) + ')');
    return check + colorName(S.turn) + ' to move';
  }
  function updateStatus() {
    statusEl.textContent = statusText();
    modeEl.textContent = mode === 'cpu' ? 'vs Computer'
      : mode === 'online' ? 'Online' : '2 players';
    hudModeSub.textContent = mode === 'cpu'
      ? ['Easy', 'Normal', 'Hard'][level] + ' · you are ' + colorName(humanColor)
      : mode === 'online' ? 'checkmate wins · you are ' + colorName(myColor)
      : 'White vs Black · one device';
    var diff = materialDiff();
    $('sb-name-w').textContent = playerLabel('w') + ' · White';
    $('sb-name-b').textContent = playerLabel('b') + ' · Black';
    $('sb-score-w').textContent = diff > 0 ? '+' + diff : '0';
    $('sb-score-b').textContent = diff < 0 ? '+' + (-diff) : '0';
    $('sb-side-w').classList.toggle('turn', !over && S.turn === 'w');
    $('sb-side-b').classList.toggle('turn', !over && S.turn === 'b');
    $('sb-move').textContent = over ? 'Game over' : 'Move ' + (Math.floor(records.length / 2) + 1);
    updatePing();
  }
  /* mini ping (online only) */
  var pingRtt = null;
  function updatePing() {
    var show = playing && mode === 'online' && pingRtt != null;
    pingEl.classList.toggle('hidden', !show);
    if (show) {
      var ms = Math.round(pingRtt);
      pingMs.textContent = ms + ' ms';
      pingEl.className = ms <= 150 ? '' : ms <= 400 ? 'warn' : 'bad';
    }
  }
  function pingProbe() { if (room) sendOnline({ k: 'ping', t: performance.now() }); }
  function pingReceive(d) {
    if (!d) return false;
    if (d.k === 'ping') { sendOnline({ k: 'pong', t: d.t }); return true; }
    if (d.k === 'pong') {
      if (d.t) { var r = performance.now() - d.t; pingRtt = pingRtt == null ? r : pingRtt + (r - pingRtt) * 0.4; updatePing(); }
      return true;
    }
    return false;
  }

  /* ----- game flow ----- */
  function snapshot() {
    return JSON.stringify({ S: S, records: records, counts: counts, lastMove: lastMove });
  }
  function resetGame() {
    S = parseFen(START_FEN);
    records = []; counts = {}; undoStack = [];
    counts[posKey(S)] = 1;
    over = null; selected = -1; selectedMoves = [];
    cpuThinking = false; recorded = false; drawOfferBy = '';
    pendingPromo = null; lastMove = null;
    focusSq = orientation === 'w' ? 52 : 12;
  }
  function humanTurn() {
    if (!playing || over || panelOpen || pendingPromo) return false;
    if (mode === 'duo') return true;
    if (mode === 'cpu') return S.turn === humanColor && !cpuThinking;
    return S.turn === myColor && !waitingConfirm;
  }
  function applyMove(m) {
    var legal = legalMoves(S);
    var text = san(S, m, legal);
    if (mode !== 'online') undoStack.push(snapshot());
    records.push({ san: text, cap: m.captured || '', from: m.from, to: m.to, color: S.turn });
    S = make(S, m);
    lastMove = { from: m.from, to: m.to };
    selected = -1; selectedMoves = [];
    drawOfferBy = '';
    var key = posKey(S);
    counts[key] = (counts[key] || 0) + 1;
    var res = gameResult(S, counts);
    sMove(!!m.captured, !!m.castle, inCheck(S, S.turn) && !res);
    render();
    if (res) finishGame(res);
    else {
      saveOffline();
      if (mode === 'cpu' && S.turn !== humanColor) scheduleCpu();
    }
  }
  function finishGame(res) {
    over = res;
    store('save', null);
    render();
    var mine = mode === 'cpu' ? humanColor : mode === 'online' ? myColor : '';
    if (mode === 'cpu' && !recorded) {
      recorded = true;
      var k = res.winner === 'draw' ? 'draws' : res.winner === mine ? 'wins' : 'losses';
      store(k, String((parseInt(store(k) || '0', 10) || 0) + 1));
    }
    sEnd(res.winner === 'draw' ? 'draw' : mine ? res.winner === mine : true);
    var title, text;
    if (res.winner === 'draw') { title = 'Draw'; text = 'The game is drawn by ' + res.reason + '.'; }
    else {
      title = 'Checkmate';
      if (res.reason !== 'checkmate') title = 'Game over';
      text = colorName(res.winner) + ' wins by ' + res.reason + '.' +
        (mine ? (res.winner === mine ? ' Well played!' : ' Better luck next time.') : '');
      if (res.reason === 'resignation') text = colorName(other(res.winner)) + ' resigned. ' + colorName(res.winner) + ' wins.' +
        (mine ? (res.winner === mine ? ' Well played!' : '') : '');
    }
    setTimeout(function () {
      if (!playing) return;
      showPanel(title, text,
        mode === 'online' ? 'Rematch' : 'Play again',
        function () {
          hidePanel();
          if (mode === 'online') requestRematch();
          else { resetGame(); render(); maybeCpuFirst(); }
        },
        'Main menu', openMenu);
    }, reduced ? 60 : 650);
  }
  function scheduleCpu() {
    cpuThinking = true; render();
    setTimeout(function () {
      if (!playing || mode !== 'cpu' || over) { cpuThinking = false; return; }
      var m = cpuChoose(S, level);
      cpuThinking = false;
      if (m) applyMove(m); else render();
    }, reduced ? 120 : 480);
  }
  function maybeCpuFirst() {
    if (mode === 'cpu' && S.turn !== humanColor && !over) scheduleCpu();
  }
  function saveOffline() {
    if (mode === 'online' || over) return;
    store('save', JSON.stringify({
      mode: mode, level: level, humanColor: humanColor, orientation: orientation,
      S: S, records: records, counts: counts, undoStack: undoStack.slice(-80), lastMove: lastMove
    }));
  }

  /* ----- selecting and moving ----- */
  function select(sq) {
    selected = sq;
    selectedMoves = legalMoves(S).filter(function (m) { return m.from === sq; });
    focusSq = sq;
    render();
  }
  function tryMove(from, to) {
    var options = legalMoves(S).filter(function (m) { return m.from === from && m.to === to; });
    if (!options.length) return false;
    if (options.length > 1) {           // promotion: ask which piece
      pendingPromo = { from: from, to: to };
      showPromo(S.turn);
      return true;
    }
    commitMove(options[0]);
    return true;
  }
  function commitMove(m) {
    if (mode === 'online' && room && !room.isHost) {
      waitingConfirm = true;
      var msg = { k: 'move', from: m.from, to: m.to, promo: m.promo || '', seq: appliedSeq };
      if (!room.sendDirect(msg, { reliable: true })) room.send('move', msg);
      selected = -1; selectedMoves = [];
      statusEl.textContent = 'Move sent…';
      render();
      return;
    }
    applyMove(m);
    if (mode === 'online' && room && room.isHost) broadcast();
  }
  function activate(sq) {
    if (!humanTurn()) return;
    focusSq = sq;
    if (selected >= 0 && sq !== selected && tryMove(selected, sq)) return;
    var p = S.board[sq];
    if (p && colorOf(p) === S.turn) { select(sq); sClick(); }
    else { selected = -1; selectedMoves = []; render(); }
  }
  function showPromo(color) {
    promoEl.querySelectorAll('.promo-btn').forEach(function (btn) {
      btn.textContent = GLYPH[btn.dataset.promo];
      btn.className = 'promo-btn ' + color;
    });
    promoEl.classList.remove('hidden');
    var first = promoEl.querySelector('.promo-btn');
    if (first) first.focus();
  }
  promoEl.querySelectorAll('.promo-btn').forEach(function (btn) {
    btn.addEventListener('click', function () {
      btn.blur();
      if (!pendingPromo) return;
      var from = pendingPromo.from, to = pendingPromo.to;
      pendingPromo = null;
      promoEl.classList.add('hidden');
      var m = legalMoves(S).filter(function (x) {
        return x.from === from && x.to === to && x.promo === btn.dataset.promo;
      })[0];
      if (m) commitMove(m);
    });
  });
  $('promo-cancel').addEventListener('click', function (e) {
    e.currentTarget.blur();
    pendingPromo = null;
    promoEl.classList.add('hidden');
    render();
  });

  /* pointer: tap-tap and drag */
  function squareAt(x, y) {
    var el = document.elementFromPoint(x, y);
    var sqEl = el && el.closest ? el.closest('.sq') : null;
    return sqEl ? +sqEl.dataset.sq : -1;
  }
  boardEl.addEventListener('pointerdown', function (e) {
    if (!humanTurn()) return;
    var sq = squareAt(e.clientX, e.clientY);
    if (sq < 0) return;
    e.preventDefault();
    boardEl.setPointerCapture(e.pointerId);
    if (selected >= 0 && sq !== selected && tryMove(selected, sq)) { drag = null; return; }
    var p = S.board[sq];
    if (p && colorOf(p) === S.turn) {
      select(sq);
      drag = { id: e.pointerId, from: sq, sx: e.clientX, sy: e.clientY, active: false, piece: p };
    } else {
      selected = -1; selectedMoves = []; focusSq = sq; render();
      drag = null;
    }
  });
  boardEl.addEventListener('pointermove', function (e) {
    if (!drag || e.pointerId !== drag.id) return;
    if (!drag.active && Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy) > 9) {
      drag.active = true;
      var ghost = document.createElement('div');
      ghost.id = 'drag-ghost';
      ghost.className = colorOf(drag.piece);
      ghost.textContent = GLYPH[drag.piece.toLowerCase()];
      ghost.style.fontSize = Math.round(boardEl.clientWidth / 10.2) + 'px';
      document.body.appendChild(ghost);
      render();
    }
    if (drag.active) {
      var g = $('drag-ghost');
      if (g) { g.style.left = e.clientX + 'px'; g.style.top = e.clientY + 'px'; }
    }
  });
  function endDrag(e, drop) {
    if (!drag || e.pointerId !== drag.id) return;
    var d = drag; drag = null;
    var g = $('drag-ghost');
    if (g) g.remove();
    if (drop && d.active) {
      var sq = squareAt(e.clientX, e.clientY);
      if (sq >= 0 && sq !== d.from && tryMove(d.from, sq)) return;
      render();   // invalid drop: piece stays selected
    } else if (d.active) render();
  }
  boardEl.addEventListener('pointerup', function (e) { endDrag(e, true); });
  boardEl.addEventListener('pointercancel', function (e) { endDrag(e, false); });
  boardEl.addEventListener('contextmenu', function (e) { e.preventDefault(); });
  boardEl.addEventListener('focusin', function (e) {
    var sqEl = e.target.closest ? e.target.closest('.sq') : null;
    if (sqEl && +sqEl.dataset.sq !== focusSq) { focusSq = +sqEl.dataset.sq; render(); }
  });
  boardEl.addEventListener('keydown', function (e) {
    var f = fileOf(focusSq), r = rankOf(focusSq);
    var flip = orientation === 'b' ? -1 : 1, handled = true;
    if (e.key === 'ArrowLeft') f -= flip;
    else if (e.key === 'ArrowRight') f += flip;
    else if (e.key === 'ArrowUp') r -= flip;
    else if (e.key === 'ArrowDown') r += flip;
    else if (e.key === 'Enter' || e.key === ' ') { activate(focusSq); }
    else handled = false;
    if (handled) {
      e.preventDefault();
      f = Math.max(0, Math.min(7, f)); r = Math.max(0, Math.min(7, r));
      focusSq = r * 8 + f;
      render();
      var el = boardEl.querySelector('[data-sq="' + focusSq + '"]');
      if (el) el.focus({ preventScroll: true });
    }
  });

  /* ----- panels ----- */
  var primaryFn = null, secondaryFn = null, panelKind = '';
  function showPanel(eyebrow, text, primary, pf, secondary, sf, kind) {
    $('ov-title').textContent = eyebrow;
    $('ov-text').textContent = text;
    $('ov-primary').textContent = primary;
    $('ov-secondary').textContent = secondary;
    primaryFn = pf; secondaryFn = sf; panelKind = kind || '';
    /* pp-sec-dup: niente secondo pulsante uguale al primo */
    document.getElementById('ov-secondary').style.display = (!secondary || secondary === primary) ? 'none' : '';
    overlayEl.classList.remove('hidden');
    panelOpen = true;
    $('ov-primary').focus();
  }
  function hidePanel() {
    overlayEl.classList.add('hidden');
    panelOpen = false; panelKind = '';
  }
  $('ov-primary').addEventListener('click', function (e) { e.currentTarget.blur(); sClick(); if (primaryFn) primaryFn(); });
  $('ov-secondary').addEventListener('click', function (e) { e.currentTarget.blur(); sClick(); if (secondaryFn) secondaryFn(); });
  function pauseGame() {
    if (!playing || panelOpen) return;
    if (mode === 'online') {
      showPanel('Paused', 'Online games keep going — your rival can still move.', 'Resume', hidePanel, 'Leave match', openMenu, 'pause');
    } else {
      showPanel('Paused', statusText() + ' · ' + records.length + ' half-moves played.', 'Resume', hidePanel, 'Main menu', openMenu, 'pause');
    }
  }

  /* ----- controls ----- */
  $('btn-undo').addEventListener('click', function (e) { e.currentTarget.blur(); undo(); });
  function undo() {
    if (mode === 'online' || cpuThinking || over || !undoStack.length) return;
    var snap = undoStack.pop();
    if (mode === 'cpu') {
      // take back a full round: land on the last position with the human to move
      while (JSON.parse(snap).S.turn !== humanColor && undoStack.length) snap = undoStack.pop();
    }
    var data = JSON.parse(snap);
    S = data.S; records = data.records; counts = data.counts; lastMove = data.lastMove;
    selected = -1; selectedMoves = []; drawOfferBy = '';
    sClick(); render(); saveOffline(); maybeCpuFirst();
  }
  $('btn-flip').addEventListener('click', function (e) {
    e.currentTarget.blur(); sClick();
    orientation = other(orientation);
    render(); saveOffline();
  });
  $('btn-resign').addEventListener('click', function (e) {
    e.currentTarget.blur();
    if (!playing || over) return;
    var loser = mode === 'cpu' ? humanColor : mode === 'online' ? myColor : S.turn;
    showPanel('Resign?', colorName(loser) + ' resigns and ' + colorName(other(loser)) + ' wins the game.',
      'Resign', function () {
        hidePanel();
        if (mode === 'online' && room && !room.isHost) {
          sendOnline({ k: 'resign' });
          statusEl.textContent = 'Resigning…';
        } else {
          finishGame({ winner: other(loser), reason: 'resignation' });
          if (mode === 'online' && room) broadcast();
        }
      },
      'Keep playing', hidePanel, 'confirm');
  });
  $('btn-draw').addEventListener('click', function (e) {
    e.currentTarget.blur();
    if (!playing || over || cpuThinking) return;
    if (mode === 'cpu') {
      var cpuScore = (humanColor === 'w' ? -1 : 1) * evaluate(S);
      if (cpuScore <= 80) finishGame({ winner: 'draw', reason: 'agreement' });
      else showPanel('Draw offer', 'The computer declines — it likes its position. Keep playing!',
        'Keep playing', hidePanel, 'Main menu', openMenu, 'info');
    } else if (mode === 'duo') {
      var offerer = S.turn;
      showPanel('Draw offer', playerLabel(offerer) + ' (' + colorName(offerer) + ') offers a draw. ' +
        playerLabel(other(offerer)) + ', do you accept?',
        'Accept draw', function () { hidePanel(); finishGame({ winner: 'draw', reason: 'agreement' }); },
        'Keep playing', hidePanel, 'confirm');
    } else if (mode === 'online' && room) {
      drawOfferBy = myColor;
      sendOnline({ k: 'draw-offer' });
      render();
      statusEl.textContent = 'Draw offered — waiting for your rival…';
    }
  });
  function incomingDrawOffer() {
    if (over) return;
    drawOfferBy = other(myColor);
    showPanel('Draw offer', 'Your rival offers a draw. Do you accept?',
      'Accept draw', function () {
        hidePanel();
        if (room && room.isHost) {
          finishGame({ winner: 'draw', reason: 'agreement' });
          broadcast();
        } else sendOnline({ k: 'draw-accept' });
      },
      'Decline', function () {
        hidePanel();
        drawOfferBy = '';
        sendOnline({ k: 'draw-decline' });
        render();
      }, 'confirm');
  }

  /* ================= online (turn-based, host referees) ================= */
  var room = null, hostColor = 'w', lastHostColor = '';
  var stateSeq = 0, appliedSeq = 0;
  var waitingConfirm = false, waitingRival = false;
  var againMe = false, againPeer = false;
  var beatTimer = null, lastPeerSeen = 0, lastPeerBeat = 0;
  function sendOnline(msg) {
    if (!room) return;
    if (!room.sendDirect(msg, { reliable: true })) room.send(msg.k, msg);
  }
  function broadcast() {
    if (!room) return;
    room.replaceState({
      seq: ++stateSeq, hostColor: hostColor, S: S, records: records,
      counts: counts, lastMove: lastMove, over: over, drawOfferBy: drawOfferBy
    });
  }
  function applySnapshot(snap) {
    if (!snap || snap.seq <= appliedSeq) return;
    appliedSeq = snap.seq;
    if (room && room.isHost) return;               // host is authoritative
    waitingConfirm = false;
    var newGame = snap.hostColor !== lastHostColor || (over && !snap.over);
    hostColor = snap.hostColor; lastHostColor = snap.hostColor;
    myColor = other(hostColor);
    if (newGame) { orientation = myColor; hidePanel(); againMe = false; againPeer = false; }
    S = snap.S; records = snap.records || []; counts = snap.counts || {};
    lastMove = snap.lastMove || null;
    drawOfferBy = snap.drawOfferBy || '';
    selected = -1; selectedMoves = [];
    if (snap.over && !over) { render(); finishGame(snap.over); return; }
    if (!snap.over) over = null;
    render();
  }
  function hostReceive(d) {
    if (!room || !room.isHost || !d) return;
    if (pingReceive(d)) return;
    var guest = other(hostColor);
    if (d.k === 'move') {
      if (over || S.turn !== guest) return;
      var m = legalMoves(S).filter(function (x) {
        return x.from === d.from && x.to === d.to && (x.promo || '') === (d.promo || '');
      })[0];
      if (!m) { broadcast(); return; }             // resync the guest
      applyMove(m);
      broadcast();
    } else if (d.k === 'resign') {
      if (!over) { finishGame({ winner: hostColor, reason: 'resignation' }); broadcast(); }
    } else if (d.k === 'draw-offer') {
      incomingDrawOffer();
    } else if (d.k === 'draw-accept') {
      if (!over && drawOfferBy === hostColor) {
        finishGame({ winner: 'draw', reason: 'agreement' });
        broadcast();
      }
    } else if (d.k === 'draw-decline') {
      drawOfferBy = '';
      render();
      statusEl.textContent = 'Your rival declined the draw.';
    } else if (d.k === 'again') {
      againPeer = true;
      checkRematch();
    }
  }
  function guestReceive(d) {
    if (!room || room.isHost || !d) return;
    if (pingReceive(d)) return;
    if (d.k === 'draw-offer') incomingDrawOffer();
    else if (d.k === 'draw-decline') {
      drawOfferBy = '';
      render();
      statusEl.textContent = 'Your rival declined the draw.';
    } else if (d.k === 'again') { againPeer = true; }
  }
  function requestRematch() {
    againMe = true;
    sendOnline({ k: 'again' });
    showPanel('Game over', 'Waiting for your rival to accept the rematch… Colours will swap.',
      'Waiting…', function () {}, 'Leave match', openMenu, 'waiting');
    checkRematch();
  }
  function checkRematch() {
    if (!room || !room.isHost || !againMe || !againPeer) return;
    againMe = false; againPeer = false;
    hostColor = other(hostColor);
    myColor = hostColor; orientation = myColor;
    hidePanel();
    resetGame();
    render();
    broadcast();
  }
  function leftAlone(text) {
    if (!playing || mode !== 'online' || over) return;
    showPanel('Online', text, 'Main menu', openMenu, 'Main menu', openMenu, 'info');
  }
  function leaveOnline() {
    if (beatTimer) { clearInterval(beatTimer); beatTimer = null; }
    pingRtt = null; updatePing();
    waitingRival = false; waitingConfirm = false;
    if (room) { var r = room; room = null; try { r.leave(); } catch (e) {} }
  }
  function startOnline(r) {
    room = r; mode = 'online';
    hostColor = 'w'; lastHostColor = 'w';
    myColor = r.isHost ? 'w' : 'b';
    orientation = myColor;
    stateSeq = 0; appliedSeq = 0;
    againMe = false; againPeer = false;
    waitingConfirm = false; waitingRival = false;
    pingRtt = null; updatePing();
    lastPeerSeen = Date.now(); lastPeerBeat = 0;
    playing = true;
    resetGame();
    showGame();
    if (r.isHost) broadcast();
    r.on('state', function (s) { lastPeerSeen = Date.now(); if (s) applySnapshot(s); });
    r.on('event', function (e) {
      if (e.mine) return;
      lastPeerSeen = Date.now();
      if (r.isHost) hostReceive(e.d); else guestReceive(e.d);
    });
    r.on('direct-message', function (msg) {
      lastPeerSeen = Date.now();
      if (r.isHost) hostReceive(msg); else guestReceive(msg);
    });
    r.on('players-data', function (all) {
      Object.keys(all || {}).forEach(function (uid) {
        if (uid !== r.uid && all[uid] && all[uid].t && all[uid].t !== lastPeerBeat) {
          lastPeerBeat = all[uid].t; lastPeerSeen = Date.now();
        }
      });
    });
    r.on('player-left', function () { leftAlone('Your rival left the match.'); });
    r.on('closed', function (ev) { if (ev && ev.reason !== 'left') leftAlone('The match was closed.'); });
    pingProbe();
    beatTimer = setInterval(function () {
      if (!room) return;
      pingProbe();
      try { room.setMine({ t: Date.now() }); } catch (e) {}
      var waiting = playing && mode === 'online' && !over && Date.now() - lastPeerSeen > 12000;
      if (waiting !== waitingRival) { waitingRival = waiting; render(); }
    }, 2000);
    render();
  }

  /* ----- screens ----- */
  function showGame() {
    startEl.classList.add('hidden');
    gameEl.classList.remove('hidden');
    hudModeEl.classList.remove('hidden');
    scoreEl.classList.remove('hidden');
    $('btn-pause').classList.remove('hidden');
    hidePanel();
    render();
  }
  function startLocal(m) {
    leaveOnline();
    mode = m;
    humanColor = sidePref;
    orientation = m === 'cpu' ? humanColor : 'w';
    playing = true;
    store('save', null);
    resetGame();
    showGame();
    saveOffline();
    maybeCpuFirst();
  }
  function continueSaved() {
    var raw = store('save');
    if (!raw) return;
    try {
      var data = JSON.parse(raw);
      leaveOnline();
      mode = data.mode === 'duo' ? 'duo' : 'cpu';
      level = data.level != null ? data.level : level;
      humanColor = data.humanColor || 'w';
      orientation = data.orientation || 'w';
      S = data.S; records = data.records || []; counts = data.counts || {};
      undoStack = data.undoStack || []; lastMove = data.lastMove || null;
      over = null; selected = -1; selectedMoves = []; drawOfferBy = '';
      playing = true;
      syncSegs();
      showGame();
      maybeCpuFirst();
    } catch (e) { store('save', null); updateMenu(); }
  }
  function openMenu() {
    leaveOnline();
    playing = false; cpuThinking = false;
    hidePanel();
    promoEl.classList.add('hidden'); pendingPromo = null;
    gameEl.classList.add('hidden');
    hudModeEl.classList.add('hidden');
    scoreEl.classList.add('hidden');
    startEl.classList.remove('hidden');
    $('btn-pause').classList.add('hidden');
    updatePing();
    updateMenu();
  }
  function updateMenu() {
    var w = parseInt(store('wins') || '0', 10) || 0;
    var l = parseInt(store('losses') || '0', 10) || 0;
    var d = parseInt(store('draws') || '0', 10) || 0;
    $('record').textContent = (w + l + d)
      ? 'Against the computer: ' + w + ' win' + (w === 1 ? '' : 's') + ' · ' +
        d + ' draw' + (d === 1 ? '' : 's') + ' · ' + l + ' loss' + (l === 1 ? '' : 'es')
      : '';
    $('btn-continue').classList.toggle('hidden', !store('save'));
  }

  /* ----- start screen controls ----- */
  function syncSegs() {
    document.querySelectorAll('[data-level]').forEach(function (b) {
      var on = +b.dataset.level === level;
      b.classList.toggle('on', on); b.setAttribute('aria-pressed', String(on));
    });
    document.querySelectorAll('[data-side]').forEach(function (b) {
      var on = b.dataset.side === sidePref;
      b.classList.toggle('on', on); b.setAttribute('aria-pressed', String(on));
    });
  }
  document.querySelectorAll('[data-level]').forEach(function (b) {
    b.addEventListener('click', function () {
      level = +b.dataset.level; store('level', String(level)); sClick(); syncSegs(); b.blur();
    });
  });
  document.querySelectorAll('[data-side]').forEach(function (b) {
    b.addEventListener('click', function () {
      sidePref = b.dataset.side; store('side', sidePref); sClick(); syncSegs(); b.blur();
    });
  });
  $('btn-cpu').addEventListener('click', function (e) { e.currentTarget.blur(); sClick(); startLocal('cpu'); });
  $('btn-duo').addEventListener('click', function (e) { e.currentTarget.blur(); sClick(); startLocal('duo'); });
  $('btn-continue').addEventListener('click', function (e) { e.currentTarget.blur(); sClick(); continueSaved(); });
  $('btn-online').addEventListener('click', function (e) {
    e.currentTarget.blur(); sClick();
    if (!window.PewPlayLobby) return;
    window.PewPlayLobby.open({
      game: GAME_ID, max: 2, title: 'Play online', gameTitle: 'Chess AI',
      onReady: startOnline, onCancel: openMenu
    });
  });
  $('btn-pause').addEventListener('click', function (e) { e.currentTarget.blur(); pauseGame(); });
  // fullscreen: red button inside the game, menu included.
  // iPhone Safari has no element fullscreen: the button stays hidden.
  // If the request is refused (iframe without allowfullscreen) it hides.
  function fsElement() { return document.fullscreenElement || document.webkitFullscreenElement || null; }
  function fsSupported() {
    var el = document.documentElement;
    return !!((document.fullscreenEnabled || document.webkitFullscreenEnabled) &&
              (el.requestFullscreen || el.webkitRequestFullscreen));
  }
  function syncFs() { btnFs.setAttribute('aria-label', fsElement() ? 'Exit fullscreen' : 'Enter fullscreen'); }
  if (!fsSupported()) btnFs.classList.add('hidden');
  document.addEventListener('fullscreenchange', syncFs);
  document.addEventListener('webkitfullscreenchange', syncFs);
  btnFs.addEventListener('click', function (e) {
    e.currentTarget.blur(); sClick();
    try {
      var pr;
      if (fsElement()) pr = document.exitFullscreen ? document.exitFullscreen() : document.webkitExitFullscreen();
      else {
        var el = document.documentElement;
        pr = el.requestFullscreen ? el.requestFullscreen() : el.webkitRequestFullscreen();
      }
      if (pr && pr.catch) pr.catch(function () { btnFs.classList.add('hidden'); });
    } catch (err) { btnFs.classList.add('hidden'); }
  });
  var soundBtn = $('btn-sound');
  function syncSound() {
    soundBtn.setAttribute('aria-pressed', String(!muted));
    soundBtn.setAttribute('aria-label', muted ? 'Sound off' : 'Sound on');
  }
  soundBtn.addEventListener('click', function (e) {
    e.currentTarget.blur();
    muted = !muted; store('muted', muted ? '1' : '0'); syncSound();
    if (!muted) sClick();
  });

  document.addEventListener('keydown', function (e) {
    var tag = e.target && e.target.tagName;
    if (tag === 'INPUT' || tag === 'TEXTAREA') return;
    if (e.key === 'Escape' || e.key === 'p' || e.key === 'P') {
      if (e.key === 'Escape' && fsElement()) return; // Esc leaves fullscreen, no pause
      if (!promoEl.classList.contains('hidden')) {
        pendingPromo = null; promoEl.classList.add('hidden'); render();
      } else if (panelOpen && panelKind === 'pause') hidePanel();
      else if (playing && !panelOpen) pauseGame();
      if (playing) e.preventDefault();
      return;
    }
    if (!playing || panelOpen) return;
    if (e.key === 'u' || e.key === 'U') undo();
    else if (e.key === 'f' || e.key === 'F') { orientation = other(orientation); render(); saveOffline(); }
  });
  document.addEventListener('visibilitychange', function () {
    if (document.hidden && playing && mode !== 'online' && !panelOpen && !over) pauseGame();
  });
  window.addEventListener('pagehide', leaveOnline);

  /* Small public API: handy for screenshots/tests and curious players. */
  window.ChessAI = {
    fen: function () { return toFen(S); },
    legal: function () {
      return legalMoves(S).map(function (m) { return sqName(m.from) + sqName(m.to) + (m.promo || ''); });
    },
    move: function (uci) {
      var m = legalMoves(S).filter(function (x) {
        return sqName(x.from) + sqName(x.to) + (x.promo || '') === uci;
      })[0];
      if (!m || over) return false;
      commitMove(m);
      return true;
    },
    select: function (name) { select(parseSq(name)); },
    loadFen: function (fen) {
      leaveOnline();
      mode = 'duo'; orientation = 'w'; playing = true;
      resetGame();
      S = parseFen(fen);
      counts = {}; counts[posKey(S)] = 1;
      showGame();
      var res = gameResult(S, counts);
      if (res) finishGame(res);
      return toFen(S);
    },
    perft: function (fen, depth) { return perft(parseFen(fen), depth); },
    result: function () { return over; },
    status: function () { return statusText(); }
  };

  syncSegs();
  syncSound();
  updateMenu();
  render();
})();
