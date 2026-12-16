// Automated multiplayer test (two simulated remote users, relay path).
// Run: node tests/multiplayer.test.cjs [--delay ms] [--jitter ms] [--duplicate 0..1] [--seed n]
// See tests/README.md.
// chess-ai online relay, finto Firebase semantica RTDB vera, diretto off.
// Partita completa (matto del barbiere scriptato) + rivincita doppio consenso
// (ospite accetta per primo, colori scambiati, ospite Bianco primo) giocata fino in fondo.
const { chromium } = require('playwright');
const fs = require('fs'), path = require('path'), http = require('http');
const root = path.join(__dirname, '..');
const types = { '.html': 'text/html', '.js': 'text/javascript', '.css': 'text/css', '.png': 'image/png', '.json': 'application/json' };
const server = http.createServer((req, res) => {
  let p = decodeURIComponent(req.url.split('?')[0]); if (p === '/') p = '/index.html';
  fs.readFile(path.join(root, p), (e, d) => { if (e) { res.writeHead(404); res.end(); } else { res.writeHead(200, { 'Content-Type': types[path.extname(p)] || 'text/plain' }); res.end(d); } });
});
const sleep = ms => new Promise(r => setTimeout(r, ms));
const logs = [];
let errCount = 0;
function logErr(s) { errCount++; if (logs.length < 25) logs.push(s); }

(async () => {
  await new Promise(r => server.listen(0, r));
  const url = 'http://127.0.0.1:' + server.address().port + '/index.html';
  const browser = await chromium.launch();
  const ctx = await browser.newContext({ viewport: { width: 1000, height: 820 }, reducedMotion: 'reduce' });
  const fake = fs.readFileSync(path.join(__dirname, 'fake-firebase.js'), 'utf8');
  await ctx.addInitScript(() => {
    delete window.RTCPeerConnection;
    try { localStorage.setItem('chess-ai:muted', '1'); } catch (e) {}
  });
  const __arg=(n,d)=>{const i=process.argv.indexOf('--'+n);return i>=0?+process.argv[i+1]:d;};
  await ctx.addInitScript(o=>{window.__FAKE_FB__=o;},{delay:__arg('delay',0),jitter:__arg('jitter',0),duplicate:__arg('duplicate',0),seed:__arg('seed',12345)});
  await ctx.route('https://www.gstatic.com/firebasejs/**', r => r.fulfill({ status: 200, contentType: 'text/javascript', headers: { 'Access-Control-Allow-Origin': '*' }, body: fake }));
  async function mkPage(name) {
    const p = await ctx.newPage();
    p.on('console', m => { if ((m.type() === 'error' || m.type() === 'warning') && !/AudioContext/.test(m.text())) logErr(name + ' console.' + m.type() + ': ' + m.text()); });
    p.on('pageerror', e => logErr(name + ' PAGEERROR: ' + e.message + (e.stack ? ' | ' + e.stack.split('\n').slice(0, 3).join(' ') : '')));
    await p.goto(url);
    return p;
  }
  const host = await mkPage('HOST'), guest = await mkPage('GUEST');
  await sleep(500);
  await host.click('#btn-online');
  await host.waitForSelector('.ppl-btn.primary', { timeout: 20000 });
  await host.click('.ppl-btn.primary');
  await host.waitForSelector('.ppl-code', { timeout: 30000 });
  const code = (await host.$eval('.ppl-code', e => e.textContent)).trim();
  console.log('CODE', code);
  await guest.click('#btn-online');
  await guest.waitForSelector('.ppl-box .ppl-btn', { timeout: 20000 });
  const btns = await guest.$$('.ppl-box .ppl-btn');
  await btns[1].click();
  await guest.fill('.ppl-input', code);
  await guest.keyboard.press('Enter');
  await sleep(2500);

  const dom = p => p.evaluate(() => {
    const squares = [...document.querySelectorAll('#board .sq')];
    const map = {};
    squares.forEach(c => { const lab = c.getAttribute('aria-label') || ''; map[lab.slice(0, 2)] = lab; });
    return {
      status: document.getElementById('hud-status').textContent,
      mode: document.getElementById('hud-mode').textContent,
      moves: document.getElementById('moves').textContent.replace(/\s+/g, ' ').trim(),
      panel: !document.getElementById('overlay').classList.contains('hidden'),
      panelTitle: document.getElementById('ov-title').textContent,
      panelText: document.getElementById('ov-text').textContent,
      primary: document.getElementById('ov-primary').textContent,
      nameTop: document.getElementById('name-top').textContent,
      nameBottom: document.getElementById('name-bottom').textContent,
      board: Object.keys(map).sort().map(k => map[k]).join('|'),
      checkSq: squares.filter(c => c.classList.contains('check')).map(c => c.dataset.sq),
    };
  });
  const slim = d => JSON.stringify({ status: d.status, mode: d.mode, moves: d.moves, panel: d.panel, primary: d.primary, top: d.nameTop, bottom: d.nameBottom });
  console.log('join HOST', slim(await dom(host)));
  console.log('join GUEST', slim(await dom(guest)));
  console.log('errors at join', errCount); logs.slice(0, 5).forEach(l => console.log(l));

  // square index: 0=a8 ... 63=h1. Fool's mate: f3 e5 g4 Qh4#
  const SQ = { f2: 53, f3: 45, e7: 12, e5: 28, g2: 54, g4: 38, d8: 3, h4: 39 };
  async function move(page, from, to, label) {
    await page.click('#board .sq[data-sq="' + SQ[from] + '"]');
    await sleep(250);
    await page.click('#board .sq[data-sq="' + SQ[to] + '"]');
    await sleep(900);
    console.log(label, from + '-' + to, 'HOST', slim(await dom(host)), 'GUEST', slim(await dom(guest)), 'errors', errCount);
  }
  async function waitPanel(label) {
    for (let i = 0; i < 40; i++) {
      const h = await dom(host), g = await dom(guest);
      if (h.panel && g.panel) { console.log(label, 'panels HOST', h.panelTitle, '|', h.panelText, '|', h.primary, ' GUEST', g.panelTitle, '|', g.panelText, '|', g.primary); return { h, g }; }
      await sleep(300);
    }
    console.log(label, 'PANEL TIMEOUT', slim(await dom(host)), slim(await dom(guest)));
    return null;
  }

  // partita 1: host Bianco
  await move(host, 'f2', 'f3', 'g1');
  await move(guest, 'e7', 'e5', 'g1');
  await move(host, 'g2', 'g4', 'g1');
  await move(guest, 'd8', 'h4', 'g1');
  const end1 = await waitPanel('end1');

  // rivincita: ospite accetta per primo, poi host; colori scambiati, ospite Bianco primo
  let rematchStarted = false, end2 = null;
  if (end1) {
    await guest.click('#ov-primary');
    await sleep(800);
    const gWait = await dom(guest);
    console.log('rematch guest waiting panel:', gWait.panel, '|', gWait.panelText, '| primary', gWait.primary);
    await host.click('#ov-primary');
    for (let i = 0; i < 60 && !rematchStarted; i++) {
      const h = await dom(host), g = await dom(guest);
      rematchStarted = !h.panel && !g.panel
        && /you are White/.test(g.mode) && /you are Black/.test(h.mode)
        && /^Your move \(White\)/.test(g.status) && /^Rival to move \(White\)/.test(h.status)
        && /No moves yet/.test(g.moves) && /No moves yet/.test(h.moves)
        && h.board === g.board;
      if (!rematchStarted) await sleep(300);
    }
    console.log('rematch started (guest White first):', rematchStarted, slim(await dom(host)), slim(await dom(guest)), 'errors', errCount);
    if (rematchStarted) {
      // partita 2 giocata fino in fondo: ospite Bianco, host Nero dà matto
      await move(guest, 'f2', 'f3', 'g2');
      await move(host, 'e7', 'e5', 'g2');
      await move(guest, 'g2', 'g4', 'g2');
      await move(host, 'd8', 'h4', 'g2');
      end2 = await waitPanel('end2');
    }
  }

  const ok = !!(end1 && end2 && rematchStarted
    && /Black wins/.test(end1.h.status) && /Black wins/.test(end1.g.status)
    && /Qh4#/.test(end1.h.moves) && end1.h.moves === end1.g.moves && end1.h.board === end1.g.board
    && /Black wins/.test(end2.h.status) && /Black wins/.test(end2.g.status)
    && /Qh4#/.test(end2.h.moves) && end2.h.moves === end2.g.moves && end2.h.board === end2.g.board
    && end1.h.checkSq.join() === '60' && end2.g.checkSq.join() === '60');
  console.log('complete:', ok, 'end1 moves', end1 && end1.h.moves, 'end2 moves', end2 && end2.h.moves);
  console.log('ERRORS', errCount);
  logs.slice(0, 20).forEach(l => console.log(l));
  await browser.close();
  server.close();
  process.exit(ok && errCount === 0 ? 0 : 1);
})().catch(e => { console.error('FATAL', e); logs.slice(0, 20).forEach(l => console.log(l)); process.exit(2); });
