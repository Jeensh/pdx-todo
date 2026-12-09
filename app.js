'use strict';

/* ===================== 헬퍼 ===================== */

const $ = id => document.getElementById(id);
const pad = n => String(n).padStart(2, '0');
const keyOf = d => `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}`;
const todayKey = () => keyOf(new Date());
const uid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
const DOW = ['일', '월', '화', '수', '목', '금', '토'];

function fmtDateShort(k) {
  const [y, m, d] = k.split('-').map(Number);
  const dt = new Date(y, m - 1, d);
  const thisYear = new Date().getFullYear() === y;
  return `${thisYear ? '' : y + '. '}${m}/${d} (${DOW[dt.getDay()]})`;
}

function validDateKey(k) {
  if (typeof k !== 'string' || !/^\d{4}-\d{2}-\d{2}$/.test(k)) return false;
  const [y, m, d] = k.split('-').map(Number);
  return m >= 1 && m <= 12 && d >= 1 && d <= new Date(y, m, 0).getDate();
}

function debounce(fn, ms) {
  let t = null;
  const wrapped = (...args) => {
    clearTimeout(t);
    t = setTimeout(() => { t = null; fn(...args); }, ms);
  };
  wrapped.flush = (...args) => { if (t) { clearTimeout(t); t = null; fn(...args); } };
  return wrapped;
}

const GROUP_COLORS = ['#3560e0', '#2e8b57', '#c98a04', '#8b5cf6', '#d6558e', '#0e9394'];
// 항목 종류: 할일(kind 없음) / 자료(note) / 회의(meeting, 일시+메모) / 휴가(vacation, 하루표시)
const isNote = t => !!t && t.kind === 'note';
const isMeeting = t => !!t && t.kind === 'meeting';
const isVacation = t => !!t && t.kind === 'vacation';
const isTodo = t => !!t && !t.kind;            // 순수 할일만
const byTime = (a, b) => (a.time || '').localeCompare(b.time || '') || a.created.localeCompare(b.created);
const byNewest = (a, b) => (b.created || '').localeCompare(a.created || '');   // 최신 생성 먼저
const byUpdated = (a, b) => (b.updated || '').localeCompare(a.updated || '');  // 최근 수정 먼저
const byMeetDesc = (a, b) => (b.date || '').localeCompare(a.date || '') || (b.time || '').localeCompare(a.time || '');

const GROUP_PAGE = 10;                          // 그룹 뷰 섹션당 한 번에 표시 개수

// 날짜 이동 헬퍼 (앞뒤 이동용)
function shiftDate(key, days) {
  const [y, m, d] = key.split('-').map(Number);
  return keyOf(new Date(y, m - 1, d + days));
}
function shiftMonth(key, months) {           // 항상 그 달 1일로 정규화
  const [y, m] = key.split('-').map(Number);
  return keyOf(new Date(y, m - 1 + months, 1));
}
function mondayKeyOf(key) {                   // 그 날짜가 속한 주의 월요일
  const [y, m, d] = key.split('-').map(Number);
  const dt = new Date(y, m - 1, d);
  return keyOf(new Date(y, m - 1, d - ((dt.getDay() + 6) % 7)));
}
function monthKeyOf(key) { const [y, m] = key.split('-').map(Number); return `${y}-${pad(m)}`; }

/* ===================== 상태 ===================== */

let data = null;        // { groups:[], todos:[], meta:{savedAt} }
let view = { type: 'today', groupId: null };
let selectedId = null;
let doneOpen = false;
let overdueHiddenOpen = false;                     // 숨긴 밀린 할 일 섹션 접힘(기본 닫힘)
let groupPage = { todo: 1, note: 1, meeting: 1 }; // 그룹 뷰 섹션별 페이지
let groupMeetOpen = false;                        // 그룹 회의 섹션 접힘(기본 닫힘)
let imgTargetId = null; // 비동기 이미지 삽입이 겨냥한 메모 id
let bc = null;          // 탭 간 동기화 채널
let curDayKey = todayKey();
let calY = new Date().getFullYear();
let calM = new Date().getMonth();
let dirty = false;      // 저장 대기 중인 편집이 있는가 (창 닫기 경고용)
let lastEditorNoteId = null;
let composing = false;  // IME(한글 등) 조합 중 여부 — 조합 중엔 저장/DOM 정리를 미룸

// 메모 간 이동 히스토리 (뒤로/앞으로, 세션 단위)
let navHist = [];       // 방문한 메모 id들 (브라우저 히스토리처럼)
let navPos = -1;        // navHist에서 현재 위치

// 검색 상태
let search = {
  q: '',
  scope: 'all',            // all | title | body
  group: '',               // '' = 전체 그룹
  includeDone: true,
  page: 1,
  results: [],             // 정렬된 결과 [{t, titleHit, bodyHit}]
  hlTerms: [],             // 열린 메모에서 강조할 검색어
};
let prevView = null;       // 검색 종료 시 복귀할 뷰
const SEARCH_PAGE = 10;  // 검색 결과 한 번에 표시 개수 (나머지는 '더보기')
// 본문 텍스트 캐시: id -> { updated, title, titleLc, body, bodyLc }
const searchCache = new Map();

/* ===================== HTML 정화 (메모 본문) =====================
   저장/붙여넣기되는 HTML에서 스크립트·이벤트 속성 등을 제거한다. */

const ALLOWED_TAGS = new Set([
  'P', 'BR', 'DIV', 'SPAN', 'B', 'STRONG', 'I', 'EM', 'U', 'S', 'STRIKE', 'DEL',
  'H1', 'H2', 'H3', 'H4', 'UL', 'OL', 'LI', 'HR', 'A', 'IMG',
  'TABLE', 'THEAD', 'TBODY', 'TR', 'TD', 'TH', 'BLOCKQUOTE', 'PRE', 'CODE', 'FONT',
]);
const ALLOWED_ATTRS = { A: ['href', 'data-todo'], IMG: ['src', 'alt', 'data-ref'], TD: ['colspan', 'rowspan', 'class'], TH: ['colspan', 'rowspan', 'class'], FONT: ['color', 'size'] };

// 속성값 안전 이스케이프 (링크 URL 등)
function escapeAttr(s) {
  return String(s).replace(/&/g, '&amp;').replace(/"/g, '&quot;')
    .replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

const DROP_TAGS = new Set(['SCRIPT', 'STYLE', 'IFRAME', 'OBJECT', 'EMBED', 'LINK', 'META', 'FORM']);

function sanitizeHTML(html) {
  const doc = new DOMParser().parseFromString(`<div>${html}</div>`, 'text/html');
  const root = doc.body.firstChild;
  const walk = node => {
    for (const child of Array.from(node.childNodes)) {
      if (child.nodeType === Node.ELEMENT_NODE) {
        if (DROP_TAGS.has(child.tagName)) { // 위험 태그는 내용까지 제거
          node.removeChild(child);
          continue;
        }
        // 먼저 자식을 재귀 정화 — 허용 안 된 태그를 벗겨도 내부가 안전해야 함
        walk(child);
        if (!ALLOWED_TAGS.has(child.tagName)) {
          // 태그는 벗기고 (이미 정화된) 내용은 살림
          while (child.firstChild) node.insertBefore(child.firstChild, child);
          node.removeChild(child);
          continue;
        }
        const keep = ALLOWED_ATTRS[child.tagName] || [];
        for (const attr of Array.from(child.attributes)) {
          if (!keep.includes(attr.name.toLowerCase())) child.removeAttribute(attr.name);
        }
        // 셀 배경색 class만 허용 (그 외 클래스·임시 선택 클래스는 제거)
        if ((child.tagName === 'TD' || child.tagName === 'TH') && child.hasAttribute('class')) {
          const hl = child.getAttribute('class').split(/\s+/).find(c => /^hl-(yellow|green|blue|pink|gray)$/.test(c));
          if (hl) child.setAttribute('class', hl); else child.removeAttribute('class');
        }
        if (child.tagName === 'FONT') { // 글자색(색상값)·크기(1~7)만 허용 — 값 검증
          const color = child.getAttribute('color') || '';
          if (color && !/^#[0-9a-fA-F]{3,8}$|^rgba?\(|^[a-zA-Z]{3,20}$/.test(color)) child.removeAttribute('color');
          const size = child.getAttribute('size') || '';
          if (size && !/^[1-7]$/.test(size)) child.removeAttribute('size');
        }
        if (child.tagName === 'A') {
          // 제어문자/공백을 제거한 뒤 위험 스킴 차단 (jav\tascript: 등 우회 방지)
          const href = (child.getAttribute('href') || '').replace(/[\u0000-\u0020\u007F]/g, '').toLowerCase();
          if (/^(javascript|data|vbscript):/.test(href)) child.removeAttribute('href');
        }
        if (child.tagName === 'IMG') {
          const src = child.getAttribute('src') || '';
          // 표시용 data:/blob: 과 저장용 images/ 상대참조만 허용
          if (!/^data:image\//i.test(src) && !src.startsWith('blob:') && !IMG_REF_RE.test(src)) {
            child.remove(); continue;
          }
        }
      } else if (child.nodeType !== Node.TEXT_NODE) {
        node.removeChild(child); // 주석 등 제거
      }
    }
  };
  walk(root);
  return root.innerHTML;
}

/* ===================== IndexedDB ===================== */

function idbOpen() {
  return new Promise((res, rej) => {
    const rq = indexedDB.open('todomemo', 1);
    rq.onupgradeneeded = () => rq.result.createObjectStore('kv');
    rq.onsuccess = () => res(rq.result);
    rq.onerror = () => rej(rq.error);
  });
}
async function idbSet(key, val) {
  const db = await idbOpen();
  return new Promise((res, rej) => {
    const tx = db.transaction('kv', 'readwrite');
    tx.objectStore('kv').put(val, key);
    tx.oncomplete = res;
    tx.onerror = () => rej(tx.error);
  });
}
async function idbGet(key) {
  const db = await idbOpen();
  return new Promise((res, rej) => {
    const rq = db.transaction('kv').objectStore('kv').get(key);
    rq.onsuccess = () => res(rq.result);
    rq.onerror = () => rej(rq.error);
  });
}
async function idbDel(key) {
  const db = await idbOpen();
  return new Promise((res, rej) => {
    const tx = db.transaction('kv', 'readwrite');
    tx.objectStore('kv').delete(key);
    tx.oncomplete = res;
    tx.onerror = () => rej(tx.error);
  });
}

/* ===================== 데이터 정규화 ===================== */

function normalize(raw) {
  const d = (raw && typeof raw === 'object') ? raw : {};
  const groups = [];
  if (Array.isArray(d.groups)) {
    for (const g of d.groups) {
      if (!g || typeof g !== 'object' || typeof g.name !== 'string') continue;
      groups.push({
        id: typeof g.id === 'string' ? g.id : uid(),
        name: g.name.slice(0, 40),
        color: /^#[0-9a-fA-F]{6}$/.test(g.color) ? g.color : GROUP_COLORS[groups.length % GROUP_COLORS.length],
        start: validDateKey(g.start) ? g.start : undefined,   // 그룹 기간(직접 지정, 없으면 자동)
        end: validDateKey(g.end) ? g.end : undefined,
      });
    }
  }
  if (groups.length === 0) groups.push({ id: uid(), name: '일반', color: GROUP_COLORS[0] });
  const gids = new Set(groups.map(g => g.id));

  const todos = [];
  if (Array.isArray(d.todos)) {
    for (const t of d.todos) {
      if (!t || typeof t !== 'object' || typeof t.title !== 'string') continue;
      todos.push({
        id: typeof t.id === 'string' ? t.id : uid(),
        title: t.title.slice(0, 300),
        done: !!t.done,
        groupId: gids.has(t.groupId) ? t.groupId : null,
        date: validDateKey(t.date) ? t.date : null,
        note: typeof t.note === 'string' ? t.note : '',
        created: typeof t.created === 'string' ? t.created : new Date().toISOString(),
        updated: typeof t.updated === 'string' ? t.updated : new Date().toISOString(),
      });
    }
  }
  return {
    groups,
    todos,
    meta: { savedAt: (d.meta && typeof d.meta.savedAt === 'string') ? d.meta.savedAt : '' },
  };
}

/* ===================== 저장소: 폴더 분할 저장 =====================
   폴더 하나에  index.json(메타) + notes/<id>.html + images/<해시>.<확장>.
   - 편집한 노트 1개 파일만 쓰기 → 전체 재작성 없음
   - 본문·이미지는 지연 로딩, index.json은 시작 시 한 번만 읽음
   - 폴더가 유일한 저장소(필수). 파일 핸들만 IndexedDB에 보관해 재연결.
   실제 FSA는 rootHandle(FileSystemDirectoryHandle)에 대해 동작하고,
   테스트는 rootHandle에 목 핸들을 주입해 동일 로직을 검증한다. */

const FS_API = typeof window.showDirectoryPicker === 'function';
let rootHandle = null;
let connected = false;
const IMG_REF_RE = /^images\/[A-Za-z0-9._-]+$/;  // 저장된 이미지 상대참조
const imgUrlCache = new Map();   // ref('images/xx') -> objectURL/데이터URL (표시용)
const dataUrlRef = new Map();    // data:URL -> ref (재해시 방지)

function setSaveState(text, ok, err) {
  const el = $('saveState');
  el.textContent = text;
  el.classList.toggle('saved', !!ok);
  el.classList.toggle('err', !!err);
}

/* ---- 파일시스템 헬퍼 (rootHandle 기준) ---- */
async function fsDir(parts, create) {
  let dir = rootHandle;
  for (const p of parts) dir = await dir.getDirectoryHandle(p, { create });
  return dir;
}
async function fsHandle(path, create) {
  const parts = path.split('/');
  const name = parts.pop();
  const dir = parts.length ? await fsDir(parts, create) : rootHandle;
  return dir.getFileHandle(name, { create });
}
async function fsReadText(path) { return (await (await fsHandle(path, false)).getFile()).text(); }
async function fsReadBytes(path) { return new Uint8Array(await (await (await fsHandle(path, false)).getFile()).arrayBuffer()); }
async function fsWrite(path, content) {
  const w = await (await fsHandle(path, true)).createWritable();
  await w.write(content);
  await w.close();
}
async function fsRemove(path) {
  const parts = path.split('/');
  const name = parts.pop();
  const dir = parts.length ? await fsDir(parts, false) : rootHandle;
  await dir.removeEntry(name).catch(() => {});
}

/* ---- index.json (메타데이터) ---- */
function buildIndex() {
  return {
    version: 1,
    savedAt: new Date().toISOString(),
    name: data.name || '',
    groups: data.groups,
    todos: data.todos.map(t => ({
      id: t.id, title: t.title, groupId: t.groupId, date: t.date,
      done: t.done, completedAt: t.completedAt || undefined, created: t.created, updated: t.updated, hasNote: !!t.hasNote,
      kind: ['note', 'meeting', 'vacation'].includes(t.kind) ? t.kind : undefined,
      time: (t.kind === 'meeting' && t.time) ? t.time : undefined,  // 회의 시간 HH:MM
      pins: (t.pins && t.pins.length) ? t.pins : undefined,   // 상단 고정 범위들
      hidden: t.hidden ? true : undefined,                    // 밀린 할 일 숨김
    })),
  };
}

function indexToData(idx) {
  const raw = { groups: idx && idx.groups, todos: [] };
  const norm = normalize(raw); // 그룹 검증·기본 그룹 보장
  const gids = new Set(norm.groups.map(g => g.id));
  const todos = [];
  if (idx && Array.isArray(idx.todos)) {
    for (const t of idx.todos) {
      if (!t || typeof t.id !== 'string' || typeof t.title !== 'string') continue;
      todos.push({
        id: t.id, title: t.title.slice(0, 300), done: !!t.done,
        completedAt: validDateKey(t.completedAt) ? t.completedAt : undefined,
        groupId: gids.has(t.groupId) ? t.groupId : null,
        date: validDateKey(t.date) ? t.date : null,
        created: typeof t.created === 'string' ? t.created : new Date().toISOString(),
        updated: typeof t.updated === 'string' ? t.updated : new Date().toISOString(),
        hasNote: !!t.hasNote,
        kind: ['note', 'meeting', 'vacation'].includes(t.kind) ? t.kind : undefined,
        time: (t.kind === 'meeting' && typeof t.time === 'string') ? t.time : undefined,
        pins: Array.isArray(t.pins) ? t.pins.filter(x => typeof x === 'string') : [],
        hidden: !!t.hidden,
        note: undefined, noteLoaded: false,
      });
    }
  }
  const name = (idx && typeof idx.name === 'string') ? idx.name.slice(0, 30) : '';
  return { groups: norm.groups, todos, name };
}

// index.json 쓰기는 단일 큐로 직렬화 (노트저장·메타저장이 동시에 같은 파일을 쓰지 않게)
let indexQueue = Promise.resolve();
function writeIndexNow() {
  indexQueue = indexQueue.then(() => fsWrite('index.json', JSON.stringify(buildIndex(), null, 2)));
  return indexQueue;
}
const hhmm = () => new Date().toTimeString().slice(0, 5);
function saveOk() { setSaveState(`저장됨 ${hhmm()}`, true); dirty = false; backupDirty = true; if (bc) bc.postMessage('saved'); }
function saveFail(msg) { setSaveState('저장 실패', false, true); if (msg) toast(msg, true); }

// index.json 쓰기 — 메타 변경(제목/그룹/날짜/완료/추가/삭제/순서) 시 호출 (디바운스)
const saveIndexQueued = debounce(() => {
  if (!connected) return;
  setSaveState('저장 중…', false);
  writeIndexNow().then(saveOk).catch(() => saveFail('저장 실패 — 폴더 연결을 확인하세요'));
}, 250);

// 메타데이터 저장 진입점 (기존 persist 대체)
function persist() { saveIndexQueued(); }

// 명시적 즉시 저장 — 대기 중인 편집을 모두 반영하고 index.json을 바로 쓴다
async function saveNow() {
  if (!connected) { toast('폴더가 연결되지 않았습니다', true); return; }
  flushPendingEdits();      // 디바운스 대기분(제목·메모) 즉시 실행
  setSaveState('저장 중…', false);
  try {
    await writeIndexNow();  // 큐에 쌓인 노트 저장까지 끝난 뒤 index 확정
    saveOk();
    toast('저장되었습니다');
  } catch (e) { saveFail('저장 실패 — 폴더 연결을 확인하세요'); }
}

/* ---- 이미지: 내용 해시로 파일명, 중복 제거 ---- */
async function sha256Hex(bytes) {
  const buf = await crypto.subtle.digest('SHA-256', bytes);
  return Array.from(new Uint8Array(buf)).map(b => b.toString(16).padStart(2, '0')).join('');
}
function dataUrlToBytes(dataUrl) {
  const m = /^data:([^;,]+)?(;base64)?,(.*)$/s.exec(dataUrl);
  if (!m) return null;
  const mime = m[1] || 'image/png';
  const bytes = m[2] ? Uint8Array.from(atob(m[3]), c => c.charCodeAt(0))
    : new TextEncoder().encode(decodeURIComponent(m[3]));
  return { mime, bytes };
}
const EXT_OF = { 'image/png': 'png', 'image/jpeg': 'jpg', 'image/gif': 'gif', 'image/webp': 'webp', 'image/svg+xml': 'svg' };

async function storeImageBytes(bytes, mime) {
  const hash = await sha256Hex(bytes);
  const ref = `images/${hash}.${EXT_OF[mime] || 'png'}`;
  try { await fsHandle(ref, false); } catch (e) { await fsWrite(ref, new Blob([bytes], { type: mime })); }
  return ref;
}

// 저장용: 에디터 HTML의 <img>를 파일 참조로 바꾼 HTML 반환.
// 로드된 이미지는 data-ref 속성에 원래 참조를 지녀(URL 캐시에 의존 안 함), 새 이미지는 해시 저장.
async function externalizeImages(html) {
  const doc = new DOMParser().parseFromString(`<div>${html}</div>`, 'text/html');
  const root = doc.body.firstChild;
  for (const img of Array.from(root.querySelectorAll('img'))) {
    const dref = img.getAttribute('data-ref') || '';
    if (IMG_REF_RE.test(dref)) { img.setAttribute('src', dref); img.removeAttribute('data-ref'); continue; }
    const src = img.getAttribute('src') || '';
    if (IMG_REF_RE.test(src)) { img.removeAttribute('data-ref'); continue; } // 이미 참조
    if (src.startsWith('data:')) {
      let ref = dataUrlRef.get(src);
      if (!ref) {
        const parsed = dataUrlToBytes(src);
        if (!parsed) { img.remove(); continue; }
        ref = await storeImageBytes(parsed.bytes, parsed.mime);
        dataUrlRef.set(src, ref);
      }
      img.setAttribute('src', ref); img.removeAttribute('data-ref');
    } else if (src.startsWith('blob:')) {
      // data-ref 없는 blob(예외적) → URL 캐시 역매핑 폴백
      let found = '';
      for (const [ref, url] of imgUrlCache) if (url === src) { found = ref; break; }
      if (found) { img.setAttribute('src', found); img.removeAttribute('data-ref'); }
      else img.remove();
    } else {
      img.remove(); // 알 수 없는 src
    }
  }
  // 임시 UI 클래스 제거 (셀 선택·이미지 선택은 저장 대상 아님)
  for (const el of Array.from(root.querySelectorAll('.cell-sel, .img-selected'))) {
    el.classList.remove('cell-sel', 'img-selected');
    if (!el.getAttribute('class')) el.removeAttribute('class');
  }
  return root.innerHTML;
}

// 로드용: 상대참조 <img src="images/..">를 표시 가능한 URL로 치환
async function resolveImages(html) {
  const doc = new DOMParser().parseFromString(`<div>${html}</div>`, 'text/html');
  const root = doc.body.firstChild;
  for (const img of Array.from(root.querySelectorAll('img'))) {
    const ref = img.getAttribute('src') || '';
    if (!IMG_REF_RE.test(ref)) continue;
    let url = imgUrlCache.get(ref);
    if (!url) {
      try {
        const bytes = await fsReadBytes(ref);
        const ext = ref.split('.').pop().toLowerCase();
        const mime = Object.keys(EXT_OF).find(k => EXT_OF[k] === ext) || 'image/png';
        url = URL.createObjectURL(new Blob([bytes], { type: mime }));
        imgUrlCache.set(ref, url);
      } catch (e) { img.remove(); continue; }
    }
    img.setAttribute('data-ref', ref); // 저장 시 원래 참조를 되찾기 위해
    img.setAttribute('src', url);
  }
  return root.innerHTML;
}

/* ---- 노트 본문 로드/저장 ---- */
async function loadNote(t) {
  if (t.noteLoaded) return;
  if (!t.hasNote) { t.note = ''; t.noteLoaded = true; return; }
  try {
    const html = await fsReadText(`notes/${t.id}.html`);
    t.note = await resolveImages(html);
  } catch (e) { t.note = ''; }
  t.noteLoaded = true;
}

// 임의의 할일 t를 주어진 html로 저장 (에디터에 없는 항목도 가능)
async function writeNoteBody(t, html) {
  if (!t || !connected) return;
  const hasContent = notePlainText(html) !== '' || /<(img|table|hr)/i.test(html);
  setSaveState('저장 중…', false);
  try {
    if (hasContent) {
      const stored = await externalizeImages(html); // 이미지 파일로 분리
      await fsWrite(`notes/${t.id}.html`, stored);
      t.note = html; t.noteLoaded = true; t.hasNote = true;
    } else {
      if (t.hasNote) await fsRemove(`notes/${t.id}.html`);
      t.note = ''; t.noteLoaded = true; t.hasNote = false;
    }
    t.updated = new Date().toISOString();
    await writeIndexNow();
    saveOk();
    searchCache.delete(t.id); // 본문 바뀜 → 검색 캐시 무효화
    dirty = false;
  } catch (e) {
    saveFail('노트 저장에 실패했습니다 — 폴더 연결을 확인하세요');
  }
}

// 현재 에디터에 열린 할일 저장
function saveNoteBody(id) {
  const t = data.todos.find(x => x.id === id);
  if (!t) return Promise.resolve();
  return writeNoteBody(t, $('edNote').innerHTML);
}

async function deleteNoteFile(id, hadNote) {
  if (connected && hadNote) { try { await fsRemove(`notes/${id}.html`); } catch (e) {} }
}

/* ---- 폴더 연결 · 시작 ---- */
async function loadFromFolder() {
  // 파일 없음(새 폴더)과 손상된 index.json을 구분 — 손상 시 절대 덮어쓰지 않는다
  let raw = null, missing = false;
  try { raw = await fsReadText('index.json'); }
  catch (e) { missing = true; }

  let idx = null;
  if (!missing) {
    try { idx = JSON.parse(raw); }
    catch (e) {
      showGate('corrupt');   // 손상 → 게이트로 알리고 중단 (덮어쓰기 금지)
      return;
    }
  }

  revokeAllImageUrls();
  data = indexToData(idx);
  connected = true;
  selectedId = null;
  imgUrlCache.clear(); dataUrlRef.clear(); searchCache.clear();
  if (missing) await writeIndexNow();  // 새 폴더만 초기화
  updateFolderUI();
  hideGate();
  renderAll();
  prewarmBodyCache();  // 검색·GC 대비 백그라운드 준비
}

// 캐시된 blob URL 해제 (메모리 누수 방지)
function revokeAllImageUrls() {
  for (const url of imgUrlCache.values()) {
    if (typeof url === 'string' && url.startsWith('blob:')) { try { URL.revokeObjectURL(url); } catch (e) {} }
  }
}

// 노트 재방문 시 이미지 재연결: 노트 전환에서 blob URL을 revoke하므로, t.note에
// 박혀 있던 예전 blob 주소는 무효다. 화면의 각 이미지를 data-ref(images/해시)로
// (캐시에 없으면 파일에서 다시 만들어) 최신 blob에 연결한다.
async function rebindNoteImages() {
  const imgs = Array.from($('edNote').querySelectorAll('img[data-ref]'));
  for (const img of imgs) {
    const ref = img.getAttribute('data-ref');
    if (!IMG_REF_RE.test(ref)) continue;
    let url = imgUrlCache.get(ref);
    if (!url) {
      try {
        const bytes = await fsReadBytes(ref);
        const ext = ref.split('.').pop().toLowerCase();
        const mime = Object.keys(EXT_OF).find(k => EXT_OF[k] === ext) || 'image/png';
        url = URL.createObjectURL(new Blob([bytes], { type: mime }));
        imgUrlCache.set(ref, url);
      } catch (e) { continue; }
    }
    if (img.getAttribute('src') !== url) img.setAttribute('src', url);
  }
}

// 얻은 디렉터리 핸들로 연결 (선택/드롭 공용). 쓰기 권한 확보 후 로드.
async function connectDirHandle(h) {
  if (!h || h.kind !== 'directory') { toast('폴더가 아닙니다', true); return; }
  try {
    if (typeof h.requestPermission === 'function') {
      const p = await h.requestPermission({ mode: 'readwrite' });
      if (p !== 'granted') { toast('폴더 쓰기 권한이 필요합니다', true); return; }
    }
    rootHandle = h;
    try { await idbSet('dirHandle', h); } catch (e) { /* 무시 */ }
    await loadFromFolder();
    toast(`폴더 연결됨: ${h.name}`);
  } catch (e) {
    toast('폴더 연결에 실패했습니다', true);
  }
}

async function pickFolder() {
  try {
    const h = await window.showDirectoryPicker({ mode: 'readwrite' });
    await connectDirHandle(h);
  } catch (e) {
    if (e && e.name === 'AbortError') return;
    // 보안 프로그램이 폴더 선택 대화상자를 막는 경우 안내
    toast('폴더 선택이 막혔다면, 폴더를 창으로 끌어다 놓아 보세요', true);
  }
}

// 폴더를 창으로 끌어다 놓기 → 디렉터리 핸들 획득 (파일 대화상자를 안 거쳐 DLP 우회)
async function handleFolderDrop(e) {
  e.preventDefault();
  const items = e.dataTransfer && e.dataTransfer.items;
  if (!items || !items.length) return;
  const it = items[0];
  if (typeof it.getAsFileSystemHandle !== 'function') {
    toast('이 브라우저는 폴더 끌어놓기를 지원하지 않습니다 (Chrome/Edge 권장)', true); return;
  }
  try {
    const h = await it.getAsFileSystemHandle();
    if (!h || h.kind !== 'directory') { toast('파일이 아니라 폴더를 끌어다 놓아 주세요', true); return; }
    await connectDirHandle(h);
  } catch (err) {
    toast('폴더를 여는 데 실패했습니다', true);
  }
}

/* ---- 백업 내보내기 / 가져오기 (단일 파일 = 보안 프로그램도 대개 허용) ---- */
function bytesToBase64(bytes) {
  let bin = '';
  const chunk = 0x8000;
  for (let i = 0; i < bytes.length; i += chunk) bin += String.fromCharCode.apply(null, bytes.subarray(i, i + chunk));
  return btoa(bin);
}
function base64ToBytes(b64) {
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}
function downloadBlob(blob, name) {
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url; a.download = name;
  document.body.appendChild(a); a.click(); a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1500);
}

// 전체를 단일 JSON 번들로 묶기 (index + 노트 본문 + 이미지 base64)
async function buildBundle() {
  flushPendingEdits();
  await writeIndexNow();
  const bundle = { app: 'pdx-todo', version: 1, index: buildIndex(), notes: {}, images: {} };
  for (const t of data.todos) {
    if (t.hasNote) { try { bundle.notes[t.id] = await fsReadText(`notes/${t.id}.html`); } catch (e) {} }
  }
  try {
    const imgDir = await rootHandle.getDirectoryHandle('images', { create: false });
    for await (const [name, h] of imgDir.entries()) {
      if (h.kind === 'file') { try { bundle.images[name] = bytesToBase64(await fsReadBytes(`images/${name}`)); } catch (e) {} }
    }
  } catch (e) { /* images 폴더 없음 */ }
  return bundle;
}

// ① 파일로 저장(다운로드)
async function exportBackup() {
  if (!connected) { toast('먼저 저장소를 연결하세요', true); return; }
  try {
    const bundle = await buildBundle();
    const d = new Date();
    const stamp = `${d.getFullYear()}${pad(d.getMonth() + 1)}${pad(d.getDate())}_${pad(d.getHours())}${pad(d.getMinutes())}`;
    downloadBlob(new Blob([JSON.stringify(bundle)], { type: 'application/json' }), `메모백업_${stamp}.json`);
    toast('백업 파일을 저장했습니다');
  } catch (e) { toast('백업에 실패했습니다', true); }
}

// ② 텍스트로 내보내기 — 파일 대화상자가 막혀도 되는 경로 (클립보드/직접 복사)
async function copyBackupText() {
  if (!connected) { toast('먼저 저장소를 연결하세요', true); return; }
  try {
    const json = JSON.stringify(await buildBundle());
    const ta = $('bkText'); if (ta) { ta.value = json; ta.focus(); ta.select(); }
    let copied = false;
    try { await navigator.clipboard.writeText(json); copied = true; } catch (e) {
      try { copied = document.execCommand('copy'); } catch (e2) {}
    }
    toast(copied ? '백업 텍스트를 복사했습니다 — 안전한 곳(메모장 등)에 붙여넣어 보관하세요'
                 : '아래 텍스트를 전체 선택해 복사해 보관하세요');
  } catch (e) { toast('백업 텍스트 생성에 실패했습니다', true); }
}

// 번들 객체로 복원 (파일/텍스트 공용)
function restoreFromBundle(bundle) {
  if (!bundle || !bundle.index || !Array.isArray(bundle.index.todos)) { toast('올바른 백업 데이터가 아닙니다', true); return; }
  const doRestore = async () => {
    if (!connected) { if (!(await connectOPFS())) return; }
    try {
      data = indexToData(bundle.index);
      await writeIndexNow();
      for (const id in (bundle.notes || {})) { try { await fsWrite(`notes/${id}.html`, bundle.notes[id]); } catch (e) {} }
      for (const name in (bundle.images || {})) { try { await fsWrite(`images/${name}`, new Blob([base64ToBytes(bundle.images[name])])); } catch (e) {} }
      revokeAllImageUrls(); imgUrlCache.clear(); dataUrlRef.clear(); searchCache.clear();
      selectedId = null;
      updateFolderUI(); hideGate(); renderAll(); prewarmBodyCache();
      toast('백업을 복원했습니다');
    } catch (e) { toast('복원에 실패했습니다', true); }
  };
  const cnt = bundle.index.todos.length;
  if (connected && data.todos.length) {
    confirmBox(`백업(${cnt}개)으로 현재 내용을 덮어씁니다. 계속할까요?`, doRestore, '복원');
  } else { doRestore(); }
}

// 파일에서 복원 (단일 파일 선택)
async function importBackup(file) {
  let bundle;
  try { bundle = JSON.parse(await file.text()); } catch (e) { toast('백업 파일을 읽을 수 없습니다', true); return; }
  restoreFromBundle(bundle);
}
// 저장 사용량 표시 (용량 안내)
async function showStorageUsage() {
  const el = $('bkUsage'); if (!el) return;
  el.textContent = '';
  try {
    if (navigator.storage && navigator.storage.estimate) {
      const est = await navigator.storage.estimate();
      const mb = n => (n / 1024 / 1024);
      const used = mb(est.usage || 0), quota = mb(est.quota || 0);
      const persisted = (navigator.storage.persisted ? await navigator.storage.persisted() : false);
      el.textContent = `사용 중 약 ${used.toFixed(1)}MB` + (quota ? ` / 한도 약 ${(quota / 1024).toFixed(1)}GB` : '')
        + (persisted ? ' · 영구 저장 켜짐' : '');
    }
  } catch (e) { /* 무시 */ }
}

// 텍스트(붙여넣기)에서 복원 — 파일 대화상자 없이
function pasteRestore() {
  const txt = ($('bkText') && $('bkText').value || '').trim();
  if (!txt) { toast('복원할 백업 텍스트를 붙여넣어 주세요', true); return; }
  let bundle;
  try { bundle = JSON.parse(txt); } catch (e) { toast('붙여넣은 텍스트가 올바른 백업이 아닙니다', true); return; }
  restoreFromBundle(bundle);
}

/* ---- 자동 백업 (파일 1회 지정 → 이후 간격마다 대화상자 없이 자동 덮어쓰기) ---- */
let autoBackupHandle = null;
let autoBackupTimer = null;
let lastAutoBackup = 0;
let backupDirty = false;        // 마지막 백업 이후 변경 있었나
let backupInProgress = false;
const AUTO_BACKUP_MS = 3 * 60 * 1000; // 3분마다 (변경 있을 때만)

async function backupPermOK() {
  if (!autoBackupHandle) return false;
  if (typeof autoBackupHandle.queryPermission !== 'function') return true;
  try { return (await autoBackupHandle.queryPermission({ mode: 'readwrite' })) === 'granted'; }
  catch (e) { return false; }
}
async function writeAutoBackup(force) {
  if (!autoBackupHandle || !connected || backupInProgress) return;
  if (!force && !backupDirty) return;
  if (!(await backupPermOK())) { updateAutoBackupUI(); return; } // 권한 필요 → '재개' 버튼으로
  backupInProgress = true;
  try {
    const bundle = await buildBundle();
    const w = await autoBackupHandle.createWritable();
    await w.write(new Blob([JSON.stringify(bundle)], { type: 'application/json' }));
    await w.close();
    lastAutoBackup = Date.now();
    backupDirty = false;
  } catch (e) { /* 다음 주기에 재시도 */ }
  finally { backupInProgress = false; updateAutoBackupUI(); }
}
function startAutoBackupTimer() {
  if (autoBackupTimer) clearInterval(autoBackupTimer);
  autoBackupTimer = setInterval(() => writeAutoBackup(false), AUTO_BACKUP_MS);
}
function stopAutoBackupTimer() { if (autoBackupTimer) { clearInterval(autoBackupTimer); autoBackupTimer = null; } }

async function linkBackupFile() {
  if (!connected) { toast('먼저 저장소를 연결하세요', true); return; }
  if (typeof window.showSaveFilePicker !== 'function') { toast('이 브라우저는 자동 백업 파일 지정을 지원하지 않습니다', true); return; }
  try {
    const h = await window.showSaveFilePicker({
      suggestedName: '메모_자동백업.json',
      types: [{ description: '메모 백업', accept: { 'application/json': ['.json'] } }],
    });
    autoBackupHandle = h;
    try { await idbSet('backupHandle', h); } catch (e) {}
    backupDirty = true;
    await writeAutoBackup(true);
    startAutoBackupTimer();
    toast('자동 백업 파일을 연결했습니다 — 이후 자동 저장됩니다');
  } catch (e) {
    if (e && e.name === 'AbortError') return;
    toast('자동 백업 파일 지정이 막혔을 수 있습니다', true);
  }
  updateAutoBackupUI();
}
async function resumeAutoBackup() {
  if (!autoBackupHandle) return;
  try {
    const p = await autoBackupHandle.requestPermission({ mode: 'readwrite' });
    if (p === 'granted') { startAutoBackupTimer(); await writeAutoBackup(true); toast('자동 백업을 재개했습니다'); }
    else toast('자동 백업 권한이 필요합니다', true);
  } catch (e) {}
  updateAutoBackupUI();
}
async function unlinkBackupFile() {
  stopAutoBackupTimer();
  autoBackupHandle = null;
  try { await idbSet('backupHandle', null); } catch (e) {}
  updateAutoBackupUI();
  toast('자동 백업을 해제했습니다');
}
async function armAutoBackup() {
  try { autoBackupHandle = (await idbGet('backupHandle')) || null; } catch (e) { autoBackupHandle = null; }
  if (!autoBackupHandle) return;
  if (await backupPermOK()) startAutoBackupTimer(); // 권한 살아있으면 바로 시작, 아니면 '재개' 필요
  updateAutoBackupUI();
}
async function updateAutoBackupUI() {
  const st = $('autoBkStatus'); if (!st) return;
  const link = $('autoBkLink'), resume = $('autoBkResume'), unlink = $('autoBkUnlink');
  if (!autoBackupHandle) {
    st.textContent = '꺼짐 — 백업 파일을 한 번 지정하면 이후 자동으로 저장됩니다';
    link.hidden = false; resume.hidden = true; unlink.hidden = true; return;
  }
  const name = autoBackupHandle.name || '백업 파일';
  const granted = await backupPermOK();
  const last = lastAutoBackup ? new Date(lastAutoBackup) : null;
  const lastTxt = last ? ` · 마지막 ${pad(last.getHours())}:${pad(last.getMinutes())}` : '';
  st.textContent = granted ? `켜짐: ${name}${lastTxt}` : `일시중지: ${name} — [재개]를 눌러 주세요`;
  link.hidden = true; resume.hidden = granted; unlink.hidden = false;
}

/* ---- OPFS(브라우저 전용 파일시스템) 모드 — 대화상자·드래그 없이 연결 ---- */
let usingOPFS = false;
function opfsAvailable() { return !!(navigator.storage && navigator.storage.getDirectory); }
async function connectOPFS() {
  if (!opfsAvailable()) { toast('이 브라우저는 브라우저 저장을 지원하지 않습니다', true); return false; }
  try {
    usingOPFS = true;
    rootHandle = await navigator.storage.getDirectory();
    try { localStorage.setItem('storageMode', 'opfs'); } catch (e) {}
    try { if (navigator.storage.persist) await navigator.storage.persist(); } catch (e) {}
    await loadFromFolder();
    return true;
  } catch (e) {
    usingOPFS = false;
    toast('브라우저 저장 연결에 실패했습니다', true);
    return false;
  }
}

async function initStorage() {
  // 폴더 선택/드래그가 막힌 환경: 이전에 브라우저 저장(OPFS)을 골랐으면 대화상자 없이 바로 연결
  if (localStorage.getItem('storageMode') === 'opfs' && opfsAvailable()) {
    if (await connectOPFS()) return;
  }
  if (!FS_API) { showGate('unsupported'); return; }
  try { rootHandle = (await idbGet('dirHandle')) || null; } catch (e) { rootHandle = null; }
  if (rootHandle && typeof rootHandle.queryPermission === 'function') {
    try {
      if ((await rootHandle.queryPermission({ mode: 'readwrite' })) === 'granted') {
        await loadFromFolder();
        return;
      }
    } catch (e) { /* 무시 */ }
    showGate('reconnect');
    armReconnect();
    return;
  }
  showGate('pick');
}

// 저장된 폴더 재연결 — 첫 사용자 제스처에 권한 요청
function armReconnect() {
  const handler = async e => {
    if (e.target && e.target.closest && e.target.closest('#gateBtn')) return;
    document.removeEventListener('pointerdown', handler, true);
    if (!rootHandle || connected) return;
    try {
      const p = await rootHandle.requestPermission({ mode: 'readwrite' });
      if (p === 'granted') await loadFromFolder();
    } catch (e2) { /* 버튼으로 재시도 가능 */ }
  };
  document.addEventListener('pointerdown', handler, true);
}

function updateFolderUI() {
  const btn = $('btnFile');
  if (btn) {
    btn.hidden = false;
    btn.textContent = usingOPFS ? '💾 브라우저 저장' : (connected && rootHandle ? `📁 ${rootHandle.name}` : '폴더 연결');
    btn.classList.toggle('on', connected);
  }
  const bak = $('btnBackup'); if (bak) bak.hidden = !connected; // 백업 버튼은 연결됐을 때만
}

/* ---- 첫 실행 게이트 ---- */
function showGate(mode) {
  const g = $('folderGate');
  if (!g) return;
  const msg = $('gateMsg'), btn = $('gateBtn'), alt = $('gateAlt');
  const opfsEls = ['gateSep', 'gateOpfs', 'gateOpfsHint', 'gateImport'];
  const showOpfs = mode !== 'reconnect' && opfsAvailable(); // 재연결 중엔 모드 전환 숨김
  opfsEls.forEach(id => { const el = $(id); if (el) el.hidden = !showOpfs; });
  if (mode === 'unsupported') {
    msg.textContent = FS_API ? '' : '폴더 저장은 Chrome 또는 Edge에서 지원됩니다.';
    btn.hidden = FS_API === false ? true : false;
    if (alt) alt.hidden = true;
    if (!FS_API && !opfsAvailable()) msg.textContent = '이 브라우저는 지원되지 않습니다. Chrome 또는 Edge로 열어 주세요.';
  } else if (mode === 'reconnect') {
    msg.textContent = '메모 폴더 접근을 허용해 주세요.';
    btn.textContent = '폴더 다시 연결';
    btn.hidden = false;
    if (alt) alt.hidden = true;
  } else if (mode === 'corrupt') {
    msg.textContent = 'index.json 파일을 읽을 수 없습니다(손상 가능성).\n덮어쓰지 않았습니다. 폴더를 확인하거나 백업으로 복구한 뒤 다시 연결하세요.';
    btn.textContent = '다른 폴더 선택';
    btn.hidden = false;
    if (alt) alt.hidden = false;
  } else {
    msg.textContent = '메모를 저장할 폴더를 선택하세요.\n선택한 폴더 안에 index.json·notes·images로 저장됩니다.';
    btn.textContent = '폴더 선택';
    btn.hidden = false;
    if (alt) alt.hidden = false;
  }
  g.hidden = false;
}
function hideGate() { const g = $('folderGate'); if (g) g.hidden = true; }

/* ===================== 조회 헬퍼 ===================== */

const groupOf = id => data.groups.find(g => g.id === id) || null;

// 그룹 = 할 일 모음집. 소속 할 일의 진행률과 날짜 범위
function groupStats(gid) {
  let total = 0, done = 0, min = null, max = null;
  for (const t of data.todos) {
    if (!isTodo(t) || t.groupId !== gid) continue;
    total++;
    if (t.done) done++;
    if (t.date) {
      if (!min || t.date < min) min = t.date;
      if (!max || t.date > max) max = t.date;
    }
  }
  return { total, done, min, max, pct: total ? Math.round(done / total * 100) : 0 };
}
// 그룹 기간: 직접 지정한 시작/끝 우선, 없으면 소속 할 일 날짜(가장 이른~가장 늦은)로 자동
function groupRange(g, st) {
  st = st || groupStats(g.id);
  let start = g.start || st.min, end = g.end || st.max;
  if (!start) start = end;
  if (!end) end = start;
  if (!start) return null;
  if (end < start) [start, end] = [end, start];
  return { start, end, manual: !!(g.start || g.end) };
}
function fmtRange(r) { return r.start === r.end ? fmtDateShort(r.start) : `${fmtDateShort(r.start)} – ${fmtDateShort(r.end)}`; }
function openGroup(gid) {
  flushPendingEdits();
  view = { type: 'group', groupId: gid };
  doneOpen = false;
  groupPage = { todo: 1, note: 1, meeting: 1 };  // 그룹 진입 시 페이지 초기화
  groupMeetOpen = false;                          // 회의 섹션 기본 닫힘
  renderAll();
}
function setGroupPeriod(gid, which, value) {
  const g = groupOf(gid);
  if (!g) return;
  if (which === 'auto') { delete g.start; delete g.end; }
  else if (validDateKey(value)) g[which] = value;
  else delete g[which];
  persist();
  renderAll();
}

// 뷰에 해당하는 (미완료, 완료, 밀린) 목록
function itemsForView(v) {
  const tk = todayKey();
  const all = data.todos;
  let match;
  const anchor = v.anchor || tk;             // 주/달 뷰의 기준 날짜 (없으면 오늘)
  if (v.type === 'today') match = t => t.date === tk;
  else if (v.type === 'week') {
    const a = mondayKeyOf(anchor), b = shiftDate(a, 6);
    match = t => t.date !== null && t.date >= a && t.date <= b;
  } else if (v.type === 'month') {
    const prefix = monthKeyOf(anchor) + '-';
    match = t => t.date !== null && t.date.startsWith(prefix);
  } else if (v.type === 'date') match = t => t.date === v.date;
  else if (v.type === 'group') match = t => t.groupId === v.groupId;
  else match = () => true; // all, done, incomplete

  const active = all.filter(t => isTodo(t) && !t.done && match(t)); // 자료는 할일 목록에서 제외
  // "밀린 할 일" = 기간 시작 이전의 미완료. 현재(오늘 포함) 기간에서만 표시(과거/미래 이동 시엔 숨김).
  let overdueBefore = null;
  if (v.type === 'today') overdueBefore = tk;
  else if (v.type === 'week' && mondayKeyOf(anchor) === mondayKeyOf(tk)) overdueBefore = mondayKeyOf(tk);
  else if (v.type === 'month' && monthKeyOf(anchor) === monthKeyOf(tk)) overdueBefore = monthKeyOf(tk) + '-01';
  const overdue = overdueBefore
    ? all.filter(t => isTodo(t) && !t.done && t.date !== null && t.date < overdueBefore)
    : [];
  // 각 기간 뷰의 완료함은 그 기간으로만 한정 (오늘=오늘, 주=이번 주, 달=이번 달)
  // 완료 목록은 "완료한 날"(completedAt) 기준. 지난주 등록→오늘 완료면 이번주/오늘 완료에 뜨게.
  // (과거 데이터: completedAt 없으면 수정일 날짜로 폴백)
  const doneKeyOf = t => t.completedAt || (typeof t.updated === 'string' ? t.updated.slice(0, 10) : null);
  let donePeriod = null;
  if (v.type === 'today') donePeriod = k => k === tk;
  else if (v.type === 'date') donePeriod = k => k === v.date;
  else if (v.type === 'week') { const a = mondayKeyOf(anchor), b = shiftDate(a, 6); donePeriod = k => !!k && k >= a && k <= b; }
  else if (v.type === 'month') { const pre = monthKeyOf(anchor) + '-'; donePeriod = k => !!k && k.startsWith(pre); }
  let done;
  if (v.type === 'incomplete') done = [];                       // 미완료 뷰: 완료 항목 숨김
  else if (donePeriod) done = all.filter(t => isTodo(t) && t.done && donePeriod(doneKeyOf(t)));
  else done = all.filter(t => isTodo(t) && t.done && match(t)); // all/done 뷰: 전체 완료
  return { active, done, overdue };
}

const byDate = (a, b) =>
  (a.date === null) - (b.date === null) ||
  (a.date || '').localeCompare(b.date || '') ||
  a.created.localeCompare(b.created);

// 상단 고정 범위: 오늘/특정 날짜는 날짜별, 이번주·이번달은 각각 별도. 그 외 뷰는 고정 없음.
function viewScope() {
  if (view.type === 'today') return 'date:' + todayKey();
  if (view.type === 'date') return 'date:' + view.date;
  if (view.type === 'week') return 'week:' + mondayKeyOf(view.anchor || todayKey());
  if (view.type === 'month') return 'month:' + monthKeyOf(view.anchor || todayKey());
  if (view.type === 'group') return 'group:' + view.groupId;
  if (view.type === 'notes') return 'notes';
  return null;
}
// 현재 뷰가 '오늘/이번 주/이번 달'(현재 기간)인가
function isCurrentPeriod() {
  if (view.type === 'today') return true;
  if (view.type === 'date') return view.date === todayKey();
  if (view.type === 'week') return mondayKeyOf(view.anchor || todayKey()) === mondayKeyOf(todayKey());
  if (view.type === 'month') return monthKeyOf(view.anchor || todayKey()) === monthKeyOf(todayKey());
  return false;
}
// 가운데 패널 앞뒤 이동 (오늘=일, 주=주, 달=달 단위)
function navPeriod(delta) {
  if (view.type === 'today' || view.type === 'date') {
    goDate(shiftDate(view.type === 'today' ? todayKey() : view.date, delta));
  } else if (view.type === 'week') {
    openWeek(shiftDate(view.anchor || todayKey(), delta * 7));
  } else if (view.type === 'month') {
    openMonth(shiftMonth(view.anchor || todayKey(), delta));
  }
}
// 현재 기간(오늘/이번 주/이번 달)으로 복귀
function resetPeriod() {
  if (view.type === 'week') openWeek(todayKey());
  else if (view.type === 'month') openMonth(todayKey());
  else goDate(todayKey());
}
function goDate(dk) {                          // 오늘이면 '오늘' 뷰(밀린 표시), 아니면 날짜 뷰
  if (dk === todayKey()) { flushPendingEdits(); view = { type: 'today', groupId: null }; doneOpen = false; renderAll(); }
  else openDate(dk);
}
function openWeek(anchor) { flushPendingEdits(); view = { type: 'week', groupId: null, anchor: mondayKeyOf(anchor) }; doneOpen = false; renderAll(); }
function openMonth(anchor) { flushPendingEdits(); view = { type: 'month', groupId: null, anchor: shiftMonth(anchor, 0) }; doneOpen = false; renderAll(); }
function isPinned(t, scope) { return !!(scope && t.pins && t.pins.includes(scope)); }

// 현재 뷰의 "밀린 할 일" 경계 (그 이전 날짜가 밀린 항목). 현재 기간에서만 유효.
function overdueBoundary(v) {
  const tk = todayKey();
  if (v.type === 'today') return tk;
  if (v.type === 'week' && mondayKeyOf(v.anchor || tk) === mondayKeyOf(tk)) return mondayKeyOf(tk);
  if (v.type === 'month' && monthKeyOf(v.anchor || tk) === monthKeyOf(tk)) return monthKeyOf(tk) + '-01';
  return null;
}
// 현재 뷰에서 이 항목이 '밀린 할 일'인가
function isOverdueItem(t) {
  const b = overdueBoundary(view);
  return !!(b && isTodo(t) && !t.done && t.date !== null && t.date < b);
}
// 이 항목의 고정 범위: 밀린 항목이면 안정적인 'overdue'(날짜 바뀌어도 유지), 아니면 뷰별 범위
function pinScopeFor(t) { return isOverdueItem(t) ? 'overdue' : viewScope(); }

function togglePin(id) {
  const t = data.todos.find(x => x.id === id);
  if (!t) return;
  const scope = pinScopeFor(t);
  if (!scope) return;
  flushPendingEdits();
  t.pins = Array.isArray(t.pins) ? t.pins : [];
  const i = t.pins.indexOf(scope);
  if (i >= 0) t.pins.splice(i, 1); else t.pins.push(scope);
  persist();
  renderList();
}
// 밀린 할 일 숨기기/복원 (해제할 때까지 유지)
function toggleHidden(id) {
  const t = data.todos.find(x => x.id === id);
  if (!t) return;
  flushPendingEdits();
  t.hidden = !t.hidden;
  persist();
  renderList();
}

/* ===================== 렌더링 ===================== */

function renderAll() {
  renderBrand();
  renderSidebar();
  renderList();
  renderEditor();
  renderNavButtons();
}

function renderBrand() {
  const name = (data && data.name || '').trim();
  const label = name ? `${name}의 메모장` : 'TODO 메모장';
  $('brandTitle').textContent = label;
  document.title = label; // 브라우저 탭 라벨도 갱신
}

// 상단 제목 클릭 → 이름 인라인 편집
function editBrandName() {
  const h1 = $('brandTitle');
  const input = document.createElement('input');
  input.className = 'brand-input';
  input.maxLength = 30;
  input.placeholder = '이름 (예: 홍길동)';
  input.value = (data.name || '');
  h1.replaceWith(input);
  input.focus();
  input.select();
  const finish = save => {
    if (save) { data.name = input.value.trim().slice(0, 30); persist(); }
    input.replaceWith(h1);
    renderBrand();
  };
  input.addEventListener('keydown', e => {
    if (e.key === 'Enter') finish(true);
    if (e.key === 'Escape') finish(false);
  });
  input.addEventListener('blur', () => finish(true));
}

function renderSidebar() {
  const tk = todayKey();
  const act = data.todos.filter(t => isTodo(t) && !t.done); // 자료 제외
  $('cntToday').textContent = act.filter(t => t.date !== null && t.date <= tk).length || '';
  const { active: wk } = itemsForView({ type: 'week' });
  $('cntWeek').textContent = wk.length || '';
  const { active: mo } = itemsForView({ type: 'month' });
  $('cntMonth').textContent = mo.length || '';
  $('cntIncomplete').textContent = act.length || '';
  $('cntAll').textContent = act.length || '';
  $('cntDone').textContent = data.todos.filter(t => isTodo(t) && t.done).length || '';
  const cn = $('cntNotes'); if (cn) cn.textContent = data.todos.filter(isNote).length || '';

  document.querySelectorAll('.nav-item[data-view]').forEach(el =>
    el.classList.toggle('active', view.type === el.dataset.view));

  const wrap = $('groupList');
  const savedScroll = wrap.scrollTop;      // 재렌더 시 그룹 목록 스크롤 위치 유지
  wrap.innerHTML = '';
  for (const g of data.groups) {
    const st = groupStats(g.id);
    const cnt = st.total - st.done; // 자료 제외, 미완료 할일만
    const rg = groupRange(g, st);
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'nav-item' + (view.type === 'group' && view.groupId === g.id ? ' active' : '');
    btn.dataset.group = g.id;
    btn.draggable = true; // 드래그로 순서 조정
    btn.innerHTML =
      `<span class="group-dot" style="background:${g.color}"></span>` +
      `<span class="g-name"></span>` +
      `<button class="g-edit" title="이름 변경" tabindex="-1">✎</button>` +
      `<button class="g-del" title="그룹 삭제" tabindex="-1">✕</button>` +
      `<b class="cnt">${cnt || ''}</b>` +
      (st.total ? `<span class="g-prog" style="width:${st.pct}%;background:${g.color}"></span>` : '');
    btn.querySelector('.g-name').textContent = g.name;
    // 이름 길어 잘릴 때 마우스 올리면 전체 표시 + 진행률·기간
    btn.title = g.name + (st.total ? ` · ${st.done}/${st.total} 완료` : '') + (rg ? ` · ${fmtRange(rg)}` : '');
    wrap.appendChild(btn);
  }
  wrap.scrollTop = savedScroll;
}

function viewTitle() {
  if (view.type === 'date') {
    const [y, m, d] = view.date.split('-').map(Number);
    const dow = new Date(y, m - 1, d).getDay();
    return [`${m}월 ${d}일`, `${DOW[dow]}요일` + (view.date === todayKey() ? ' · 오늘' : '')];
  }
  if (view.type === 'today') return ['오늘', fmtDateShort(todayKey())];
  if (view.type === 'week') {
    const mk = mondayKeyOf(view.anchor || todayKey());
    const [my, mm, md] = mk.split('-').map(Number);
    const sun = new Date(my, mm - 1, md + 6);
    const cur = mk === mondayKeyOf(todayKey());
    return [`${mm}월 ${md}일 – ${sun.getMonth() + 1}월 ${sun.getDate()}일`, cur ? '이번 주' : '주간'];
  }
  if (view.type === 'month') {
    const [y, m] = (view.anchor || todayKey()).split('-').map(Number);
    const cur = monthKeyOf(view.anchor || todayKey()) === monthKeyOf(todayKey());
    return [`${y}년 ${m}월`, cur ? '이번 달' : ''];
  }
  if (view.type === 'incomplete') return ['미완료', ''];
  if (view.type === 'all') return ['전체', ''];
  if (view.type === 'done') return ['완료됨', ''];
  if (view.type === 'notes') return ['자료', '참고용 메모'];
  const g = groupOf(view.groupId);
  const r = g && groupRange(g);
  return [g ? g.name : '그룹', r ? fmtRange(r) : ''];
}

function renderList() {
  // 상단 컨트롤 기본 숨김 (검색/달력 등으로 갈 때 이전 뷰 버튼 잔상 방지)
  $('backToCal').hidden = true;
  $('periodNav').hidden = true;
  $('periodToday').hidden = true;
  if (view.type === 'search') { renderSearch(); return; }
  if (view.type === 'calendar') { renderCalendar(); return; }
  $('todoList').classList.remove('cal-mode');
  const [title, sub] = viewTitle();
  $('viewTitle').textContent = title;
  $('viewSub').textContent = sub;
  $('backToCal').hidden = (view.type !== 'date'); // 날짜 뷰에서만 '달력으로' 표시
  // 앞뒤 이동(오늘/날짜=일, 주=주, 달=달) + 현재 기간 복귀 버튼
  const periodView = view.type === 'today' || view.type === 'date' || view.type === 'week' || view.type === 'month';
  $('periodNav').hidden = !periodView;
  $('periodToday').hidden = !periodView || isCurrentPeriod();
  $('periodToday').textContent = view.type === 'week' ? '이번 주' : view.type === 'month' ? '이번 달' : '오늘';
  const dayKey = view.type === 'today' ? todayKey() : view.type === 'date' ? view.date : null;
  // 날짜 뷰가 휴가일이면 부제에 사유 표시(읽기 전용, 등록은 달력에서)
  if (dayKey) {
    const vacItem = data.todos.find(t => isVacation(t) && t.date === dayKey);
    if (vacItem) $('viewSub').textContent = (sub ? sub + ' · ' : '') + '🏖 ' + (vacItem.title || '휴가');
  }
  // 완료됨 뷰에서는 새 할일을 추가할 곳이 없으므로 입력창 숨김
  document.querySelector('.quick-add').hidden = (view.type === 'done');
  $('quickInput').placeholder = view.type === 'notes' ? '자료 제목 입력 후 Enter' : '할 일 입력 후 Enter';

  const list = $('todoList');
  list.innerHTML = '';
  const frag = document.createDocumentFragment();

  const addSec = (label, cls, onAdd) => {
    const el = document.createElement('div');
    el.className = 'list-sec' + (cls ? ' ' + cls : '') + (onAdd ? ' sec-head' : '');
    if (onAdd) {
      const span = document.createElement('span');
      span.textContent = label;
      const b = document.createElement('button');
      b.type = 'button'; b.className = 'sec-add'; b.title = label + ' 추가'; b.textContent = '+';
      b.addEventListener('click', onAdd);
      el.append(span, b);
    } else {
      el.textContent = label;
    }
    frag.appendChild(el);
  };
  const addRows = items => items.forEach(t => frag.appendChild(rowEl(t)));

  // 자료 뷰: 정보용 메모만 (완료·날짜 없음). 고정된 자료는 맨 위로
  if (view.type === 'notes') {
    const scope = viewScope();
    const all = data.todos.filter(isNote).sort((a, b) => b.updated.localeCompare(a.updated));
    const pinned = all.filter(t => isPinned(t, scope));
    const rest = all.filter(t => !isPinned(t, scope));
    if (all.length === 0) frag.appendChild(emptyEl('자료가 없습니다 — 위에 입력해보세요'));
    if (pinned.length) { addSec(`📌 고정 ${pinned.length}`, 'pinned'); addRows(pinned); }
    addRows(rest);
    list.appendChild(frag);
    return;
  }

  // 그룹 뷰: 섹션별(고정/할일/완료/자료/회의) 최신순 + 개수 제한 + 더보기
  if (view.type === 'group') {
    const gid = view.groupId, scope = viewScope();
    const more = (total, shown, key) => {
      if (total <= shown) return;
      const b = document.createElement('button');
      b.type = 'button'; b.className = 'search-more';
      b.textContent = `더보기 (남은 ${total - shown}개)`;
      b.addEventListener('click', () => { groupPage[key]++; renderList(); });
      frag.appendChild(b);
    };
    const pageRows = (items, key) => {
      const shown = items.slice(0, groupPage[key] * GROUP_PAGE);
      addRows(shown);
      more(items.length, shown.length, key);
    };
    const collapsible = (label, open, onToggle) => {
      const btn = document.createElement('button');
      btn.type = 'button'; btn.className = 'done-toggle';
      btn.textContent = `${open ? '▾' : '▸'} ${label}`;
      btn.addEventListener('click', onToggle);
      frag.appendChild(btn);
    };

    // 상단 요약: 진행률 + 기간(달력 막대로 표시됨)
    const g = groupOf(gid);
    if (g) {
      const st = groupStats(gid), rg = groupRange(g, st);
      const sum = document.createElement('div');
      sum.className = 'gsum';
      const vS = g.start || (rg ? rg.start : ''), vE = g.end || (rg ? rg.end : '');
      sum.innerHTML =
        `<div class="gsum-prog"><div class="gsum-bar"><span style="width:${st.pct}%;background:${g.color}"></span></div>` +
        `<span class="gsum-txt">${st.total ? `${st.done}/${st.total} 완료 · ${st.pct}%` : '할 일 없음'}</span></div>` +
        `<div class="gsum-period"><span class="gsum-lbl">기간</span>` +
        `<input type="date" class="gsum-date${g.start ? '' : ' auto'}" data-gp="start" value="${vS}">` +
        `<span>~</span>` +
        `<input type="date" class="gsum-date${g.end ? '' : ' auto'}" data-gp="end" value="${vE}">` +
        (rg && rg.manual
          ? `<button type="button" class="gsum-auto" data-gp="auto" title="할 일 날짜에 맞춰 자동으로">자동으로</button>`
          : `<span class="gsum-hint">${rg ? '할 일 날짜로 자동 설정됨' : '날짜 있는 할 일을 추가하면 달력에 표시돼요'}</span>`) +
        `</div>`;
      frag.appendChild(sum);
    }

    const gTodos = data.todos.filter(t => isTodo(t) && !t.done && t.groupId === gid);
    const pinned = gTodos.filter(t => isPinned(t, scope)).sort(byNewest);
    const active = gTodos.filter(t => !isPinned(t, scope)).sort(byNewest);
    const gdone = data.todos.filter(t => isTodo(t) && t.done && t.groupId === gid).sort(byUpdated);
    const notes = data.todos.filter(t => isNote(t) && t.groupId === gid).sort(byUpdated);
    const meetings = data.todos.filter(t => isMeeting(t) && t.groupId === gid).sort(byMeetDesc);

    if (pinned.length) { addSec(`📌 고정 ${pinned.length}`, 'pinned'); addRows(pinned); }
    addSec('할 일');
    if (active.length === 0 && pinned.length === 0) frag.appendChild(emptyEl('할 일이 없습니다'));
    pageRows(active, 'todo');
    if (gdone.length) {
      collapsible(`완료 ${gdone.length}`, doneOpen, () => { doneOpen = !doneOpen; renderList(); });
      if (doneOpen) addRows(gdone);
    }
    // 자료
    addSec('자료');
    pageRows(notes, 'note');
    const addN = document.createElement('button');
    addN.type = 'button'; addN.className = 'add-note-row'; addN.textContent = '＋ 자료 추가';
    addN.addEventListener('click', () => addNote(gid));
    frag.appendChild(addN);
    // 회의 (하단, 기본 닫힘)
    collapsible(`회의 ${meetings.length}`, groupMeetOpen, () => { groupMeetOpen = !groupMeetOpen; renderList(); });
    if (groupMeetOpen) {
      pageRows(meetings, 'meeting');
      const addM = document.createElement('button');
      addM.type = 'button'; addM.className = 'add-note-row'; addM.textContent = '＋ 회의 추가';
      addM.addEventListener('click', () => addMeeting(todayKey(), gid));
      frag.appendChild(addM);
    }
    list.appendChild(frag);
    return;
  }

  let { active, done, overdue } = itemsForView(view);

  if (view.type === 'done') {
    if (done.length === 0) frag.appendChild(emptyEl('완료된 할 일이 없습니다'));
    addRows(done.sort((a, b) => b.updated.localeCompare(a.updated)));
  } else {
    // 회의 (오늘·날짜 뷰: 그 날의 회의를 시간순으로 맨 위에) + 회의 추가
    if (dayKey) {
      const meetings = data.todos.filter(t => isMeeting(t) && t.date === dayKey).sort(byTime);
      addSec('회의', null, () => addMeeting(dayKey)); // 라벨 옆 ＋ 버튼으로 추가
      addRows(meetings);
    }
    // 상단 고정 (밀린 항목은 'overdue' 범위, 나머지는 뷰 범위 — 고정은 맨 위로)
    const scope = viewScope();
    let pinned = [];
    if (scope) {
      const isP = t => isPinned(t, pinScopeFor(t));
      pinned = [...overdue.filter(isP), ...active.filter(isP)];
      overdue = overdue.filter(t => !isP(t));
      active = active.filter(t => !isP(t));
      if (pinned.length) { addSec(`📌 고정 ${pinned.length}`, 'pinned'); addRows(pinned.sort(byDate)); }
    }
    // 밀린 할 일 — 보이는 것 / 숨긴 것 분리 (숨김은 해제 전까지 유지)
    const overdueVisible = overdue.filter(t => !t.hidden);
    const overdueHidden = overdue.filter(t => t.hidden);
    if (overdueVisible.length > 0) {
      addSec(`밀린 할 일 ${overdueVisible.length}`, 'overdue');
      addRows(overdueVisible.sort(byDate));
    }
    if (overdueHidden.length > 0) {
      const hbtn = document.createElement('button');
      hbtn.type = 'button';
      hbtn.className = 'done-toggle';
      hbtn.textContent = `${overdueHiddenOpen ? '▾' : '▸'} 🙈 숨긴 밀린 할 일 ${overdueHidden.length}`;
      hbtn.addEventListener('click', () => { overdueHiddenOpen = !overdueHiddenOpen; renderList(); });
      frag.appendChild(hbtn);
      if (overdueHiddenOpen) addRows(overdueHidden.sort(byDate));
    }
    if (view.type === 'week' || view.type === 'month') {
      // 날짜별 섹션
      const byDay = new Map();
      for (const t of active.sort(byDate)) {
        if (!byDay.has(t.date)) byDay.set(t.date, []);
        byDay.get(t.date).push(t);
      }
      if (byDay.size === 0 && overdue.length === 0 && pinned.length === 0) {
        frag.appendChild(emptyEl(view.type === 'week' ? '이번 주 할 일이 없습니다' : '이번 달 할 일이 없습니다'));
      }
      for (const [dk, items] of byDay) {
        addSec(fmtDateShort(dk) + (dk === todayKey() ? ' · 오늘' : ''));
        addRows(items);
      }
    } else {
      if (view.type === 'today' && overdue.length > 0 && active.length > 0) addSec('오늘');
      if (active.length === 0 && overdue.length === 0 && pinned.length === 0) {
        frag.appendChild(emptyEl(view.type === 'today' ? '오늘 할 일이 없습니다 — 위에 입력해보세요' : '할 일이 없습니다'));
      }
      addRows(active.sort(byDate));
    }
    // 이 뷰의 완료 항목 (접힘)
    if (done.length > 0) {
      const tbtn = document.createElement('button');
      tbtn.type = 'button';
      tbtn.className = 'done-toggle';
      tbtn.textContent = `${doneOpen ? '▾' : '▸'} 완료 ${done.length}`;
      tbtn.addEventListener('click', () => { doneOpen = !doneOpen; renderList(); });
      frag.appendChild(tbtn);
      if (doneOpen) addRows(done.sort((a, b) => b.updated.localeCompare(a.updated)));
    }
  }
  list.appendChild(frag);
}

function emptyEl(msg) {
  const el = document.createElement('div');
  el.className = 'list-empty';
  el.textContent = msg;
  return el;
}

/* ---------- 달력 뷰 ---------- */

function renderCalendar() {
  $('viewTitle').textContent = '달력';
  $('viewSub').textContent = `${calY}년 ${calM + 1}월`;
  document.querySelector('.quick-add').hidden = true;

  const host = $('todoList');
  host.classList.add('cal-mode');
  host.innerHTML = '';

  // 헤더 (월 이동)
  const head = document.createElement('div');
  head.className = 'cal-head';
  head.innerHTML =
    `<button class="cal-nav" data-cal="prev" title="이전 달">◀</button>` +
    `<span class="cal-title">${calY}년 ${calM + 1}월</span>` +
    `<button class="cal-nav" data-cal="next" title="다음 달">▶</button>` +
    `<button class="cal-today" data-cal="today">오늘</button>`;
  host.appendChild(head);

  // 이 달 날짜별 할일 모으기
  const prefix = `${calY}-${pad(calM + 1)}-`;
  const byDay = {};
  for (const t of data.todos) {
    if (t.date && t.date.startsWith(prefix)) (byDay[t.date] ||= []).push(t);
  }

  const dowRow = document.createElement('div');
  dowRow.className = 'cal-dow-row';
  for (const [i, name] of DOW.entries()) {
    const h = document.createElement('div');
    h.className = 'cal-dow' + (i === 0 ? ' sun' : i === 6 ? ' sat' : '');
    h.textContent = name;
    dowRow.appendChild(h);
  }
  host.appendChild(dowRow);

  const grid = document.createElement('div');
  grid.className = 'cal-grid';

  const firstDow = new Date(calY, calM, 1).getDay();
  const daysInMonth = new Date(calY, calM + 1, 0).getDate();
  const tk = todayKey();
  const weeks = Math.ceil((firstDow + daysInMonth) / 7);
  // 칸 i(0부터)의 날짜키 — 앞뒤 빈칸은 이전/다음 달 날짜 (그룹 막대 계산용)
  const keyAt = i => keyOf(new Date(calY, calM, i - firstDow + 1));
  const place = (el, i) => { el.style.gridRow = String(Math.floor(i / 7) + 1); el.style.gridColumn = String(i % 7 + 1); };

  // 그룹 막대: 기간(시작~끝)이 있는 그룹을 주 단위 조각으로 나눠 길게 표시
  const MAX_LANES = 3;
  const gInfo = data.groups.map(g => {
    const st = groupStats(g.id), r = groupRange(g, st);
    return r ? { g, st, r } : null;
  }).filter(Boolean);
  const weekLanes = [];   // 주별 사용 줄 수
  const bars = [];
  for (let w = 0; w < weeks; w++) {
    const wa = keyAt(w * 7), wb = keyAt(w * 7 + 6);
    const segs = gInfo.filter(x => x.r.start <= wb && x.r.end >= wa).map(x => {
      let c0 = 0, c1 = 6;
      for (let c = 0; c < 7; c++) { const k = keyAt(w * 7 + c); if (k < x.r.start) c0 = c + 1; if (k > x.r.end && c1 === 6) c1 = c - 1; }
      return { ...x, c0, c1, contL: x.r.start < wa, contR: x.r.end > wb };
    }).sort((p, q) => p.c0 - q.c0 || (q.c1 - q.c0) - (p.c1 - p.c0));
    const laneEnd = [];
    let hidden = 0;
    for (const sg of segs) {
      let lane = laneEnd.findIndex(e => e < sg.c0);
      if (lane < 0) lane = laneEnd.length;
      if (lane >= MAX_LANES) { hidden++; continue; }
      laneEnd[lane] = sg.c1;
      bars.push({ ...sg, w, lane });
    }
    weekLanes[w] = laneEnd.length;
    if (hidden) bars.push({ more: hidden, w, lane: MAX_LANES - 1 });
  }

  const total = weeks * 7;
  for (let i = 0; i < total; i++) {
    const d = i - firstDow + 1;
    const lanes = weekLanes[Math.floor(i / 7)] || 0;
    if (d < 1 || d > daysInMonth) {
      const e = document.createElement('div');
      e.className = 'cal-cell empty';
      place(e, i);
      grid.appendChild(e);
      continue;
    }
    const dk = `${calY}-${pad(calM + 1)}-${pad(d)}`;
    const dow = i % 7;
    const dayItems = byDay[dk] || [];
    const meetings = dayItems.filter(isMeeting).sort(byTime);
    const todos = dayItems.filter(isTodo).sort((a, b) => a.created.localeCompare(b.created));
    const vacItem = dayItems.find(isVacation);
    const isVac = !!vacItem;
    const ordered = [...meetings, ...todos]; // 회의 최우선

    const cell = document.createElement('div');
    cell.className = 'cal-cell'
      + (dow === 0 ? ' sun' : dow === 6 ? ' sat' : '')
      + (dk === tk ? ' today' : '')
      + (isVac ? ' vac' : '');
    cell.dataset.day = dk;
    place(cell, i);
    if (lanes) cell.style.setProperty('--lanes', lanes); // 그룹 막대 자리만큼 칩을 아래로

    let html = `<div class="cal-daynum"><span>${d}</span>` +
      `<button class="cal-add" data-add="${dk}" title="이 날 할 일 추가" tabindex="-1">＋</button></div>`;
    html += '<div class="cal-chips">';
    if (isVac) html += `<span class="cal-vac">🏖 ${escapeText(vacItem.title || '휴가')}</span>`;
    const MAX = Math.max(1, 4 - lanes);
    ordered.slice(0, MAX).forEach(t => {
      const mtg = isMeeting(t);
      const g = groupOf(t.groupId);
      const dot = (!mtg && g) ? `<span class="chip-dot" style="background:${g.color}"></span>` : '';
      const timeLbl = (mtg && t.time) ? `<span class="chip-time">${escapeText(t.time)}</span>` : '';
      const tip = escapeText((mtg && t.time ? t.time + ' ' : '') + (t.title || '(제목 없음)'));
      html += `<button class="cal-chip${mtg ? ' meeting' : ''}${t.done ? ' done' : ''}${t.id === selectedId ? ' sel' : ''}" ` +
        `data-id="${t.id}" title="${tip}">${dot}${timeLbl}<span class="chip-t"></span></button>`;
    });
    if (ordered.length > MAX) html += `<span class="cal-more">+${ordered.length - MAX}개</span>`;
    html += '</div>';
    cell.innerHTML = html;
    // 제목은 textContent로 안전하게
    const chips = cell.querySelectorAll('.cal-chip .chip-t');
    ordered.slice(0, MAX).forEach((t, i) => { chips[i].textContent = t.title || '(제목 없음)'; });
    grid.appendChild(cell);
  }

  // 그룹 막대는 칸 위에 겹쳐 그린다 (같은 grid 위치 지정)
  for (const b of bars) {
    const el = document.createElement('button');
    el.type = 'button';
    el.style.gridRow = String(b.w + 1);
    el.style.setProperty('--lane', b.lane);
    if (b.more) {
      el.className = 'cal-gbar more';
      el.style.gridColumn = '7';
      el.textContent = `+${b.more}`;
      el.title = `그룹 ${b.more}개 더`;
      el.disabled = true;
      grid.appendChild(el);
      continue;
    }
    const { g, st, r } = b;
    const allDone = st.total > 0 && st.done === st.total;
    el.className = 'cal-gbar' + (b.contL ? ' cont-l' : '') + (b.contR ? ' cont-r' : '') + (allDone ? ' done' : '');
    el.dataset.group = g.id;
    el.style.gridColumn = `${b.c0 + 1} / ${b.c1 + 2}`;
    el.style.setProperty('--gc', g.color);
    el.title = `${g.name} · ${fmtRange(r)}` + (st.total ? ` · ${st.done}/${st.total} 완료` : '');
    el.innerHTML = `<span class="gbar-t"></span>` + (st.total ? `<span class="gbar-p">${allDone ? '✓' : `${st.done}/${st.total}`}</span>` : '');
    el.querySelector('.gbar-t').textContent = g.name;
    grid.appendChild(el);
  }

  host.appendChild(grid);
}

function moveCalMonth(delta) {
  const d = new Date(calY, calM + delta, 1);
  calY = d.getFullYear(); calM = d.getMonth();
  renderCalendar();
}

// 특정 날짜에 새 할 일 추가 후 편집기 제목에 포커스
// 달력에서 날짜 셀 클릭 → 그 날짜의 목록 뷰로 이동 (오늘 뷰처럼)
function openDate(dk) {
  flushPendingEdits();
  view = { type: 'date', groupId: null, date: dk };
  doneOpen = false;
  renderAll();
}

// 자료(정보용 메모) 새로 추가 — 그룹에 속하게 생성하고 에디터로
function addNote(groupId) {
  flushPendingEdits();
  const t = {
    id: uid(), title: '', done: false, kind: 'note',
    groupId: groupId || null, date: null, pins: [],
    note: '', noteLoaded: true, hasNote: false,
    created: new Date().toISOString(), updated: new Date().toISOString(),
  };
  data.todos.push(t);
  selectedId = t.id;
  persist();
  renderAll();
  $('edTitle').focus();
}

// 회의(일시+메모) 새로 추가 — 그 날짜(+선택 그룹)로 생성하고 에디터로
function addMeeting(dateKey, groupId) {
  flushPendingEdits();
  const t = {
    id: uid(), title: '', done: false, kind: 'meeting',
    groupId: groupId || null, date: dateKey, time: '09:00', pins: [],
    note: '', noteLoaded: true, hasNote: false,
    created: new Date().toISOString(), updated: new Date().toISOString(),
  };
  data.todos.push(t);
  selectedId = t.id;
  persist();
  renderAll();
  $('edTitle').focus();
}

// 휴가: 날짜별 등록/해제 (사유 포함). 달력에서 여러 날 드래그 선택 후 일괄 처리.
function vacationOn(dateKey) { return data.todos.some(t => isVacation(t) && t.date === dateKey); }
function setVacation(dateKey, reason) {
  const ex = data.todos.find(t => isVacation(t) && t.date === dateKey);
  if (ex) { ex.title = reason || '휴가'; ex.updated = new Date().toISOString(); }
  else data.todos.push({
    id: uid(), title: reason || '휴가', done: false, kind: 'vacation',
    groupId: null, date: dateKey, pins: [],
    note: '', noteLoaded: true, hasNote: false,
    created: new Date().toISOString(), updated: new Date().toISOString(),
  });
}
function removeVacation(dateKey) {
  const ex = data.todos.find(t => isVacation(t) && t.date === dateKey);
  if (ex) { data.todos = data.todos.filter(t => t.id !== ex.id); if (selectedId === ex.id) selectedId = null; }
}
// 여러 날 일괄 적용
function applyVacation(dateKeys, reason, remove) {
  flushPendingEdits();
  for (const dk of dateKeys) { if (remove) removeVacation(dk); else setVacation(dk, reason); }
  persist();
  renderAll();
}

/* ---- 달력 여러 날 드래그 선택 → 휴가 모달 ---- */
let calSel = null;            // { start, cur, x, y, dragging }
let suppressCalClick = false; // 드래그 직후 셀 클릭(openDate) 무시
let vacDays = [];             // 모달이 처리할 날짜들
let justOpenedVac = false;    // 모달 여는 클릭이 backdrop을 바로 닫는 것 방지

function calRangeDays(a, b) {  // a~b 사이 날짜키 목록(정렬)
  const [lo, hi] = a <= b ? [a, b] : [b, a];
  const days = [];
  for (let d = lo, i = 0; i < 400 && d <= hi; i++, d = shiftDate(d, 1)) days.push(d);
  return days;
}
function highlightCalRange(a, b) {
  const set = new Set(calRangeDays(a, b));
  document.querySelectorAll('.cal-cell[data-day]').forEach(c =>
    c.classList.toggle('cal-selecting', set.has(c.dataset.day)));
}
function clearCalHighlight() {
  document.querySelectorAll('.cal-cell.cal-selecting').forEach(c => c.classList.remove('cal-selecting'));
}
function openVacationModal(days) {
  if (!days.length) return;
  vacDays = days.slice();
  const fmt = k => { const [, m, d] = k.split('-').map(Number); return `${m}월 ${d}일`; };
  $('vacRange').textContent = (days.length === 1 ? fmt(days[0]) : `${fmt(days[0])} – ${fmt(days[days.length - 1])}`) + ` · ${days.length}일`;
  const existing = days.map(k => data.todos.find(t => isVacation(t) && t.date === k)).find(Boolean);
  $('vacReason').value = existing ? (existing.title || '휴가') : '연차';
  $('vacRemove').hidden = !days.some(vacationOn);   // 이미 휴가인 날 있을 때만 '해제'
  $('vacModal').hidden = false;
  justOpenedVac = true;
  requestAnimationFrame(() => { justOpenedVac = false; });
  $('vacReason').focus(); $('vacReason').select();
}
function closeVacationModal() { $('vacModal').hidden = true; vacDays = []; }

function addTodoOnDate(dateKey) {
  flushPendingEdits();
  const t = {
    id: uid(), title: '', done: false,
    groupId: view.type === 'group' ? view.groupId : null,
    date: dateKey,
    note: '', noteLoaded: true, hasNote: false,
    created: new Date().toISOString(), updated: new Date().toISOString(),
  };
  data.todos.push(t);
  selectedId = t.id;
  persist();
  renderAll();
  $('edTitle').focus();
}

function rowEl(t) {
  const note = isNote(t);
  const meeting = isMeeting(t);
  const scope = viewScope();
  const overdueItem = isOverdueItem(t);
  // 자료 뷰에선 자료가, 그 외(할일/그룹 뷰)에선 할일이 고정 대상 (회의는 고정 안 함)
  const pinnable = !!scope && (view.type === 'notes' ? note : isTodo(t));
  // 밀린 항목은 'overdue' 범위로 고정(날짜 바뀌어도 유지)
  const pinned = pinnable && isPinned(t, pinScopeFor(t));

  const row = document.createElement('div');
  row.className = 'todo-row'
    + (isTodo(t) && t.done ? ' done' : '')
    + (note ? ' note-row' : '')
    + (meeting ? ' meeting-row' : '')
    + (pinned ? ' pinned' : '')
    + (t.id === selectedId ? ' selected' : '');
  row.dataset.id = t.id;
  row.tabIndex = 0; // 키보드 선택 가능

  const g = groupOf(t.groupId);
  const tk = todayKey();
  const hasNote = !!t.hasNote;

  const metas = [];
  if (meeting && t.time) metas.push(`<span class="meta-time">🕐 ${escapeText(t.time)}</span>`);
  if (g && view.type !== 'group') {
    metas.push(`<span class="meta-group"><span class="group-dot" style="background:${g.color}"></span>${escapeText(g.name)}</span>`);
  }
  if (isTodo(t) && t.date && view.type !== 'week') {
    const od = !t.done && t.date < tk;
    metas.push(`<span class="meta-date${od ? ' overdue' : ''}">${fmtDateShort(t.date)}</span>`);
  }
  if (hasNote) metas.push(`<span class="meta-note">📄</span>`);

  row.innerHTML =
    (note ? `<span class="note-ico" aria-hidden="true">📎</span>`
      : meeting ? `<span class="note-ico" aria-hidden="true">📅</span>`
      : `<button class="todo-check" type="button" title="완료">✓</button>`) +
    `<div class="todo-main">` +
      `<div class="todo-title"></div>` +
      (metas.length ? `<div class="todo-meta">${metas.join('')}</div>` : '') +
    `</div>` +
    (pinnable ? `<button class="row-pin${pinned ? ' on' : ''}" type="button" tabindex="-1" title="${pinned ? '고정 해제' : '상단 고정'}">📌</button>` : '') +
    (overdueItem ? `<button class="row-hide${t.hidden ? ' on' : ''}" type="button" tabindex="-1" title="${t.hidden ? '다시 표시' : '숨기기'}">${t.hidden ? '👁' : '🙈'}</button>` : '') +
    `<button class="row-del" type="button" title="삭제">✕</button>`;
  row.querySelector('.todo-title').textContent = t.title || '(제목 없음)';
  return row;
}

function escapeText(s) {
  const d = document.createElement('div');
  d.textContent = s;
  return d.innerHTML;
}

/* ===================== 검색 =====================
   성능: 본문 순수텍스트(태그·base64 제외)를 캐시하고 할일 수정 시에만 재계산.
   검색 자체는 캐시된 소문자 문자열 indexOf 대조라 문서가 많아도 빠르다. */

// <template>은 비활성(browsing context 없는) 문서 소속이라 innerHTML에 담긴
// <img src="images/..">·<img src="http..">가 실제 리소스를 로드(GET)하지 않는다.
// (일반 div는 현재 문서 소속이라 prewarm/검색이 모든 노트를 훑을 때 이미지마다
//  서버로 GET을 날려 404 로그가 대량으로 쌓였다.)
const _stripEl = document.createElement('template');
function notePlainText(html) {
  _stripEl.innerHTML = html || '';
  // textContent는 속성(img src의 base64 등)을 포함하지 않아 안전·경량
  return _stripEl.content.textContent.replace(/\s+/g, ' ').trim();
}

// 캐시 조회(동기) — 없으면 제목만 있는 임시 항목 (본문은 ensureBodyCache가 채움)
function getCache(t) {
  const c = searchCache.get(t.id);
  if (c && c.updated === t.updated) return c;
  const title = t.title || '';
  return { updated: t.updated, title, titleLc: title.toLowerCase(), body: '', bodyLc: '' };
}

// 본문 검색 준비: 노트 파일을 읽어 텍스트 캐시 (수정된 것만, 동시성 제한)
let prewarming = false, prewarmDone = 0, prewarmTotal = 0;
async function ensureBodyCache(onProgress) {
  if (!connected) return;
  const need = data.todos.filter(t => {
    const c = searchCache.get(t.id);
    return !c || c.updated !== t.updated;
  });
  prewarmTotal = need.length; prewarmDone = 0;
  const CHUNK = 24;
  for (let i = 0; i < need.length; i += CHUNK) {
    await Promise.all(need.slice(i, i + CHUNK).map(async t => {
      const title = t.title || '';
      let body = '';
      if (t.hasNote) { try { body = notePlainText(await fsReadText(`notes/${t.id}.html`)); } catch (e) {} }
      searchCache.set(t.id, { updated: t.updated, title, titleLc: title.toLowerCase(), body, bodyLc: body.toLowerCase() });
      prewarmDone++;
    }));
    if (onProgress) onProgress(prewarmDone, prewarmTotal);
  }
}

// 시작 직후 유휴 시간에 본문 캐시를 미리 채우고, 참조 없는 이미지 파일 정리(GC)
function prewarmBodyCache() {
  if (prewarming || !connected) return;
  prewarming = true;
  const run = async () => {
    try {
      await ensureBodyCache();
      await gcImages();
    } catch (e) { /* 무시 */ }
    prewarming = false;
  };
  if (window.requestIdleCallback) requestIdleCallback(run, { timeout: 3000 });
  else setTimeout(run, 800);
}

// 어떤 노트에서도 참조하지 않는 images/ 파일 삭제 (노트 캐시가 준비된 뒤 실행)
async function gcImages() {
  if (!connected || !rootHandle) return;
  // 참조된 해시 수집: 저장된 노트 HTML을 읽어 images/ 참조 추출
  const used = new Set();
  for (const t of data.todos) {
    if (!t.hasNote) continue;
    try {
      const html = await fsReadText(`notes/${t.id}.html`);
      for (const m of html.matchAll(/images\/([A-Za-z0-9._-]+)/g)) used.add(m[1]);
    } catch (e) { return; } // 하나라도 못 읽으면 안전하게 중단(오삭제 방지)
  }
  let imgDir;
  try { imgDir = await rootHandle.getDirectoryHandle('images', { create: false }); }
  catch (e) { return; }
  const toDelete = [];
  try {
    for await (const [name, h] of imgDir.entries()) {
      if (h.kind === 'file' && !used.has(name)) toDelete.push(name);
    }
  } catch (e) { return; }
  for (const name of toDelete) { try { await imgDir.removeEntry(name); imgUrlCache.delete(`images/${name}`); } catch (e) {} }
}

// 질의를 검색어 조각으로 분해: "a and b" → ['a','b'] (각 조각은 소문자 부분일치 대상)
function parseQuery(q) {
  return q.split(/\s+and\s+/i).map(s => s.trim().toLowerCase()).filter(Boolean);
}

// 수정일 기준 최신 가점 (0~30, 최근일수록 높음)
function recencyBonus(updated) {
  const ageDays = (Date.now() - new Date(updated).getTime()) / 86400000;
  if (!isFinite(ageDays) || ageDays < 0) return 15;
  return Math.max(0, 30 - ageDays * 0.3); // ~100일이면 0
}

function runSearch() {
  const terms = parseQuery(search.q);
  search.hlTerms = terms;
  if (terms.length === 0) { search.results = []; return; }
  const scope = search.scope;
  const scoreList = [];

  for (const t of data.todos) {
    if (!search.includeDone && t.done) continue;
    if (search.group && t.groupId !== search.group) continue;
    const c = getCache(t);

    // AND: 모든 조각이 범위 안 어딘가에 있어야 함
    let ok = true, titleHit = false, bodyHit = false;
    for (const term of terms) {
      const inTitle = scope !== 'body' && c.titleLc.includes(term);
      const inBody = scope !== 'title' && c.bodyLc.includes(term);
      if (!inTitle && !inBody) { ok = false; break; }
      if (inTitle) titleHit = true;
      if (inBody && !inTitle) bodyHit = true;
    }
    if (!ok) continue;

    // 점수: 제목 매칭 > 본문, 제목 시작 일치 보너스 + 최신 가점
    const allInTitle = terms.every(term => c.titleLc.includes(term));
    let score = allInTitle ? 100 : (titleHit ? 70 : 40);
    if (c.titleLc.startsWith(terms[0])) score += 20;
    score += recencyBonus(t.updated);

    scoreList.push({ t, titleHit, bodyHit, score });
  }

  scoreList.sort((a, b) =>
    b.score - a.score || (b.t.updated || '').localeCompare(a.t.updated || ''));
  search.results = scoreList;
}

// 텍스트에서 검색어들을 <mark>로 강조 (이스케이프 후)
function highlight(text, terms) {
  let html = escapeText(text);
  if (!terms.length) return html;
  // 이스케이프된 텍스트 위에서 대소문자 무시 치환
  const esc = terms.map(t => escapeText(t)).filter(Boolean)
    .sort((a, b) => b.length - a.length)
    .map(t => t.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
  if (!esc.length) return html;
  const re = new RegExp('(' + esc.join('|') + ')', 'gi');
  return html.replace(re, '<mark>$1</mark>');
}

// 본문에서 첫 매칭 주변 스니펫
function bodySnippet(bodyLc, body, terms) {
  let pos = -1;
  for (const term of terms) {
    const i = bodyLc.indexOf(term);
    if (i >= 0 && (pos < 0 || i < pos)) pos = i;
  }
  if (pos < 0) return '';
  const start = Math.max(0, pos - 30);
  const end = Math.min(body.length, pos + 70);
  return (start > 0 ? '…' : '') + body.slice(start, end) + (end < body.length ? '…' : '');
}

function renderSearch() {
  document.querySelector('.quick-add').hidden = true;
  $('todoList').classList.remove('cal-mode');
  const n = search.results.length;
  $('viewTitle').textContent = '검색';
  $('viewSub').textContent = search.q.trim() ? `${n}개 결과` : '검색어를 입력하세요';

  const list = $('todoList');
  list.innerHTML = '';

  // 필터 줄
  const bar = document.createElement('div');
  bar.className = 'search-filter';
  const groupOpts = ['<option value="">모든 그룹</option>']
    .concat(data.groups.map(g => `<option value="${g.id}"${search.group === g.id ? ' selected' : ''}>${escapeText(g.name)}</option>`))
    .join('');
  bar.innerHTML =
    `<select id="sfGroup" aria-label="그룹 필터">${groupOpts}</select>` +
    `<label class="sf-check"><input type="checkbox" id="sfDone"${search.includeDone ? ' checked' : ''}> 완료 포함</label>`;
  list.appendChild(bar);

  if (!search.q.trim()) {
    list.appendChild(emptyEl('제목·본문에서 검색합니다'));
    return;
  }
  if (n === 0) {
    list.appendChild(emptyEl('일치하는 할 일이 없습니다'));
    return;
  }

  const frag = document.createDocumentFragment();
  const shown = search.results.slice(0, search.page * SEARCH_PAGE);
  for (const r of shown) frag.appendChild(searchRow(r));
  list.appendChild(frag);

  if (search.results.length > shown.length) {
    const more = document.createElement('button');
    more.type = 'button';
    more.className = 'search-more';
    more.id = 'searchMore';
    more.textContent = `더보기 (남은 ${search.results.length - shown.length}개)`;
    list.appendChild(more);
  }
}

function searchRow(r) {
  const t = r.t;
  const c = getCache(t);
  const terms = search.hlTerms;
  const row = document.createElement('div');
  row.className = 'todo-row search-row' + (t.done ? ' done' : '') + (t.id === selectedId ? ' selected' : '');
  row.dataset.id = t.id;
  row.tabIndex = 0;

  const g = groupOf(t.groupId);
  const metas = [];
  if (g) metas.push(`<span class="meta-group"><span class="group-dot" style="background:${g.color}"></span>${escapeText(g.name)}</span>`);
  if (t.date) metas.push(`<span class="meta-date">${fmtDateShort(t.date)}</span>`);
  if (t.done) metas.push(`<span class="meta-done">완료</span>`);

  const snip = r.bodyHit ? bodySnippet(c.bodyLc, c.body, terms) : '';
  row.innerHTML =
    `<button class="todo-check" type="button" title="완료">✓</button>` +
    `<div class="todo-main">` +
      `<div class="todo-title">${highlight(t.title || '(제목 없음)', terms)}</div>` +
      (snip ? `<div class="search-snip">${highlight(snip, terms)}</div>` : '') +
      (metas.length ? `<div class="todo-meta">${metas.join('')}</div>` : '') +
    `</div>`;
  return row;
}

// 검색 실행(디바운스) — 본문 범위면 노트 캐시를 먼저 준비
const doSearch = debounce(async () => {
  if (search.scope !== 'title' && search.q.trim()) {
    await ensureBodyCache((done, total) => {
      if (total > 40 && view.type === 'search') $('viewSub').textContent = `검색 색인 준비 중… ${done}/${total}`;
    });
  }
  runSearch();
  search.page = 1;
  renderSearch();
}, 150);

// 범위/필터 변경 시 재검색 (본문 캐시 필요하면 준비)
async function rerunSearch() {
  if (search.scope !== 'title' && search.q.trim()) await ensureBodyCache();
  runSearch();
  search.page = 1;
  renderSearch();
}

function enterSearch() {
  if (view.type !== 'search') { prevView = view; view = { type: 'search' }; }
  renderSidebarActive();
}

function exitSearch() {
  $('searchInput').value = '';
  search.q = '';
  $('searchClear').hidden = true;
  view = prevView || { type: 'today', groupId: null };
  prevView = null;
  search.hlTerms = [];
  renderAll();
}

function renderSidebarActive() {
  document.querySelectorAll('.nav-item[data-view]').forEach(el =>
    el.classList.toggle('active', view.type === el.dataset.view));
}

// 에디터에서 검색어 첫 위치로 스크롤 + 강조 (저장에 영향 없음)
function highlightInNote() {
  const terms = search.hlTerms;
  if (!terms.length) return;
  const note = $('edNote');
  const walker = document.createTreeWalker(note, NodeFilter.SHOW_TEXT);
  let node;
  while ((node = walker.nextNode())) {
    const lc = node.nodeValue.toLowerCase();
    let idx = -1;
    for (const term of terms) { const i = lc.indexOf(term); if (i >= 0 && (idx < 0 || i < idx)) { idx = i; var hitTerm = term; } }
    if (idx >= 0) {
      const range = document.createRange();
      range.setStart(node, idx);
      range.setEnd(node, idx + hitTerm.length);
      const sel = window.getSelection();
      sel.removeAllRanges();
      sel.addRange(range);
      const sp = range.getBoundingClientRect ? range.getClientRects()[0] : null;
      (node.parentElement || note).scrollIntoView({ block: 'center' });
      return;
    }
  }
}

/* ===================== 에디터 ===================== */

function renderEditor() {
  const t = data.todos.find(x => x.id === selectedId) || null;
  $('editorEmpty').hidden = !!t;
  $('editorBody').hidden = !t;
  hideTableBar();
  if (!t) return;

  // 다른 노트로 전환 시 이전 노트의 blob URL 해제 (메모리 누수 방지)
  if (t.id !== lastEditorNoteId) {
    revokeAllImageUrls();
    imgUrlCache.clear(); dataUrlRef.clear();
    cellSel = []; cellAnchor = null;  // 선택 상태 초기화(요소는 새 렌더로 사라짐)
    lastEditorNoteId = t.id;
  }

  $('editorBody').classList.toggle('is-note', isNote(t));       // 자료: 완료·날짜 숨김
  $('editorBody').classList.toggle('is-meeting', isMeeting(t)); // 회의: 완료 숨김, 시간 표시
  $('edDone').checked = t.done;
  $('edTitle').value = t.title;
  $('edDate').value = t.date || '';
  $('edTime').value = t.time || '';

  const sel = $('edGroup');
  sel.innerHTML = '<option value="">미분류</option>' +
    data.groups.map(g => `<option value="${g.id}">${escapeText(g.name)}</option>`).join('');
  sel.value = t.groupId || '';

  const note = $('edNote');
  if (t.noteLoaded) {
    note.innerHTML = sanitizeHTML(t.note || '');
    refreshTodoLinks(note);
    rebindNoteImages();  // 재방문 시 revoke된 blob을 data-ref로 다시 연결
    if (view.type === 'search' && search.hlTerms.length) highlightInNote();
  } else {
    // 본문 지연 로딩 — 로드 후 (여전히 선택돼 있으면) 다시 그림
    note.innerHTML = '<p class="note-loading">불러오는 중…</p>';
    const id = t.id;
    loadNote(t).then(() => { if (selectedId === id) renderEditor(); });
  }
}

// 할일 링크 텍스트를 대상 할일의 현재 제목으로 갱신 (삭제됐으면 표시)
function refreshTodoLinks(note) {
  note.querySelectorAll('a[data-todo]').forEach(a => {
    const lt = data.todos.find(x => x.id === a.dataset.todo);
    a.textContent = lt ? (lt.title || '(제목 없음)') : '(삭제된 할 일)';
  });
}

// 줄 맨 앞의 #(1~3개) 뒤에 스페이스 → 그 줄을 헤딩(h1~h3)으로. (마크다운식, 3단계까지)
function applyMarkdownHeading() {
  const sel = window.getSelection();
  if (!sel.rangeCount || !sel.isCollapsed) return false;
  const range = sel.getRangeAt(0);
  const node = range.startContainer;
  if (node.nodeType !== 3) return false;                 // 텍스트 노드 안에서만
  const before = node.textContent.slice(0, range.startOffset);
  const m = before.match(/^(#{1,3})$/);                  // 캐럿 앞이 정확히 #~### 뿐
  if (!m) return false;
  for (let p = node.previousSibling; p; p = p.previousSibling) {
    if ((p.textContent || '').length) return false;      // 줄(블록) 맨 앞이어야 함
  }
  const level = m[1].length;
  // 1) 먼저 그 줄을 헤딩으로 (내용에 '#'이 있는 상태라 formatBlock이 확실히 동작)
  document.execCommand('formatBlock', false, '<h' + level + '>');
  // 2) 헤딩 안 앞쪽 '#'들을 "선택 후 삭제" → 빈 헤딩 안에 캐럿이 유지됨
  const r2 = sel.getRangeAt(0);
  const n2 = r2.startContainer;
  if (n2.nodeType === 3 && /^#{1,3}$/.test(n2.textContent.slice(0, r2.startOffset))) {
    const del = document.createRange();
    del.setStart(n2, 0);
    del.setEnd(n2, r2.startOffset);
    sel.removeAllRanges(); sel.addRange(del);
    document.execCommand('delete');
  }
  return true;
}

// 줄 맨 앞 '---'(하이픈 3개)만 있는 줄 → 구분선(<hr>)으로. (마크다운식)
function applyMarkdownRule() {
  const sel = window.getSelection();
  if (!sel.rangeCount || !sel.isCollapsed) return false;
  const range = sel.getRangeAt(0);
  const node = range.startContainer;
  if (node.nodeType !== 3) return false;
  if (node.textContent.slice(0, range.startOffset) !== '---') return false; // 캐럿 앞이 정확히 '---' 뿐
  for (let p = node.previousSibling; p; p = p.previousSibling) {
    if ((p.textContent || '').length) return false;      // 줄(블록) 맨 앞이어야 함
  }
  if (node.parentNode && node.parentNode.closest && node.parentNode.closest('pre, table')) return false; // 코드블록·표 안 제외
  // '---' 텍스트를 지우고 그 자리에 <hr> + 새 문단
  node.textContent = node.textContent.slice(range.startOffset);
  const r = document.createRange(); r.setStart(node, 0); r.collapse(true);
  sel.removeAllRanges(); sel.addRange(r);
  document.execCommand('insertHTML', false, '<hr><p><br></p>');
  return true;
}

// 줄 맨 앞 백틱 3개(```) 뒤에 Enter → 그 줄을 코드블록(<pre>)으로. (마크다운식)
function applyCodeFence() {
  const sel = window.getSelection();
  if (!sel.rangeCount || !sel.isCollapsed) return false;
  const range = sel.getRangeAt(0);
  const node = range.startContainer;
  if (node.nodeType !== 3) return false;
  if (node.textContent.slice(0, range.startOffset) !== '```') return false; // 줄 앞 ``` 뿐
  for (let p = node.previousSibling; p; p = p.previousSibling) {
    if ((p.textContent || '').length) return false;
  }
  if (node.parentNode && node.parentNode.closest && node.parentNode.closest('pre')) return false; // 이미 코드블록
  document.execCommand('formatBlock', false, '<pre>');
  const r2 = sel.getRangeAt(0);
  const n2 = r2.startContainer;
  if (n2.nodeType === 3 && n2.textContent.slice(0, r2.startOffset) === '```') {
    const del = document.createRange();
    del.setStart(n2, 0);
    del.setEnd(n2, r2.startOffset);
    sel.removeAllRanges(); sel.addRange(del);
    document.execCommand('delete');
  }
  return true;
}

// 코드블록(<pre>) 안에서 Enter: 보통은 줄바꿈, 빈 줄에서 Enter면 블록 밖으로 탈출
function handleEnterInPre() {
  const sel = window.getSelection();
  if (!sel.rangeCount || !sel.isCollapsed) return false;
  const range = sel.getRangeAt(0);
  const el = range.startContainer.nodeType === 1 ? range.startContainer : range.startContainer.parentNode;
  const pre = el && el.closest ? el.closest('pre') : null;
  if (!pre || !$('edNote').contains(pre)) return false;
  // 현재 줄(캐럿 앞/뒤)이 모두 비었으면 → 빈 줄 → 탈출
  const bR = document.createRange(); bR.selectNodeContents(pre); bR.setEnd(range.startContainer, range.startOffset);
  const aR = document.createRange(); aR.selectNodeContents(pre); aR.setStart(range.endContainer, range.endOffset);
  const lineBefore = bR.toString().split('\n').pop();
  const lineAfter = aR.toString().split('\n')[0];
  if (lineBefore === '' && lineAfter === '') {
    const code = pre.textContent.replace(/\n+$/, '');   // 끝의 빈 줄들 정리
    const p = document.createElement('p');
    p.appendChild(document.createElement('br'));
    if (code === '') pre.replaceWith(p);                // 빈 코드블록이면 없앰
    else { pre.textContent = code; pre.after(p); }
    const r = document.createRange(); r.setStart(p, 0); r.collapse(true);
    sel.removeAllRanges(); sel.addRange(r);
    return true;
  }
  document.execCommand('insertLineBreak');              // 코드블록 내 줄바꿈(리터럴 \n, 캐럿 정확)
  return true;
}

// 코드블록 밖으로 나가는 문단 확보 (없으면 만들고) 캐럿 이동. dir: 'after' | 'before'
function escapePre(pre, dir) {
  let target = dir === 'after' ? pre.nextElementSibling : pre.previousElementSibling;
  const isBlock = el => el && /^(P|DIV|H1|H2|H3|UL|OL|HR|TABLE|PRE|BLOCKQUOTE)$/.test(el.tagName);
  if (!isBlock(target)) {
    target = document.createElement('p');
    target.appendChild(document.createElement('br'));
    if (dir === 'after') pre.after(target); else pre.before(target);
  }
  const sel = window.getSelection();
  const r = document.createRange();
  r.selectNodeContents(target);
  r.collapse(dir === 'after');          // 뒤 문단이면 시작, 앞 문단이면 끝
  sel.removeAllRanges(); sel.addRange(r);
}

// 코드블록 안에서 ↓/↑ 로 밖으로 탈출 (IME·빈줄 판정과 무관하게 항상 동작)
function handleArrowInPre(key) {
  const sel = window.getSelection();
  if (!sel.rangeCount || !sel.isCollapsed) return false;
  const range = sel.getRangeAt(0);
  const el = range.startContainer.nodeType === 1 ? range.startContainer : range.startContainer.parentNode;
  const pre = el && el.closest ? el.closest('pre') : null;
  if (!pre || !$('edNote').contains(pre)) return false;
  if (key === 'ArrowDown') {
    // 캐럿 뒤(같은 pre 안)에 개행이 없으면 = 마지막 줄 → 아래로 탈출
    const aR = document.createRange(); aR.selectNodeContents(pre); aR.setStart(range.endContainer, range.endOffset);
    if (aR.toString().indexOf('\n') === -1) { escapePre(pre, 'after'); return true; }
  } else if (key === 'ArrowUp') {
    const bR = document.createRange(); bR.selectNodeContents(pre); bR.setEnd(range.startContainer, range.startOffset);
    if (bR.toString().indexOf('\n') === -1) { escapePre(pre, 'before'); return true; }
  }
  return false;
}

// Shift+Tab: 캐럿 앞 들여쓰기 한 단위(탭 또는 공백/nbsp) 제거
function outdentAtCaret() {
  const sel = window.getSelection();
  if (!sel.rangeCount || !sel.isCollapsed) return;
  const range = sel.getRangeAt(0);
  let node = range.startContainer, off = range.startOffset;
  if (node.nodeType === 1) {          // 캐럿이 요소 경계면 앞쪽 텍스트노드로
    const prev = node.childNodes[off - 1];
    if (!prev || prev.nodeType !== 3) return;
    node = prev; off = node.textContent.length;
  }
  if (node.nodeType !== 3) return;
  const before = node.textContent.slice(0, off);
  let rm = 0;
  if (before.endsWith('\t')) rm = 1;
  else { const m = before.match(/[  ]{1,4}$/); if (m) rm = m[0].length; }
  if (!rm) return;
  node.textContent = node.textContent.slice(0, off - rm) + node.textContent.slice(off);
  const r = document.createRange(); r.setStart(node, off - rm); r.collapse(true);
  sel.removeAllRanges(); sel.addRange(r);
}

// contenteditable가 비었으면(잔여 <br> 포함) placeholder가 다시 뜨도록 완전히 비움
function normalizeEmptyNote() {
  const n = $('edNote');
  if (n.querySelector('img, table, hr')) return;
  if (n.textContent.trim() === '') n.innerHTML = '';
}

const saveNote = debounce(() => {
  if (composing) return; // 한글 조합 중엔 DOM을 건드리지 않는다 (compositionend에서 다시 저장)
  const t = data.todos.find(x => x.id === selectedId);
  if (!t || !t.noteLoaded) return;
  normalizeEmptyNote();
  const html = $('edNote').innerHTML;
  if (html === t.note) return;
  const hadNote = !!t.hasNote;
  // 노트 파일 + index.json 저장 (이미지는 파일로 분리)
  saveNoteBody(t.id).then(() => {
    if (hadNote !== !!t.hasNote) renderList(); // 📄 표시 변화 때만 목록 갱신
  });
}, 600);

const saveTitle = debounce(() => {
  const t = data.todos.find(x => x.id === selectedId);
  if (!t) return;
  t.title = $('edTitle').value.trim().slice(0, 300);
  t.updated = new Date().toISOString();
  persist();
  renderList();
}, 350);

function flushPendingEdits() {
  saveNote.flush();
  saveTitle.flush();
  if (saveIndexQueued.flush) saveIndexQueued.flush();
}

/* ---------- 링크 (할일 · 문서/웹) ---------- */

let linkRange = null; // 링크 모달 열 때의 캐럿 위치 저장

function openLinkDialog() {
  const sel = window.getSelection();
  linkRange = (sel.rangeCount && $('edNote').contains(sel.anchorNode))
    ? sel.getRangeAt(0).cloneRange() : null;
  const selText = sel && !sel.isCollapsed ? sel.toString() : '';

  const others = data.todos.filter(t => t.id !== selectedId);
  $('linkTodo').innerHTML = others.length
    ? others.map(t => `<option value="${t.id}">${escapeText(t.title || '(제목 없음)')}</option>`).join('')
    : '<option value="">(연결할 다른 할 일이 없어요)</option>';
  $('linkUrl').value = '';
  $('linkText').value = selText;
  document.querySelector('input[name=linkMode][value=todo]').checked = others.length > 0;
  document.querySelector('input[name=linkMode][value=url]').checked = others.length === 0;
  updateLinkMode();
  $('linkModal').hidden = false;
  (others.length ? $('linkTodo') : $('linkUrl')).focus();
}

function updateLinkMode() {
  const mode = document.querySelector('input[name=linkMode]:checked').value;
  $('linkTodoWrap').hidden = mode !== 'todo';
  $('linkUrlWrap').hidden = mode !== 'url';
}

// 입력 경로를 열 수 있는 URL로 정규화 (UNC·윈도우 경로 지원)
function normalizeLinkUrl(u) {
  u = u.trim();
  if (/^\\\\/.test(u)) return 'file:' + u.replace(/\\/g, '/');        // \\서버\공유 → file://서버/공유
  if (/^[a-zA-Z]:[\\/]/.test(u)) return 'file:///' + u.replace(/\\/g, '/'); // C:\... → file:///C:/...
  if (/^(https?|file|mailto):/i.test(u)) return u;
  if (/^www\./i.test(u)) return 'http://' + u;
  return u;
}

function insertLink() {
  const mode = document.querySelector('input[name=linkMode]:checked').value;
  let html;
  if (mode === 'todo') {
    const id = $('linkTodo').value;
    const t = data.todos.find(x => x.id === id);
    if (!t) { toast('연결할 할 일을 선택하세요', true); return; }
    html = `<a data-todo="${escapeAttr(id)}">${escapeText(t.title || '(제목 없음)')}</a>`;
  } else {
    const raw = $('linkUrl').value.trim();
    if (!raw) { toast('주소나 파일 경로를 입력하세요', true); return; }
    const url = normalizeLinkUrl(raw);
    const text = $('linkText').value.trim() || raw;
    html = `<a href="${escapeAttr(url)}">${escapeText(text)}</a>`;
  }
  $('linkModal').hidden = true;
  $('edNote').focus();
  if (linkRange) {
    const s = window.getSelection();
    s.removeAllRanges();
    s.addRange(linkRange);
  }
  // 링크 뒤에 공백을 넣어 이어지는 입력이 링크 안으로 들어가지 않게
  document.execCommand('insertHTML', false, sanitizeHTML(html) + ' ');
  saveNote();
}

function openExternal(href) {
  try {
    const w = window.open(href, '_blank');
    if (!w) toast('링크를 열지 못했어요 (팝업 차단?): ' + href, true);
  } catch (e) {
    toast('링크를 열지 못했어요: ' + href, true);
  }
}

// HTML+plain 두 형식으로 클립보드에 복사 (붙여넣기 위치에 맞게 브라우저가 선택)
async function copyRich(html, plain) {
  try {
    if (navigator.clipboard && window.ClipboardItem) {
      await navigator.clipboard.write([new ClipboardItem({
        'text/html': new Blob([html], { type: 'text/html' }),
        'text/plain': new Blob([plain], { type: 'text/plain' }),
      })]);
      return true;
    }
  } catch (e) { /* 아래 폴백 */ }
  try {
    const tmp = document.createElement('div');
    tmp.setAttribute('contenteditable', 'true');
    tmp.style.cssText = 'position:fixed;left:-9999px;top:0;opacity:0';
    tmp.innerHTML = html;
    document.body.appendChild(tmp);
    const sel = window.getSelection();
    const saved = sel.rangeCount ? sel.getRangeAt(0).cloneRange() : null;
    const r = document.createRange();
    r.selectNodeContents(tmp);
    sel.removeAllRanges();
    sel.addRange(r);
    const ok = document.execCommand('copy');
    sel.removeAllRanges();
    if (saved) sel.addRange(saved);
    tmp.remove();
    return ok;
  } catch (e) { return false; }
}

// 현재 할 일로 연결되는 링크를 복사
async function copyLinkFor(id) {
  const t = data.todos.find(x => x.id === id);
  if (!t) return;
  const title = t.title || '(제목 없음)';
  const html = `<a data-todo="${escapeAttr(t.id)}">${escapeText(title)}</a>`;
  const ok = await copyRich(html, title);
  toast(ok ? '링크 복사됨 — 다른 메모에 붙여넣으면 이 할 일로 연결돼요' : '복사하지 못했어요', !ok);
}
function copyCurrentLink() { return copyLinkFor(selectedId); }

/* ---------- 이미지 ---------- */

const IMG_MAX = 1600;       // 최대 변 (px) — WebP라 커도 용량 작음, 글자 선명하게
const IMG_DIRECT = 200 * 1024; // 이 크기 이하면 변환 없이 그대로 내장
// GIF/WebP/SVG는 캔버스 변환 시 애니메이션·투명도·벡터가 깨지므로 원본 그대로 내장
const KEEP_ORIGINAL = /^image\/(gif|webp|svg\+xml)$/i;
const IMG_HARD_MAX = 12 * 1024 * 1024;

// WebP 인코딩 지원 여부 (Chrome/Edge는 지원 — 캡처 PNG를 WebP로 크게 압축)
let _webpOk = null;
function webpSupported() {
  if (_webpOk === null) {
    try { const c = document.createElement('canvas'); c.width = c.height = 1; _webpOk = c.toDataURL('image/webp').indexOf('data:image/webp') === 0; }
    catch (e) { _webpOk = false; }
  }
  return _webpOk;
}

function insertImageFile(file) {
  if (!file || !file.type.startsWith('image/')) return;
  if (file.size > IMG_HARD_MAX) { toast('이미지가 너무 큽니다 (6MB 초과)', true); return; }
  if (file.size <= IMG_DIRECT || KEEP_ORIGINAL.test(file.type)) {
    const r = new FileReader();
    r.onload = () => insertImageData(r.result);
    r.onerror = () => toast('이미지를 읽지 못했습니다', true);
    r.readAsDataURL(file);
    return;
  }
  // 큰 png/jpeg는 축소해서 내장 (JSON 비대 방지)
  const img = new Image();
  const url = URL.createObjectURL(file);
  img.onload = () => {
    const scale = Math.min(1, IMG_MAX / Math.max(img.width, img.height));
    const c = document.createElement('canvas');
    c.width = Math.round(img.width * scale);
    c.height = Math.round(img.height * scale);
    const ctx = c.getContext('2d');
    // PNG 투명 배경이 검게 되지 않도록 WebP/JPEG 변환 전 흰 배경 (스크린샷은 대개 불투명)
    if (!webpSupported() && file.type === 'image/png') { ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, c.width, c.height); }
    ctx.drawImage(img, 0, 0, c.width, c.height);
    // 캡처(PNG 포함)를 WebP로 크게 압축 (미지원 브라우저만 JPEG)
    const dataUrl = webpSupported() ? c.toDataURL('image/webp', 0.85) : c.toDataURL('image/jpeg', 0.85);
    URL.revokeObjectURL(url);
    insertImageData(dataUrl);
  };
  img.onerror = () => { URL.revokeObjectURL(url); toast('이미지를 읽지 못했습니다', true); };
  img.src = url;
}

// 비동기 디코드가 끝났을 때 선택이 바뀌었으면, 처음 대상 메모에 안전하게 덧붙인다
function insertImageData(dataUrl) {
  const targetId = imgTargetId;
  if (targetId && targetId === selectedId && document.activeElement === $('edNote')) {
    insertHTMLAtCaret(`<img src="${dataUrl}">`);
  } else if (targetId) {
    const t = data.todos.find(x => x.id === targetId);
    if (!t) { toast('이미지를 넣을 항목을 찾지 못했습니다', true); return; }
    if (!t.noteLoaded) { toast('이미지를 넣지 못했습니다 — 항목을 다시 열어 주세요', true); return; }
    const html = (t.note || '') + `<img src="${dataUrl}">`;
    // 노트 본문 파일까지 저장 (메타만 저장하면 이미지가 유실됨)
    writeNoteBody(t, html).then(() => {
      if (targetId === selectedId) $('edNote').innerHTML = sanitizeHTML(t.note);
      else toast('이미지가 원래 항목에 추가되었습니다');
      renderList();
    });
  }
}

function insertHTMLAtCaret(html) {
  $('edNote').focus();
  document.execCommand('insertHTML', false, sanitizeHTML(html));
  saveNote();
}

// 선택 영역에 글자 크기(fontSize 1~7)·색상(foreColor) 적용 — <font>로 저장(sanitize 허용)
function applySelFormat(cmd, val) {
  const ed = $('edNote');
  const sel = window.getSelection();
  if (!sel.rangeCount || sel.isCollapsed || !ed.contains(sel.anchorNode)) return;
  ed.focus();
  try { document.execCommand('styleWithCSS', false, false); } catch (e) {}
  document.execCommand(cmd, false, val);
  saveNote();
  updateSelBar();
}

// 드래그 선택 시 뜨는 서식 툴바 위치/표시 갱신
function updateSelBar() {
  const bar = $('selBar'), ed = $('edNote');
  const sel = window.getSelection();
  if ($('editorBody').hidden || !sel.rangeCount || sel.isCollapsed ||
      !ed.contains(sel.anchorNode) || !ed.contains(sel.focusNode)) {
    bar.hidden = true; return;
  }
  const rect = sel.getRangeAt(0).getBoundingClientRect();
  if (!rect.width && !rect.height) { bar.hidden = true; return; }
  bar.hidden = false;
  const bw = bar.offsetWidth, bh = bar.offsetHeight;
  let top = rect.top - bh - 8;
  if (top < 6) top = rect.bottom + 8;
  let left = rect.left + rect.width / 2 - bw / 2;
  left = Math.max(6, Math.min(left, window.innerWidth - bw - 6));
  bar.style.top = top + 'px';
  bar.style.left = left + 'px';
}

// 붙여넣은 HTML을 라이브 에디터에 넣기 전 방어:
// sanitize(외부 img 제거) 후 resolveImages로 images/ 상대참조를 blob으로 치환(파일 없으면 제거).
// resolveImages는 비활성 DOMParser를 쓰고 FSA로 로컬 파일만 읽으므로 서버 GET을 내지 않는다.
// → bare한 images/ 참조가 그대로 삽입돼 브라우저가 서버로 GET(404)하는 것을 막는다.
async function insertPastedHTML(html) {
  const targetId = selectedId;
  let safe;
  try { safe = await resolveImages(sanitizeHTML(html)); }
  catch (e) { return; } // 실패 시 삽입 안 함(안전) — 어차피 서버 GET은 없음
  if (selectedId !== targetId || document.activeElement !== $('edNote')) return; // 붙여넣기 도중 이탈
  document.execCommand('insertHTML', false, safe);
  saveNote();
}

/* ---------- 표 ---------- */

function insertTable() {
  const cell = '<td><br></td>'.repeat(3);
  const head = '<th><br></th>'.repeat(3);
  insertHTMLAtCaret(
    `<table><tbody><tr>${head}</tr><tr>${cell}</tr><tr>${cell}</tr></tbody></table><p><br></p>`);
}

function currentCell() {
  const sel = window.getSelection();
  if (!sel.rangeCount) return null;
  let node = sel.anchorNode;
  if (node && node.nodeType === Node.TEXT_NODE) node = node.parentElement;
  if (!node || !$('edNote').contains(node)) return null;
  return node.closest('td, th');
}

// 표를 그리드로 매핑 — colspan/rowspan을 반영해 각 (행,열) 슬롯이 어느 셀인지 기록
function buildGrid(table) {
  const grid = [];
  Array.from(table.rows).forEach((tr, r) => {
    if (!grid[r]) grid[r] = [];
    let c = 0;
    for (const cell of tr.cells) {
      while (grid[r][c]) c++; // 위쪽 rowspan이 차지한 칸 건너뛰기
      const cs = cell.colSpan || 1, rs = cell.rowSpan || 1;
      for (let dr = 0; dr < rs; dr++) {
        if (!grid[r + dr]) grid[r + dr] = [];
        for (let dc = 0; dc < cs; dc++) grid[r + dr][c + dc] = cell;
      }
      c += cs;
    }
  });
  return grid;
}
const gridCols = grid => grid.reduce((m, row) => Math.max(m, row.length), 0);

function cellPos(table, cell) {
  const grid = buildGrid(table);
  for (let r = 0; r < grid.length; r++) {
    for (let c = 0; c < (grid[r] || []).length; c++) {
      if (grid[r][c] === cell) {
        return { grid, r, c, rs: cell.rowSpan || 1, cs: cell.colSpan || 1 };
      }
    }
  }
  return null;
}

// 셀 내용을 to로 옮겨 붙임 (둘 다 내용이 있으면 줄바꿈으로 구분)
function moveCellContent(from, to) {
  const fromEmpty = from.textContent.trim() === '' && !from.querySelector('img, table');
  const toEmpty = to.textContent.trim() === '' && !to.querySelector('img, table');
  if (fromEmpty) return;
  if (toEmpty) to.innerHTML = '';
  else to.appendChild(document.createElement('br'));
  while (from.firstChild) to.appendChild(from.firstChild);
}

// 표 r행의 그리드 열 c 위치에 빈 셀 삽입
function insertCellAt(table, r, c) {
  const grid = buildGrid(table);
  const tr = table.rows[r];
  if (!tr) return;
  let ref = null;
  for (let cc = c; cc < (grid[r] || []).length; cc++) {
    if (grid[r][cc] && grid[r][cc].parentElement === tr) { ref = grid[r][cc]; break; }
  }
  const td = document.createElement('td');
  td.innerHTML = '<br>';
  if (ref) tr.insertBefore(td, ref); else tr.appendChild(td);
}

function tableOp(op) {
  // 복사·병합은 드래그 선택으로 동작 (캐럿이 없어도 됨)
  if (op === 'copy') { copyTableSelection(); return; }
  if (op === 'merge') { mergeSelection(); clearCellSel(); hideTableBar(); saveNote(); return; }
  // 나머지는 현재 셀(캐럿) 또는 선택 앵커 기준
  const cell = currentCell() || cellSel[0] || null;
  if (!cell) return;
  const row = cell.closest('tr');
  const table = cell.closest('table');
  const pos = cellPos(table, cell);
  if (!pos) return;
  const cols = gridCols(pos.grid);

  if (op === 'rowAdd') {
    const nr = document.createElement('tr');
    for (let i = 0; i < cols; i++) nr.insertAdjacentHTML('beforeend', '<td><br></td>');
    row.after(nr);

  } else if (op === 'colAdd') {
    // 현재 셀 오른쪽에 한 열 추가 (병합 셀은 넓혀서 유지)
    const at = pos.c + pos.cs; // 새 열의 그리드 위치
    const seen = new Set();
    for (let r = 0; r < table.rows.length; r++) {
      const occ = pos.grid[r] && pos.grid[r][at - 1];      // at 왼쪽 칸을 차지한 셀
      const rightOcc = pos.grid[r] && pos.grid[r][at];
      if (occ && occ === rightOcc) {                        // 이 열 경계를 가로지르는 병합 셀 → 넓힘
        if (!seen.has(occ)) { occ.colSpan = (occ.colSpan || 1) + 1; seen.add(occ); }
      } else {
        insertCellAt(table, r, at);
      }
    }

  } else if (op === 'rowDel') {
    if (table.rows.length <= 1) { table.remove(); }
    else {
      // 이 행을 지나는 rowspan은 줄이고, 이 행에서 시작한 병합은 다음 행으로 내림
      for (let c = 0; c < cols; c++) {
        const occ = pos.grid[pos.r][c];
        if (!occ) continue;
        const op2 = cellPos(table, occ);
        if (op2.r < pos.r) { occ.rowSpan = (occ.rowSpan || 1) - 1; }
        else if (op2.rs > 1 && table.rows[pos.r + 1]) {
          // 다음 행 같은 위치에 남은 병합 잔여를 셀로 복원
          const rem = op2.rs - 1;
          const nc = document.createElement(occ.tagName.toLowerCase());
          nc.innerHTML = '<br>';
          if (op2.cs > 1) nc.colSpan = op2.cs;
          if (rem > 1) nc.rowSpan = rem;
          insertCellReplacing(table, pos.r + 1, c, nc);
          c += op2.cs - 1;
        }
      }
      row.remove();
    }

  } else if (op === 'colDel') {
    if (cols <= 1) { table.remove(); }
    else {
      const c = pos.c;
      const handled = new Set();
      for (let r = 0; r < table.rows.length; r++) {
        const occ = pos.grid[r] && pos.grid[r][c];
        if (!occ || handled.has(occ)) continue;
        handled.add(occ);
        if ((occ.colSpan || 1) > 1) occ.colSpan -= 1;   // 병합 셀은 폭만 줄임
        else if (occ.parentElement) occ.remove();        // 단일 셀은 제거
      }
    }

  } else if (op === 'merge') {
    mergeSelection();

  } else if (op === 'split') {
    if (pos.rs === 1 && pos.cs === 1) { toast('병합된 셀이 아니에요'); hideTableBar(); return; }
    cell.rowSpan = 1; cell.colSpan = 1;
    for (let dr = 0; dr < pos.rs; dr++) {
      for (let dc = 0; dc < pos.cs; dc++) {
        if (dr === 0 && dc === 0) continue;
        insertCellAt(table, pos.r + dr, pos.c + dc);
      }
    }

  } else if (op === 'tblDel') {
    table.remove();
  }
  clearCellSel();
  hideTableBar();
  saveNote();
}

/* ---- 셀 드래그 다중 선택 · 영역 병합 · 배경색 ---- */
let cellSel = [], cellAnchor = null, cellDragging = false;
const HL_CLASSES = ['hl-yellow', 'hl-green', 'hl-blue', 'hl-pink', 'hl-gray'];

function clearCellSel() {
  for (const c of cellSel) c.classList.remove('cell-sel');
  cellSel = []; cellAnchor = null;
}

// 두 셀의 그리드 바운딩 박스
function gridBox(table, cells) {
  let r0 = Infinity, r1 = -1, c0 = Infinity, c1 = -1;
  for (const cl of cells) {
    const p = cellPos(table, cl); if (!p) continue;
    r0 = Math.min(r0, p.r); c0 = Math.min(c0, p.c);
    r1 = Math.max(r1, p.r + p.rs - 1); c1 = Math.max(c1, p.c + p.cs - 1);
  }
  return { r0, r1, c0, c1 };
}

/* ---- 표 복사 (엑셀 붙여넣기용: text/html <table> + text/plain TSV) ---- */
// 셀 텍스트 (br·줄바꿈 → \n, nbsp → space)
function cellText(cell) {
  const clone = cell.cloneNode(true);
  clone.querySelectorAll('br').forEach(b => b.replaceWith('\n'));
  return clone.textContent.replace(/ /g, ' ').replace(/\n{2,}/g, '\n').trim();
}
// TSV 셀 이스케이프 (탭·개행·따옴표 있으면 큰따옴표로 감쌈 — 엑셀 규칙)
function escTsv(s) {
  if (/[\t\n"]/.test(s)) return '"' + s.replace(/"/g, '""') + '"';
  return s;
}
// 표의 직사각 영역(box)을 엑셀 친화 html + tsv 로. 병합(colspan/rowspan)은 영역 경계로 클램프.
function tableRegionClipboard(table, box) {
  const grid = buildGrid(table);
  const htmlDone = new Set(), tsvDone = new Set();
  let html = '<table border="1" style="border-collapse:collapse">';
  const tsvRows = [];
  for (let r = box.r0; r <= box.r1; r++) {
    html += '<tr>';
    const tsvCells = [];
    for (let c = box.c0; c <= box.c1; c++) {
      const cell = grid[r] && grid[r][c];
      if (!cell) { html += '<td></td>'; tsvCells.push(''); continue; }
      if (!htmlDone.has(cell)) {                 // 이 셀의 영역 내 첫 슬롯에서만 <td> 출력
        htmlDone.add(cell);
        const p = cellPos(table, cell);
        const cs = Math.min(p.c + p.cs - 1, box.c1) - c + 1;
        const rs = Math.min(p.r + p.rs - 1, box.r1) - r + 1;
        const span = (cs > 1 ? ` colspan="${cs}"` : '') + (rs > 1 ? ` rowspan="${rs}"` : '');
        const inner = escapeText(cellText(cell)).replace(/\n/g, '<br>');
        html += `<td${span} style="border:1px solid #ccc;padding:2px 6px">${inner}</td>`;
      }
      if (!tsvDone.has(cell)) { tsvDone.add(cell); tsvCells.push(escTsv(cellText(cell))); }
      else tsvCells.push('');                    // 병합으로 이어진 칸은 빈칸
    }
    html += '</tr>';
    tsvRows.push(tsvCells.join('\t'));
  }
  html += '</table>';
  return { html, tsv: tsvRows.join('\r\n') };
}
// 선택 영역(없으면 표 전체) 복사
function copyTableSelection() {
  let table, box;
  if (cellSel.length) {
    table = cellSel[0].closest('table');
    if (!table) return;
    box = gridBox(table, cellSel);
  } else {
    const cell = currentCell();
    if (!cell) { toast('표 안에서 사용하세요', true); return; }
    table = cell.closest('table');
    const g = buildGrid(table);
    box = { r0: 0, c0: 0, r1: g.length - 1, c1: gridCols(g) - 1 };
  }
  const { html, tsv } = tableRegionClipboard(table, box);
  copyRich(html, tsv).then(ok => toast(ok ? '표 복사됨 — 엑셀에 붙여넣기하세요' : '복사하지 못했어요', !ok));
}

function setRectSel(anchor, cur) {
  const table = anchor.closest('table');
  if (!table || cur.closest('table') !== table) return;
  const box = gridBox(table, [anchor, cur]);
  const grid = buildGrid(table);
  const set = new Set();
  for (let r = box.r0; r <= box.r1; r++)
    for (let c = box.c0; c <= box.c1; c++) { const cl = grid[r] && grid[r][c]; if (cl) set.add(cl); }
  for (const c of cellSel) c.classList.remove('cell-sel');
  cellSel = [...set];
  for (const c of cellSel) c.classList.add('cell-sel');
}

// 선택 영역(또는 현재 셀)에 배경색 적용
function applyHighlight(hl) {
  const cells = cellSel.length ? cellSel.slice() : (currentCell() ? [currentCell()] : []);
  if (!cells.length) return;
  for (const cl of cells) {
    cl.classList.remove(...HL_CLASSES);
    if (hl) cl.classList.add('hl-' + hl);
  }
  saveNote();
}

// 선택한 직사각형 영역 병합
function mergeSelection() {
  const cells = cellSel.length >= 2 ? cellSel.slice() : [];
  if (cells.length < 2) { toast('여러 셀을 드래그해서 선택한 뒤 병합하세요'); return; }
  const table = cells[0].closest('table');
  const box = gridBox(table, cells);
  const grid = buildGrid(table);
  const inBox = new Set();
  for (let r = box.r0; r <= box.r1; r++)
    for (let c = box.c0; c <= box.c1; c++) { const cl = grid[r] && grid[r][c]; if (cl) inBox.add(cl); }
  // 직사각형 검증: 모든 셀이 박스 안에 완전히 들어와야
  for (const cl of inBox) {
    const p = cellPos(table, cl);
    if (p.r < box.r0 || p.c < box.c0 || p.r + p.rs - 1 > box.r1 || p.c + p.cs - 1 > box.c1) {
      toast('직사각형 형태로 선택해 주세요'); return;
    }
  }
  let top = null, topP = null;
  for (const cl of inBox) {
    const p = cellPos(table, cl);
    if (!topP || p.r < topP.r || (p.r === topP.r && p.c < topP.c)) { top = cl; topP = p; }
  }
  for (const cl of inBox) if (cl !== top) moveCellContent(cl, top);
  for (const cl of inBox) if (cl !== top && cl.parentElement) cl.remove();
  top.colSpan = box.c1 - box.c0 + 1;
  top.rowSpan = box.r1 - box.r0 + 1;
}

// r행 그리드 열 c 위치에 특정 셀을 삽입 (rowDel 병합 복원용)
function insertCellReplacing(table, r, c, newCell) {
  const grid = buildGrid(table);
  const tr = table.rows[r];
  if (!tr) return;
  let ref = null;
  for (let cc = c; cc < (grid[r] || []).length; cc++) {
    if (grid[r][cc] && grid[r][cc].parentElement === tr) { ref = grid[r][cc]; break; }
  }
  if (ref) tr.insertBefore(newCell, ref); else tr.appendChild(newCell);
}

function updateTableBar() {
  const cell = currentCell() || (cellSel.length ? cellSel[0] : null);
  const bar = $('tableBar');
  if (!cell) { bar.hidden = true; return; }
  const table = cell.closest('table');
  if (!table) { bar.hidden = true; return; }
  const pane = $('editorPane').getBoundingClientRect();
  const rect = table.getBoundingClientRect();
  bar.hidden = false;
  bar.style.left = Math.max(8, rect.left - pane.left) + 'px';
  bar.style.top = Math.max(4, rect.top - pane.top - 34) + 'px';
}

function hideTableBar() { $('tableBar').hidden = true; }

/* ===================== 할일 · 그룹 조작 ===================== */

function addTodo(title) {
  const note = view.type === 'notes';
  const t = {
    id: uid(),
    title: title.trim().slice(0, 300),
    done: false,
    kind: note ? 'note' : undefined,
    groupId: view.type === 'group' ? view.groupId : null,
    date: note ? null
        : (view.type === 'today' || view.type === 'week' || view.type === 'month') ? todayKey()
        : view.type === 'date' ? view.date : null,
    pins: [],
    note: '', noteLoaded: true, hasNote: false,
    created: new Date().toISOString(),
    updated: new Date().toISOString(),
  };
  if (!t.title) return;
  flushPendingEdits(); // 편집 중이던 메모를 먼저 저장 (재렌더로 유실 방지)
  data.todos.push(t);
  persist();
  selectedId = t.id;
  renderAll();
}

function toggleDone(id) {
  flushPendingEdits(); // 다른 항목 편집 중 체크 시 편집 내용 보존
  const t = data.todos.find(x => x.id === id);
  if (!t || !isTodo(t)) return; // 자료·회의·휴가는 완료 개념 없음
  t.done = !t.done;
  t.completedAt = t.done ? todayKey() : null; // 완료한 날 기록 (완료 목록 기준)
  t.updated = new Date().toISOString();
  persist();
  renderAll();
}

function deleteTodo(id) {
  const t = data.todos.find(x => x.id === id);
  if (!t) return;
  confirmBox(`"${t.title || '(제목 없음)'}" ${isNote(t) ? '자료를' : isMeeting(t) ? '회의를' : '할 일을'} 삭제할까요?\n메모 내용도 함께 삭제됩니다.`, () => {
    const hadNote = t.hasNote;
    data.todos = data.todos.filter(x => x.id !== id);
    if (selectedId === id) selectedId = null;
    // 히스토리에서 삭제된 메모 제거 (navPos는 현재 위치 유지하도록 보정)
    const keptBefore = navHist.slice(0, navPos + 1).filter(x => x !== id).length;
    navHist = navHist.filter(x => x !== id);
    navPos = Math.min(keptBefore - 1, navHist.length - 1);
    searchCache.delete(id);
    deleteNoteFile(id, hadNote);
    persist();
    renderAll();
    toast('삭제되었습니다');
  }, '삭제');
}

function selectTodo(id, viaHistory) {
  if (selectedId === id) return;
  flushPendingEdits();
  selectedId = id;
  markVisited(id, viaHistory);
  renderAll();
}

// 메모 방문 기록: 뒤로/앞으로가 아닌 실제 이동이면 히스토리에 push
function markVisited(id, viaHistory) {
  if (!viaHistory && navHist[navPos] !== id) {
    navHist = navHist.slice(0, navPos + 1); // 앞으로 기록은 잘라내고
    navHist.push(id);
    navPos = navHist.length - 1;
  }
}

function navBack() {
  if (navPos <= 0) return;
  navPos--;
  selectTodo(navHist[navPos], true);
}
function navForward() {
  if (navPos >= navHist.length - 1) return;
  navPos++;
  selectTodo(navHist[navPos], true);
}

function renderNavButtons() {
  const b = $('navBack'), f = $('navFwd');
  if (b) b.disabled = navPos <= 0;
  if (f) f.disabled = navPos >= navHist.length - 1;
}

function addGroupInline() {
  const btn = $('btnAddGroup');
  const input = document.createElement('input');
  input.className = 'group-input';
  input.placeholder = '그룹 이름';
  input.maxLength = 40;
  btn.replaceWith(input);
  input.focus();
  const finish = save => {
    const name = input.value.trim();
    input.replaceWith(btn);
    if (save && name) {
      data.groups.push({
        id: uid(), name,
        color: GROUP_COLORS[data.groups.length % GROUP_COLORS.length],
      });
      persist();
      renderSidebar();
    }
  };
  input.addEventListener('keydown', e => {
    if (e.key === 'Enter') finish(true);
    if (e.key === 'Escape') finish(false);
  });
  input.addEventListener('blur', () => finish(true));
}

// 그룹 이름 인라인 편집 — 그룹 버튼을 입력창으로 치환(중첩 버튼 회피)
function renameGroupInline(item) {
  const id = item.dataset.group;
  const g = groupOf(id);
  if (!g) return;
  const input = document.createElement('input');
  input.className = 'group-input';
  input.maxLength = 40;
  input.value = g.name;
  item.replaceWith(input);
  input.focus();
  input.select();
  let done = false;
  const finish = save => {
    if (done) return;
    done = true;
    const name = input.value.trim().slice(0, 40);
    if (save && name && name !== g.name) {
      g.name = name;
      persist();
      afterGroupRename(id);
    } else {
      renderSidebar(); // 취소/무변경 → 원래 목록 복원
    }
  };
  input.addEventListener('keydown', e => {
    if (e.key === 'Enter') { e.preventDefault(); finish(true); }
    else if (e.key === 'Escape') { e.preventDefault(); finish(false); }
  });
  input.addEventListener('blur', () => finish(true));
}

// 그룹 이름이 쓰이는 모든 곳 갱신 (노트 본문은 건드리지 않음)
function afterGroupRename(id) {
  const g = groupOf(id);
  renderSidebar();                 // 사이드바 그룹 이름
  renderList();                    // 할일 행의 그룹 뱃지 + (그 그룹 보기 중이면) 헤더
  const sel = $('edGroup');        // 에디터 그룹 드롭다운 옵션 이름
  if (sel && g) {
    const opt = Array.from(sel.options).find(o => o.value === id);
    if (opt) opt.textContent = g.name;
  }
}

// 그룹 순서 재정렬 (드래그앤드롭): dragId를 targetId 앞/뒤로 이동
function reorderGroup(dragId, targetId, after) {
  const g = data.groups;
  const from = g.findIndex(x => x.id === dragId);
  if (from < 0 || dragId === targetId) return;
  const [moved] = g.splice(from, 1);
  let to = g.findIndex(x => x.id === targetId);
  if (to < 0) { g.splice(from, 0, moved); return; } // 대상 없음 → 원복
  g.splice(after ? to + 1 : to, 0, moved);
  persist();
  renderSidebar();
}

function deleteGroup(id) {
  const g = groupOf(id);
  if (!g) return;
  const n = data.todos.filter(t => t.groupId === id).length;
  confirmBox(
    `"${g.name}" 그룹을 삭제할까요?` + (n ? `\n포함된 할 일 ${n}개는 미분류로 이동합니다.` : ''),
    () => {
      flushPendingEdits();
      data.groups = data.groups.filter(x => x.id !== id);
      data.todos.forEach(t => { if (t.groupId === id) t.groupId = null; });
      if (view.type === 'group' && view.groupId === id) view = { type: 'today', groupId: null };
      persist();
      renderAll();
    }, '삭제');
}

/* ===================== 모달 · 토스트 ===================== */

let confirmAction = null;
let cancelAction = null;

function confirmBox(msg, onOk, okLabel, onCancel) {
  $('confirmMsg').textContent = msg;
  $('confirmOk').textContent = okLabel || '확인';
  confirmAction = onOk;
  cancelAction = onCancel || null;
  $('confirmModal').hidden = false;
  $('confirmOk').focus();
}

function toast(msg, isError) {
  const wrap = $('toastWrap');
  const el = document.createElement('div');
  el.className = 'toast' + (isError ? ' error' : '');
  el.textContent = msg;
  wrap.appendChild(el);
  setTimeout(() => el.classList.add('gone'), 2400);
  setTimeout(() => el.remove(), 3000);
}

/* ---------- 우클릭 컨텍스트 메뉴 ---------- */
let ctxTargetId = null;
function showCtxMenu(x, y, id) {
  ctxTargetId = id;
  const m = $('ctxMenu');
  m.hidden = false;
  const mw = m.offsetWidth, mh = m.offsetHeight;
  m.style.left = Math.min(x, window.innerWidth - mw - 6) + 'px';
  m.style.top = Math.min(y, window.innerHeight - mh - 6) + 'px';
}
function hideCtxMenu() { $('ctxMenu').hidden = true; ctxTargetId = null; }

/* ============ 사이드바 섹션 접기 ============ */

function applyNavCollapsed(sec, collapsed) {
  sec.classList.toggle('collapsed', collapsed);
  const btn = sec.querySelector('.sep-toggle');
  if (btn) btn.setAttribute('aria-expanded', String(!collapsed));
}

function loadNavCollapsed() {
  let saved = {};
  try { saved = JSON.parse(localStorage.getItem('navCollapsed') || '{}') || {}; } catch (e) {}
  document.querySelectorAll('.nav-section[data-section]').forEach(sec => {
    const k = sec.dataset.section;
    // 저장값 우선, 없으면 기본값(상태별 분류만 접힘)
    const collapsed = (k in saved) ? !!saved[k] : (k === 'status');
    applyNavCollapsed(sec, collapsed);
  });
}

function saveNavCollapsed() {
  const out = {};
  document.querySelectorAll('.nav-section[data-section]').forEach(sec => {
    out[sec.dataset.section] = sec.classList.contains('collapsed');
  });
  try { localStorage.setItem('navCollapsed', JSON.stringify(out)); } catch (e) {}
}

/* ===================== 이벤트 ===================== */

function bindEvents() {
  // 사이드바
  document.querySelectorAll('.nav-item[data-view]').forEach(el =>
    el.addEventListener('click', () => {
      flushPendingEdits();
      if (view.type === 'search') { $('searchInput').value = ''; search.q = ''; $('searchClear').hidden = true; prevView = null; }
      view = { type: el.dataset.view, groupId: null };
      if (view.type === 'week') view.anchor = mondayKeyOf(todayKey());   // 이번 주부터
      if (view.type === 'month') view.anchor = shiftMonth(todayKey(), 0); // 이번 달부터
      doneOpen = false;
      renderAll();
    }));

  $('groupList').addEventListener('click', e => {
    const editBtn = e.target.closest('.g-edit');
    const del = e.target.closest('.g-del');
    const item = e.target.closest('.nav-item[data-group]');
    if (!item) return;
    if (editBtn) { renameGroupInline(item); return; }
    if (del) { deleteGroup(item.dataset.group); return; }
    openGroup(item.dataset.group);
  });

  $('btnAddGroup').addEventListener('click', addGroupInline);

  // 그룹 드래그로 순서 조정
  let dragGroupId = null;
  const clearDropMarks = () => $('groupList').querySelectorAll('.drop-before, .drop-after')
    .forEach(el => el.classList.remove('drop-before', 'drop-after'));
  const endGroupDrag = () => {
    dragGroupId = null;
    $('groupList').querySelectorAll('.dragging').forEach(el => el.classList.remove('dragging'));
    clearDropMarks();
  };
  $('groupList').addEventListener('dragstart', e => {
    const item = e.target.closest('.nav-item[data-group]');
    if (!item) return;
    dragGroupId = item.dataset.group;
    if (e.dataTransfer) { e.dataTransfer.effectAllowed = 'move'; try { e.dataTransfer.setData('text/plain', dragGroupId); } catch (_) {} }
    item.classList.add('dragging');
  });
  $('groupList').addEventListener('dragover', e => {
    if (!dragGroupId) return;
    e.preventDefault();
    if (e.dataTransfer) e.dataTransfer.dropEffect = 'move';
    clearDropMarks();
    const item = e.target.closest('.nav-item[data-group]');
    if (!item || item.dataset.group === dragGroupId) return;
    const r = item.getBoundingClientRect();
    item.classList.add((e.clientY - r.top) > r.height / 2 ? 'drop-after' : 'drop-before');
  });
  $('groupList').addEventListener('drop', e => {
    if (!dragGroupId) return;
    e.preventDefault();
    const item = e.target.closest('.nav-item[data-group]');
    if (item && item.dataset.group !== dragGroupId) {
      const r = item.getBoundingClientRect();
      reorderGroup(dragGroupId, item.dataset.group, (e.clientY - r.top) > r.height / 2);
    }
    endGroupDrag();
  });
  $('groupList').addEventListener('dragend', endGroupDrag);

  // 섹션 헤더 클릭 → 접기/펼치기 (상태는 이 기기에만 저장)
  document.querySelectorAll('.nav-section .sep-toggle').forEach(btn =>
    btn.addEventListener('click', () => {
      const sec = btn.closest('.nav-section');
      applyNavCollapsed(sec, !sec.classList.contains('collapsed'));
      saveNavCollapsed();
    }));

  // 날짜 뷰 → 달력으로 돌아가기
  $('backToCal').addEventListener('click', () => { view = { type: 'calendar', groupId: null }; renderAll(); });

  // 가운데 패널 앞뒤 이동 (오늘=일, 주=주, 달=달) + 현재 기간 복귀
  $('periodPrev').addEventListener('click', () => navPeriod(-1));
  $('periodNext').addEventListener('click', () => navPeriod(1));
  $('periodToday').addEventListener('click', resetPeriod);

  // 달력에서 여러 날 드래그 선택 → 휴가 모달
  $('todoList').addEventListener('mousedown', e => {
    if (view.type !== 'calendar' || e.button !== 0) return;
    if (e.target.closest('.cal-chip, .cal-gbar, [data-add], [data-cal]')) return;
    const cell = e.target.closest('.cal-cell[data-day]');
    if (!cell) return;
    calSel = { start: cell.dataset.day, cur: cell.dataset.day, x: e.clientX, y: e.clientY, dragging: false };
  });
  document.addEventListener('mousemove', e => {
    if (!calSel) return;
    if (!calSel.dragging) {
      if (Math.abs(e.clientX - calSel.x) + Math.abs(e.clientY - calSel.y) < 5) return;
      calSel.dragging = true;
    }
    const el = document.elementFromPoint(e.clientX, e.clientY);
    const cell = el && el.closest ? el.closest('.cal-cell[data-day]') : null;
    if (cell) calSel.cur = cell.dataset.day;
    highlightCalRange(calSel.start, calSel.cur);
  });
  document.addEventListener('mouseup', () => {
    if (!calSel) return;
    const s = calSel; calSel = null;
    clearCalHighlight();
    if (s.dragging) {
      // 드래그 직후의 click만 무시 (멀티셀 드래그는 click이 안 나므로 rAF로 자동 해제)
      suppressCalClick = true;
      requestAnimationFrame(() => { suppressCalClick = false; });
      openVacationModal(calRangeDays(s.start, s.cur));
    }
  });
  $('vacApply').addEventListener('click', () => { applyVacation(vacDays, $('vacReason').value.trim(), false); closeVacationModal(); });
  $('vacRemove').addEventListener('click', () => { applyVacation(vacDays, '', true); closeVacationModal(); });
  $('vacCancel').addEventListener('click', closeVacationModal);
  $('vacModal').addEventListener('click', e => {
    if (e.target !== $('vacModal')) return;
    if (justOpenedVac) { justOpenedVac = false; return; }
    closeVacationModal();
  });
  $('vacReason').addEventListener('keydown', e => {
    if (e.key === 'Enter') { e.preventDefault(); $('vacApply').click(); }
    else if (e.key === 'Escape') closeVacationModal();
  });

  // 뒤로/앞으로 (에디터 상단 버튼)
  $('navBack').addEventListener('click', navBack);
  $('navFwd').addEventListener('click', navForward);
  // Alt+←/→ 로도 이동 (갈 곳이 있을 때만 기본 동작 가로챔)
  document.addEventListener('keydown', e => {
    if (!e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
    if (e.key === 'ArrowLeft' && navPos > 0) { e.preventDefault(); navBack(); }
    else if (e.key === 'ArrowRight' && navPos < navHist.length - 1) { e.preventDefault(); navForward(); }
  });

  // 상단 제목 클릭 → 이름 설정
  $('brandTitle').addEventListener('click', editBrandName);

  // 리스트/에디터 크기 조절 (핸들 드래그) — 폭은 이 기기에만 저장
  try { const w = localStorage.getItem('editorW'); if (w) document.documentElement.style.setProperty('--editor-w', w); } catch (e) {}
  let resizing = false;
  $('paneResizer').addEventListener('pointerdown', e => {
    resizing = true;
    document.body.classList.add('resizing');
    $('paneResizer').setPointerCapture(e.pointerId);
  });
  $('paneResizer').addEventListener('pointermove', e => {
    if (!resizing) return;
    const w = Math.max(360, Math.min(window.innerWidth - 560, window.innerWidth - e.clientX));
    document.documentElement.style.setProperty('--editor-w', w + 'px');
  });
  $('paneResizer').addEventListener('pointerup', e => {
    if (!resizing) return;
    resizing = false;
    document.body.classList.remove('resizing');
    try { localStorage.setItem('editorW', getComputedStyle(document.documentElement).getPropertyValue('--editor-w').trim()); } catch (e2) {}
    updateTableBar();
  });

  // 명시적 저장 버튼 + Ctrl/Cmd+S
  $('btnSave').addEventListener('click', saveNow);
  document.addEventListener('keydown', e => {
    if ((e.ctrlKey || e.metaKey) && (e.key === 's' || e.key === 'S')) { e.preventDefault(); saveNow(); }
  });

  // 우클릭 컨텍스트 메뉴 (할일 행·달력칩·검색결과). 에디터 안은 네이티브 메뉴(붙여넣기) 유지
  document.addEventListener('contextmenu', e => {
    if (e.target.closest('#editorBody')) { hideCtxMenu(); return; }
    const el = e.target.closest('.todo-row[data-id], .cal-chip[data-id]');
    const id = el && el.dataset.id;
    if (!id) { hideCtxMenu(); return; }
    e.preventDefault();
    showCtxMenu(e.clientX, e.clientY, id);
  });
  $('ctxMenu').addEventListener('click', e => {
    const btn = e.target.closest('button[data-act]');
    if (!btn) return;
    const id = ctxTargetId;
    hideCtxMenu();
    if (btn.dataset.act === 'copyLink') copyLinkFor(id);
    else if (btn.dataset.act === 'delete') deleteTodo(id);
  });
  document.addEventListener('pointerdown', e => {
    if (!$('ctxMenu').hidden && !e.target.closest('#ctxMenu')) hideCtxMenu();
  });
  window.addEventListener('blur', hideCtxMenu);
  document.addEventListener('keydown', e => { if (e.key === 'Escape') hideCtxMenu(); });
  document.addEventListener('scroll', hideCtxMenu, true);

  // 빠른 추가
  $('quickInput').addEventListener('keydown', e => {
    if (e.key === 'Enter' && !e.isComposing) {
      addTodo(e.target.value);
      e.target.value = '';
    }
  });

  // 리스트
  $('todoList').addEventListener('click', e => {
    // 검색 뷰 상호작용
    if (view.type === 'search') {
      if (e.target.closest('#searchMore')) { search.page++; renderSearch(); return; }
      const row = e.target.closest('.todo-row');
      if (!row) return;
      if (e.target.closest('.todo-check')) { toggleDone(row.dataset.id); return; }
      selectTodo(row.dataset.id);
      highlightInNote(); // 본문 매칭 위치로 스크롤·강조
      return;
    }
    // 달력 뷰 상호작용
    if (view.type === 'calendar') {
      if (suppressCalClick) { suppressCalClick = false; return; } // 드래그 직후 클릭 무시
      const nav = e.target.closest('[data-cal]');
      if (nav) {
        const a = nav.dataset.cal;
        if (a === 'prev') moveCalMonth(-1);
        else if (a === 'next') moveCalMonth(1);
        else { calY = new Date().getFullYear(); calM = new Date().getMonth(); renderCalendar(); }
        return;
      }
      const add = e.target.closest('[data-add]');
      if (add) { addTodoOnDate(add.dataset.add); return; } // ＋ 버튼 → 그 날 추가
      const gbar = e.target.closest('.cal-gbar');
      if (gbar) { openGroup(gbar.dataset.group); return; } // 그룹 막대 → 그 그룹(할 일 모음)으로
      const chip = e.target.closest('.cal-chip');
      if (chip) { selectTodo(chip.dataset.id); return; }
      const cell = e.target.closest('.cal-cell:not(.empty)');
      if (cell && cell.dataset.day) { openDate(cell.dataset.day); return; } // 셀 클릭 → 그 날짜 목록으로 이동
      return;
    }
    const gpAuto = e.target.closest('.gsum-auto');
    if (gpAuto && view.type === 'group') { setGroupPeriod(view.groupId, 'auto'); return; }
    const row = e.target.closest('.todo-row');
    if (!row) return;
    if (e.target.closest('.row-pin')) { togglePin(row.dataset.id); return; }
    if (e.target.closest('.row-hide')) { toggleHidden(row.dataset.id); return; }
    if (e.target.closest('.todo-check')) { toggleDone(row.dataset.id); return; }
    if (e.target.closest('.row-del')) { deleteTodo(row.dataset.id); return; }
    selectTodo(row.dataset.id);
  });
  // 키보드: Enter=열기, Space=완료 토글
  $('todoList').addEventListener('keydown', e => {
    const row = e.target.closest('.todo-row');
    if (!row) return;
    if (e.key === 'Enter') {
      e.preventDefault(); selectTodo(row.dataset.id);
      if (view.type === 'search') highlightInNote();
    } else if (e.key === ' ') { e.preventDefault(); toggleDone(row.dataset.id); }
  });

  // 검색 결과 필터(그룹/완료) — 위임
  $('todoList').addEventListener('change', e => {
    if (e.target.dataset && e.target.dataset.gp && view.type === 'group') { setGroupPeriod(view.groupId, e.target.dataset.gp, e.target.value); return; }
    if (e.target.id === 'sfGroup') { search.group = e.target.value; rerunSearch(); }
    else if (e.target.id === 'sfDone') { search.includeDone = e.target.checked; rerunSearch(); }
  });

  // 검색바
  $('searchInput').addEventListener('input', e => {
    search.q = e.target.value;
    $('searchClear').hidden = !search.q;
    if (search.q.trim()) { enterSearch(); doSearch(); }
    else if (view.type === 'search') { renderSearch(); } // 빈 검색어: 안내만
  });
  $('searchInput').addEventListener('keydown', e => {
    if (e.key === 'Escape') { e.preventDefault(); exitSearch(); $('searchInput').blur(); }
  });
  $('searchScope').addEventListener('change', e => {
    search.scope = e.target.value;
    if (view.type === 'search') rerunSearch();
  });
  $('searchClear').addEventListener('click', () => { exitSearch(); $('searchInput').focus(); });
  document.addEventListener('keydown', e => {
    if ((e.ctrlKey || e.metaKey) && e.key === 'f') { e.preventDefault(); $('searchInput').focus(); $('searchInput').select(); }
  });

  // 에디터 메타
  $('edDone').addEventListener('change', () => {
    const t = data.todos.find(x => x.id === selectedId);
    if (!t) return;
    t.done = $('edDone').checked;
    if (isTodo(t)) t.completedAt = t.done ? todayKey() : null;
    t.updated = new Date().toISOString();
    persist();
    renderSidebar();
    renderList();
  });
  $('edTitle').addEventListener('input', () => { dirty = true; saveTitle(); });
  $('edDate').addEventListener('change', () => {
    const t = data.todos.find(x => x.id === selectedId);
    if (!t) return;
    t.date = validDateKey($('edDate').value) ? $('edDate').value : null;
    t.updated = new Date().toISOString();
    persist();
    renderSidebar();
    renderList();
  });
  $('edTime').addEventListener('change', () => {
    const t = data.todos.find(x => x.id === selectedId);
    if (!t) return;
    t.time = $('edTime').value || '';   // HH:MM
    t.updated = new Date().toISOString();
    persist();
    renderList();
  });
  $('edGroup').addEventListener('change', () => {
    const t = data.todos.find(x => x.id === selectedId);
    if (!t) return;
    t.groupId = $('edGroup').value || null;
    t.updated = new Date().toISOString();
    persist();
    renderSidebar();
    renderList();
  });
  $('edDelete').addEventListener('click', () => deleteTodo(selectedId));
  $('edCopyLink').addEventListener('click', copyCurrentLink);

  // 툴바
  $('edToolbar').addEventListener('click', e => {
    const btn = e.target.closest('button[data-cmd]');
    if (!btn) return;
    const cmd = btn.dataset.cmd;
    if (cmd === 'link') { openLinkDialog(); return; } // 선택 영역을 잃지 않도록 focus 전에
    $('edNote').focus();
    if (cmd === 'table') insertTable();
    else if (cmd === 'image') $('imgFile').click();
    else if (cmd === 'h') {
      const block = document.queryCommandValue('formatBlock');
      document.execCommand('formatBlock', false, /h3/i.test(block) ? '<p>' : '<h3>');
      saveNote();
    } else {
      document.execCommand(cmd, false, null);
      saveNote();
    }
  });

  $('imgFile').addEventListener('change', e => {
    imgTargetId = selectedId;
    for (const f of e.target.files) insertImageFile(f);
    e.target.value = '';
  });

  // 에디터 본문
  const note = $('edNote');
  // IME 조합(한글 등) 중엔 저장/DOM 정리를 미룬다 — 조합·백스페이스 삭제가 깨지는 것 방지
  note.addEventListener('compositionstart', () => { composing = true; });
  note.addEventListener('compositionend', () => { composing = false; dirty = true; clearCellSel(); saveNote(); });
  note.addEventListener('input', () => {
    dirty = true;
    if (composing) return;
    clearCellSel();
    saveNote();
  });
  note.addEventListener('blur', () => { if (dirty) flushPendingEdits(); });

  // 셀 드래그로 선택한 상태에서 Ctrl+C → 엑셀용 표(html) + 탭구분(tsv) 클립보드
  note.addEventListener('copy', e => {
    if (!cellSel.length) return;                 // 일반 텍스트 복사는 기본 동작
    const table = cellSel[0].closest('table');
    if (!table) return;
    const { html, tsv } = tableRegionClipboard(table, gridBox(table, cellSel));
    e.clipboardData.setData('text/html', html);
    e.clipboardData.setData('text/plain', tsv);
    e.preventDefault();
  });

  note.addEventListener('paste', e => {
    imgTargetId = selectedId;
    // 코드블록(<pre>) 안에 붙여넣기 → 서식 무시하고 평문만 (IntelliJ 등에서 중첩 코드영역 생기는 것 방지)
    const sel = window.getSelection();
    const anchorEl = sel.rangeCount ? (sel.anchorNode.nodeType === 1 ? sel.anchorNode : sel.anchorNode.parentNode) : null;
    const pre = anchorEl && anchorEl.closest ? anchorEl.closest('pre') : null;
    if (pre && note.contains(pre)) {
      e.preventDefault();
      const plain = e.clipboardData.getData('text/plain');
      if (plain && sel.rangeCount) {
        const range = sel.getRangeAt(0);
        range.deleteContents();
        const tn = document.createTextNode(plain);
        range.insertNode(tn);
        const r = document.createRange(); r.setStart(tn, tn.length); r.collapse(true);
        sel.removeAllRanges(); sel.addRange(r);
        saveNote();
      }
      return;
    }
    const html = e.clipboardData.getData('text/html');
    // 엑셀/HWP는 표 HTML과 셀 비트맵을 함께 넣음 → 표가 있으면 표를 우선
    if (html && /<table[\s>]/i.test(html)) {
      e.preventDefault();
      insertPastedHTML(html);
      return;
    }
    const items = Array.from(e.clipboardData.items || []);
    const imgs = items.filter(it => it.type.startsWith('image/'));
    if (imgs.length > 0) {
      e.preventDefault();
      imgs.forEach(it => insertImageFile(it.getAsFile()));
      return;
    }
    if (html) {
      e.preventDefault();
      insertPastedHTML(html);
    }
    // 일반 텍스트는 기본 동작
  });

  note.addEventListener('drop', e => {
    e.preventDefault(); // 어떤 파일이든 브라우저가 페이지를 벗어나지 않도록
    imgTargetId = selectedId;
    const files = Array.from(e.dataTransfer.files || []);
    const imgs = files.filter(f => f.type.startsWith('image/'));
    if (imgs.length > 0) imgs.forEach(insertImageFile);
    else if (files.length > 0) toast('이미지 파일만 첨부할 수 있어요', true);
  });
  note.addEventListener('dragover', e => {
    if (Array.from(e.dataTransfer.items || []).some(it => it.kind === 'file')) e.preventDefault();
  });

  // 이미지 클릭 선택 → Delete로 삭제
  note.addEventListener('click', e => {
    // 링크 클릭 → 할일 이동 / 문서·웹 열기 (편집하려면 Alt+클릭)
    const a = e.target.closest('a');
    if (a && note.contains(a) && !e.altKey) {
      const tid = a.dataset.todo;
      if (tid) {
        e.preventDefault();
        data.todos.some(x => x.id === tid) ? selectTodo(tid) : toast('삭제된 할 일이에요', true);
        return;
      }
      const href = a.getAttribute('href');
      if (href) { e.preventDefault(); openExternal(href); return; }
    }
    note.querySelectorAll('img.img-selected').forEach(i => i.classList.remove('img-selected'));
    if (e.target.tagName === 'IMG') {
      e.target.classList.add('img-selected');
      const r = document.createRange();
      r.selectNode(e.target);
      const sel = window.getSelection();
      sel.removeAllRanges();
      sel.addRange(r);
    }
  });
  note.addEventListener('keydown', e => {
    // 서식 단축키: Ctrl/⌘ + B(굵게)/I(기울임)/U(밑줄)
    if ((e.ctrlKey || e.metaKey) && !e.altKey && !e.shiftKey) {
      const k = e.key.toLowerCase();
      if (k === 'b' || k === 'i' || k === 'u') {
        e.preventDefault();
        document.execCommand(k === 'b' ? 'bold' : k === 'i' ? 'italic' : 'underline');
        saveNote();
        return;
      }
    }
    // 줄 앞 #~### + 스페이스 → 헤딩
    if (e.key === ' ' && !e.isComposing && !composing && applyMarkdownHeading()) {
      e.preventDefault(); saveNote(); return;
    }
    // 줄 앞 '---' + 스페이스/엔터 → 구분선(<hr>)
    if ((e.key === ' ' || e.key === 'Enter') && !e.isComposing && !composing && !e.shiftKey && applyMarkdownRule()) {
      e.preventDefault(); saveNote(); return;
    }
    // 코드블록 안에서 ↓/↑ 로 밖으로 탈출 (IME 무관, 마지막/첫 줄에서만)
    if ((e.key === 'ArrowDown' || e.key === 'ArrowUp') && !e.shiftKey && !e.altKey && handleArrowInPre(e.key)) {
      e.preventDefault(); return;
    }
    // Shift+Enter: 코드블록 밖으로 즉시 탈출 (확실한 탈출용)
    if (e.key === 'Enter' && e.shiftKey && !e.isComposing && !composing) {
      const s = window.getSelection();
      const el = s.rangeCount ? (s.anchorNode.nodeType === 1 ? s.anchorNode : s.anchorNode.parentNode) : null;
      const pre = el && el.closest ? el.closest('pre') : null;
      if (pre && $('edNote').contains(pre)) { e.preventDefault(); escapePre(pre, 'after'); saveNote(); return; }
    }
    // 줄 앞 ``` + Enter → 코드블록 / 코드블록 안 Enter 처리
    if (e.key === 'Enter' && !e.isComposing && !composing && !e.shiftKey) {
      if (applyCodeFence() || handleEnterInPre()) { e.preventDefault(); saveNote(); return; }
    }
    if ((e.key === 'Delete' || e.key === 'Backspace')) {
      // 클릭으로 선택된 이미지가 있고, 현재 선택이 실제로 그 이미지일 때만 삭제
      const img = note.querySelector('img.img-selected');
      const sel = window.getSelection();
      const onImg = img && sel.rangeCount &&
        (sel.getRangeAt(0).commonAncestorContainer === img ||
         (sel.anchorNode && (sel.anchorNode === img || sel.anchorNode.contains?.(img))));
      if (img && onImg) { e.preventDefault(); img.remove(); saveNote(); return; }
      if (img) img.classList.remove('img-selected'); // 캐럿이 이미지 밖 → 선택 해제 후 기본 동작
    } else if (!e.key.startsWith('Arrow') && !e.shiftKey && !e.ctrlKey && !e.metaKey) {
      note.querySelectorAll('img.img-selected').forEach(i => i.classList.remove('img-selected'));
    }
    if (e.key === 'Tab') {
      e.preventDefault(); // 브라우저 기본(포커스 이동) 방지
      const cell = currentCell();
      if (cell) {
        // 표 안에서는 Tab으로 셀 이동
        const cells = Array.from(cell.closest('table').querySelectorAll('td, th'));
        const i = cells.indexOf(cell);
        const next = cells[e.shiftKey ? i - 1 : i + 1];
        if (next) {
          const r = document.createRange();
          r.selectNodeContents(next);
          r.collapse(true);
          const sel = window.getSelection();
          sel.removeAllRanges();
          sel.addRange(r);
        }
        return;
      }
      // 일반 본문/코드블록: Tab=들여쓰기 삽입, Shift+Tab=내어쓰기
      if (e.shiftKey) { outdentAtCaret(); saveNote(); return; }
      const sel = window.getSelection();
      if (!sel.rangeCount) return;
      const range = sel.getRangeAt(0);
      range.deleteContents();
      const el = range.startContainer.nodeType === 1 ? range.startContainer : range.startContainer.parentNode;
      const inPre = el && el.closest && el.closest('pre');
      // 코드블록은 실제 탭('\t', pre-wrap이 보존), 일반 텍스트는 nbsp 4칸(접힘·style 없이 sanitize 안전)
      const tn = document.createTextNode(inPre ? '\t' : '    ');
      range.insertNode(tn);
      const r = document.createRange(); r.setStart(tn, tn.textContent.length); r.collapse(true);
      sel.removeAllRanges(); sel.addRange(r);
      saveNote();
      return;
    }
  });

  // 표 플로팅 바 + 이미지 선택 정리
  document.addEventListener('selectionchange', () => {
    if ($('editorBody').hidden) return;
    updateTableBar();
    // 캐럿이 선택된 이미지 밖으로 이동하면(방향키 등) 선택 해제
    const img = note.querySelector('img.img-selected');
    if (img) {
      const sel = window.getSelection();
      const stillOn = sel.rangeCount &&
        (sel.getRangeAt(0).commonAncestorContainer === img ||
         (sel.anchorNode === img));
      if (!stillOn) img.classList.remove('img-selected');
    }
    // 선택 사라지면 서식 툴바 숨김
    const s = window.getSelection();
    if (!s.rangeCount || s.isCollapsed) $('selBar').hidden = true;
  });
  note.addEventListener('scroll', updateTableBar);

  // 선택 서식 툴바: 드래그/키보드 선택 시 표시, 버튼으로 크기·색 적용
  note.addEventListener('mouseup', () => setTimeout(updateSelBar, 0));
  note.addEventListener('keyup', e => { if (e.shiftKey || e.key.startsWith('Arrow')) setTimeout(updateSelBar, 0); });
  document.addEventListener('scroll', () => { if (!$('selBar').hidden) updateSelBar(); }, true);
  $('selBar').addEventListener('mousedown', e => {
    const btn = e.target.closest('[data-fs], [data-color]');
    if (!btn) return;
    e.preventDefault(); // 선택 유지 (focus 안 뺏김)
    if (btn.dataset.fs) applySelFormat('fontSize', btn.dataset.fs);
    else applySelFormat('foreColor', btn.dataset.color);
  });
  $('tableBar').addEventListener('click', e => {
    const hl = e.target.closest('button[data-hl]');
    if (hl) { applyHighlight(hl.dataset.hl); return; }
    const btn = e.target.closest('button[data-t]');
    if (btn) tableOp(btn.dataset.t);
  });
  // 팔레트 클릭이 편집기 포커스를 뺏겨 선택이 풀리지 않게
  $('tableBar').addEventListener('mousedown', e => e.preventDefault());

  // 셀 드래그 다중 선택
  note.addEventListener('mousedown', e => {
    const cell = e.target.closest('td, th');
    if (cell && note.contains(cell)) {
      cellAnchor = cell; cellDragging = true;
      clearCellSel(); cellAnchor = cell;
    } else if (!e.target.closest('#tableBar')) {
      clearCellSel();
    }
  });
  note.addEventListener('mousemove', e => {
    if (!cellDragging || !cellAnchor) return;
    const cur = e.target.closest('td, th');
    if (!cur || cur.closest('table') !== cellAnchor.closest('table')) return;
    if (cur !== cellAnchor || cellSel.length) {
      setRectSel(cellAnchor, cur);
      if (cellSel.length > 1) { e.preventDefault(); window.getSelection().removeAllRanges(); }
    }
  });
  document.addEventListener('mouseup', () => {
    if (!cellDragging) return;
    cellDragging = false;
    if (cellSel.length <= 1) clearCellSel();
    else updateTableBar();
  });

  // 폴더 연결/변경
  $('btnFile').addEventListener('click', () => { if (usingOPFS) return; if (FS_API) pickFolder(); });
  $('gateBtn').addEventListener('click', pickFolder);

  // 브라우저 저장(OPFS) 연결
  $('gateOpfs').addEventListener('click', connectOPFS);

  // 백업/복원 모달
  const openBackupModal = () => {
    $('bkText').value = '';
    $('backupModal').hidden = false;
    showStorageUsage();
    updateAutoBackupUI();
  };
  $('btnBackup').addEventListener('click', openBackupModal);
  $('gateImport').addEventListener('click', openBackupModal);
  $('bkClose').addEventListener('click', () => { $('backupModal').hidden = true; });
  $('backupModal').addEventListener('click', e => { if (e.target === $('backupModal')) $('backupModal').hidden = true; });
  $('bkExportFile').addEventListener('click', exportBackup);
  $('bkImportFile').addEventListener('click', () => $('importFile').click());
  $('bkCopy').addEventListener('click', copyBackupText);
  $('bkPasteRestore').addEventListener('click', pasteRestore);
  $('autoBkLink').addEventListener('click', linkBackupFile);
  $('autoBkResume').addEventListener('click', resumeAutoBackup);
  $('autoBkUnlink').addEventListener('click', unlinkBackupFile);
  $('importFile').addEventListener('change', e => {
    const f = e.target.files && e.target.files[0];
    if (f) importBackup(f);
    e.target.value = '';
  });

  // 게이트에 폴더 끌어다 놓기 (보안 프로그램이 폴더 선택 대화상자를 막는 환경 우회)
  const gate = $('folderGate');
  if (gate) {
    gate.addEventListener('dragover', e => {
      if (gate.hidden) return;
      e.preventDefault();
      if (e.dataTransfer) e.dataTransfer.dropEffect = 'copy';
      $('gateDrop').classList.add('drag-over');
    });
    gate.addEventListener('dragleave', e => {
      if (!gate.contains(e.relatedTarget)) $('gateDrop').classList.remove('drag-over');
    });
    gate.addEventListener('drop', e => {
      $('gateDrop').classList.remove('drag-over');
      if (!gate.hidden) handleFolderDrop(e);
    });
  }

  // 링크 모달
  document.querySelectorAll('input[name=linkMode]').forEach(r =>
    r.addEventListener('change', updateLinkMode));
  $('linkInsert').addEventListener('click', insertLink);
  $('linkCancel').addEventListener('click', () => { $('linkModal').hidden = true; });
  $('linkModal').addEventListener('mousedown', e => {
    if (e.target === $('linkModal')) $('linkModal').hidden = true;
  });
  $('linkUrl').addEventListener('keydown', e => { if (e.key === 'Enter') insertLink(); });
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && !$('linkModal').hidden) $('linkModal').hidden = true;
  });

  // 확인 모달
  const runCancel = () => {
    const fn = cancelAction; confirmAction = null; cancelAction = null;
    $('confirmModal').hidden = true;
    if (fn) fn();
  };
  $('confirmOk').addEventListener('click', () => {
    $('confirmModal').hidden = true;
    const fn = confirmAction; confirmAction = null; cancelAction = null;
    if (fn) fn();
  });
  $('confirmCancel').addEventListener('click', runCancel);
  $('confirmModal').addEventListener('mousedown', e => {
    if (e.target === $('confirmModal')) runCancel();
  });
  document.addEventListener('keydown', e => {
    if (e.key === 'Escape' && !$('confirmModal').hidden) runCancel();
  });

  // 창이 숨겨질 때(전환·닫기 직전) 미저장 내용 저장 — 백그라운드 전환은 페이지가 살아있어 완료됨
  document.addEventListener('visibilitychange', () => {
    if (document.visibilityState === 'hidden') { flushPendingEdits(); writeAutoBackup(false); }
  });
  // 창을 닫을 때: 저장(비동기)을 시작하되, 아직 미저장분이 있으면 경고 대화상자로 완료 시간 확보
  window.addEventListener('beforeunload', e => {
    flushPendingEdits();
    if (dirty) { e.preventDefault(); e.returnValue = ''; }
  });

  // 다른 탭/창에서 저장하면 알림 받아 최신 내용으로 갱신 (편집 중이 아닐 때만)
  if ('BroadcastChannel' in window) {
    bc = new BroadcastChannel('todomemo');
    bc.onmessage = e => {
      if (e.data !== 'saved' || !connected) return;
      const editing = document.activeElement === $('edNote') || document.activeElement === $('edTitle');
      if (editing) return; // 내가 편집 중이면 덮어쓰지 않음
      fsReadText('index.json').then(txt => {
        const keep = selectedId;
        data = indexToData(JSON.parse(txt));
        selectedId = data.todos.some(t => t.id === keep) ? keep : null;
        renderAll();
      }).catch(() => {});
    };
  }
}

/* ===================== 시작 ===================== */

async function init() {
  data = indexToData(null); // 폴더 로드 전 임시 빈 상태 (기본 그룹 포함)
  bindEvents();
  loadNavCollapsed();   // 섹션 접힘 상태 적용 (기본: 상태별 분류 접힘)
  renderAll();          // 빈 화면(게이트가 위에 덮음)
  await initStorage();  // 폴더 연결/로드 (게이트 처리 포함)
  armAutoBackup();      // 지정된 자동 백업 파일이 있으면 재개

  try {
    if (navigator.storage && navigator.storage.persist) navigator.storage.persist();
  } catch (e) { /* 무시 */ }

  // PWA 오프라인 지원 — https(호스팅)에서만 등록. file:// 더블클릭 사용에는 영향 없음.
  if ('serviceWorker' in navigator &&
      (location.protocol === 'https:' ||
       ['localhost', '127.0.0.1'].includes(location.hostname))) {
    navigator.serviceWorker.register('./sw.js').catch(() => { /* 무시 */ });
  }

  setInterval(() => {
    if (curDayKey !== todayKey()) { curDayKey = todayKey(); renderAll(); }
  }, 30000);
}

init();
