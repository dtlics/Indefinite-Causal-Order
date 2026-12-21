"use strict";
const $ = id => document.getElementById(id);
const {statements, declarations, definitions, base} = JSON.parse($("data").textContent);
const esc = value => String(value).replace(/[&<>"']/g, s => ({
  "&":"&amp;", "<":"&lt;", ">":"&gt;", '"':"&quot;", "'":"&#39;"
}[s]));
const icon = (name, extra="") => `<svg class="ico ${extra}" aria-hidden="true"><use href="#${name}"/></svg>`;
const cap = text => text[0].toUpperCase() + text.slice(1);
const pad = n => String(n).padStart(2, "0");
const number = item => cap(item.kind) + " " + item.n;
const fileName = ref => ref.file.split("/").at(-1);
const sourceURL = ref => base + ref.file.split("/").map(encodeURIComponent).join("/") + "#L" + ref.first + "-L" + ref.last;
const fileLink = ref => `<a href="${esc(sourceURL(ref))}" title="Open this range on GitHub" target="_blank" rel="noopener noreferrer">${esc(fileName(ref))} · ${ref.first}–${ref.last} ${icon("outside")}</a>`;
const symbol = name => {
  const i = name.lastIndexOf(".") + 1;
  return `<span class="prefix">${esc(name.slice(0, i))}</span>${esc(name.slice(i))}`;
};
const key = s => s.toLowerCase().normalize("NFKD").replace(/[.\s_:\-/]+/g, " ").trim();
const words = s => key(s).split(" ").filter(Boolean);
const refs = Object.values(declarations);
const refSearch = new Map(refs.map(r => [r.name, key([r.name,r.kind,r.file].join(" "))]));
const titles = statements.map(t => key([number(t), t.title, t.label].join(" ")));
const topics = definitions.map(d => key([d.n, d.name, d.group, d.topic, d.file].join(" ")));
const narrow = window.matchMedia("(max-width:825px)");
let selected = null, category = "result", mode = "type", wrap = true;
let filtered = [], filteredDefs = [], choiceRefs = [];

function resultLink(n, ref=0) {
  return "#result-" + n + (ref ? "-decl-" + (ref+1) : "");
}
function definitionLink(n) { return "#definition-" + n; }
function route(hash) {
  const [_,which,i,j] = /^#(result|definition)-(\d+)(?:-decl-(\d+))?$/.exec(hash) || [];
  if (which === "definition" && definitions[i-1]) {
    return {def:true,item:definitions[i-1],ref:0};
  }
  const item = statements[i-1] || statements[1];
  return {def:false, item, ref:item.refs[j-1] ? j-1 : 0};
}

function search(term) {
  const query = words(term), num = /^\d+$/.test(term.trim()) ? Number(term.trim()) : null;
  filtered = [];
  statements.forEach((t,i) => {
    if (num !== null && t.n !== num) return;
    if (num !== null || query.every(w => titles[i].includes(w))) {
      filtered.push({t,ref:0,count:0});
      return;
    }
    const hits = t.refs.filter(name => query.every(w => refSearch.get(name).includes(w) || titles[i].includes(w)));
    if (hits.length) filtered.push({t,ref:t.refs.indexOf(hits[0]),count:hits.length});
  });
  filteredDefs = definitions.filter((d,i) => num !== null ? d.n === num : query.every(w => topics[i].includes(w)));
}

function makeIndex(autoSwitch=false, reveal=false) {
  const active = $("search").value.trim();
  search(active);
  if (autoSwitch) {
    if (!filtered.length && filteredDefs.length) category = "definition";
    if (!filteredDefs.length && filtered.length) category = "result";
    if (!active) category = selected.def ? "definition" : "result";
  }
  const isDef = category === "definition";
  $("resultsButton").setAttribute("aria-pressed", String(!isDef));
  $("definitionsButton").setAttribute("aria-pressed", String(isDef));
  $("resultCount").textContent = filtered.length;
  $("definitionCount").textContent = filteredDefs.length;
  $("searchStatus").textContent = `${filtered.length} results and ${filteredDefs.length} definitions`;
  let output = "", lastGroup = "";
  function append(n,title,subtitle,url,group,aria) {
    if (group !== lastGroup) output += `<h2 class="group">${esc(group)}</h2>`;
    lastGroup = group;
    const current = selected.def === isDef && n === selected.item.n;
    output += `<a href="${url}" ${current ? 'aria-current="page"':""} aria-label="${esc(aria)}">
      <span class="num">${pad(n)}</span><span>${esc(title)}${subtitle ? `<small>${esc(subtitle)}</small>`:""}</span></a>`;
  }
  if (isDef) {
    for (const d of filteredDefs) {
      append(d.n,d.topic,d.name,definitionLink(d.n),d.group,d.topic+" · "+d.name);
    }
  } else {
    for (const {t,ref,count} of filtered) {
      const hint = count ? t.refs[ref].split(".").at(-1)+(count>1 ? ` (+${count-1})`:"") : "";
      const group = active ? "Matching results" : t.n < 6 ? "Main theorems" : "Lemmas and applications";
      append(t.n,t.title,hint,resultLink(t.n,ref),group,number(t)+" · "+t.title+" "+hint);
    }
  }
  $("entries").innerHTML = output || `<div class="empty">No matching ${isDef ? "definitions" : "results"}.
    <button id="clear">Clear search</button></div>`;
  if ($("clear")) $("clear").onclick = () => { $("search").value = ""; makeIndex(true,true); $("search").focus(); };
  if (reveal) {
    const current = $("entries").querySelector("[aria-current]");
    if (current) current.scrollIntoView({block:"nearest"});
  } else $("entries").scrollTop = 0;
}

function toggleIndex(on) {
  on = narrow.matches && on;
  $("index").classList.toggle("shown",on);
  $("veil").hidden = !on;
  $("reading").inert = on;
  $("openIndex").setAttribute("aria-expanded",String(on));
  if (on) {
    makeIndex(false,true);
    $("search").focus();
  } else if (narrow.matches) $("openIndex").focus();
}

function pickCategory(which) {
  category = which;
  makeIndex(false,true);
}
const fraction = (top,bottom) => `<span class="fraction"><span>${top}</span><span>${bottom}</span></span>`;
function displayFormula(t) {
  let equation="", condition="";
  const cost = error => `<i>Q</i><sub>${error}</sub>(<i>d</i>)`;
  const ratio = fraction("<i>d</i>²","<i>ε</i><sup>1/3</sup>");
  const d2 = "<span><i>d</i> ≥ 2</span>";
  switch (t.n) {
    case 1:
      equation = `<span>${cost("0")} = ∞</span>`;
      condition = d2;
      break;
    case 2:
      equation = `<b><i>c</i> ${ratio}</b> ≤ <span>${cost("<i>ε</i>")}</span> ≤ <b>70 ${ratio}</b>`;
      condition = d2 + "<span>0 &lt; <i>ε</i> ≤ <i>ε</i>₀ &lt; 1/2</span>";
      break;
    case 3:
      equation = `<span>Minimax error ≍</span>
        <span class="minor">min(1, <i>d</i>²/<i>M</i><sub>A</sub>) min(1, <i>d</i>²/<i>M</i><sub>B</sub>)²</span>`;
      condition = d2+"<span>1 ≤ <i>M</i><sub>A</sub> ≤ <i>M</i><sub>B</sub></span>";
      break;
    case 4:
      equation = `<span><i>q</i><sub>ordinary</sub> ≥ <i>c</i>√<i>d</i>/<i>p</i></span>
        <span style="margin-left:.3em">1/(3<i>p</i>) ≤ <i>q</i><sub>optimal block switch</sub> ≤ 48/<i>p</i></span>`;
      condition = d2+"<span>0 &lt; <i>p</i> ≤ 1</span>";
      break;
    case 5:
      equation = `<span><i>A</i><sup>⊗<i>m</i></sup> &nbsp;→&nbsp; <i>B</i><sup>⊗<i>N</i></sup> &nbsp;→&nbsp; <i>A</i><sup>⊗<i>m</i></sup></span>`;
      condition = d2 + "<span><i>d</i>² ≤ <i>m</i> ≤ <i>N</i></span><span>2<i>m</i> + <i>N</i> calls</span>";
      break;
    default:return "";
  }
  return `<div class="formula"><div class="eq">${equation}</div><div class="condition">${condition}</div></div>`;
}

function math(text) {
  return esc(text)
    .replace(/([A-Za-zΩΔ])_([A-Za-zμ])/g,"$1<sub>$2</sub>")
    .replace(/\^\(([0-9a-z/]+)\)/g,"<sup>$1</sup>")
    .replace(/\^(⊗?[A-Za-z])/g,"<sup>$1</sup>")
    .replace(/\b(lemma11)\b/g,"<code>$1</code>");
}
function review(t) {
  const text = t.n===2 ? t.review.replace("one lower constant works for all 0 < ε ≤ ε₀.", "the bounds hold uniformly for 0 < ε ≤ ε₀. Only the positive lower constant c may depend on ε₀.") : t.review;
  const sentences = text.split(/(?<=\.)\s+/);
  if (text.length < 440 || sentences.length < 3) return "<p>"+math(text)+"</p>";
  let mid = 1, best = Infinity;
  for (let i=1;i<sentences.length;i++) {
    const diff = Math.abs(sentences.slice(0,i).join(" ").length - text.length/2);
    if (diff<best) { best=diff;mid=i; }
  }
  return "<p>"+math(sentences.slice(0,mid).join(" "))+"</p><p>"+math(sentences.slice(mid).join(" "))+"</p>";
}

function highlighted(code) {
  const tokens = /(--[^\n]*|\/-[\s\S]*?-\/)|("(?:\\.|[^"\\])*")|(\b(?:theorem|def|lemma|let|have|refine|exact|fun|by|obtain|intro|where|if|then|else|match|with|show|structure|inductive|instance|abbrev|noncomputable|Type|Prop)\b|[∀∃→↔∧∨λ])|(\b\d+(?:\.\d+)?\b)/gu;
  let out="",start=0;
  for (const m of code.matchAll(tokens)) {
    const cls = m[1] ? "comment" : m[2] || m[4] ? "number" : "keyword";
    out += esc(code.slice(start,m.index)) + `<span class="${cls}">${esc(m[0])}</span>`;
    start = m.index + m[0].length;
  }
  return out + esc(code.slice(start));
}
function currentRef() {
  return selected.def ? selected.item : declarations[selected.item.refs[selected.ref]];
}
function excerptText() {
  return selected.def || mode === "source" ? currentRef().code : currentRef().type;
}
function showCode() {
  const ref = currentRef(), isSource = selected.def || mode === "source";
  const table = isSource ? ref.code.split("\n").map((line,i) =>
    `<span class="line" data-line="${ref.begin+i}">${highlighted(line)}</span>`).join("") : highlighted(ref.type);
  const tabs = selected.def ? `<span style="font-weight:600;font-size:14px">Lean source</span>` :
    `<button class="switch" id="type" aria-pressed="${mode==='type'}" aria-controls="code">Lean type</button>
     <button class="switch" id="source" aria-pressed="${mode==='source'}" aria-controls="code">Source</button>`;
  const info = selected.def ? ref.group : "Axioms · "+ref.axioms.join(", ");
  $("viewer").innerHTML = `<div class="views">
     ${tabs}
     <div class="options">
      <button class="ghost" id="toggleWrap" aria-label="Wrap long lines" title="Wrap long lines" aria-pressed="${wrap}">${icon("wrap")}<span>Wrap</span></button>
      <button class="ghost" id="copyCode" aria-label="Copy ${isSource?'source':'type'}" title="Copy ${isSource?'source':'type'}">${icon("copy")}<span>Copy</span></button>
     </div></div>
     <pre id="code" class="${wrap ? 'wrap':''}" tabindex="0" aria-label="${isSource?'Lean source':'Elaborated Lean type'}"><code>${table}</code></pre>
     <div class="source-foot">${fileLink(ref)}<span>${esc(info)}</span></div>
     <div id="copyStatus" class="sr-only" role="status"></div>`;
  if (!selected.def) for (const name of ["type","source"]) $(name).onclick = () => {
    if (mode!==name) { mode=name;showCode();$(name).focus({preventScroll:true}); }
  };
  $("toggleWrap").onclick = () => {
    wrap = !wrap;
    $("toggleWrap").setAttribute("aria-pressed",String(wrap));
    $("code").classList.toggle("wrap",wrap);
    $("code").scrollLeft = 0;
  };
  $("copyCode").onclick = async event => {
    const button=event.currentTarget;
    try {
      await navigator.clipboard.writeText(excerptText());
      if (!button.isConnected) return;
      $("copyStatus").textContent = "Copied to clipboard";
      button.innerHTML = icon("check")+"<span>Copied</span>";
      setTimeout(() => {button.innerHTML = icon("copy")+"<span>Copy</span>";},1600);
    } catch {
      if (!button.isConnected) return;
      const range=document.createRange(), selection=window.getSelection();
      range.selectNodeContents($("code"));
      selection.removeAllRanges(); selection.addRange(range);
      $("copyStatus").classList.remove("sr-only");
      $("copyStatus").textContent="Text selected. Use your device’s copy command.";
    }
  };
}
function stepButton(direction, inList) {
  const i = inList ? selected.ref : selected.item.n-1;
  const list = inList ? selected.item.refs : selected.def ? definitions : statements;
  const next = list[i+direction];
  const title = (direction>0 ? "Next " : "Previous ") + (inList ? "declaration" : selected.def ? "definition" : "result");
  const url = inList ? resultLink(selected.item.n,i+direction) : selected.def ? definitionLink(i+direction+1) : resultLink(i+direction+1);
  const arrow = icon("arrow",direction<0 ? "reverse":"");
  return next ?
    `<a class="square" href="${url}" title="${title}" aria-label="${title}">${arrow}</a>` :
    `<button class="square" aria-label="${title}" disabled>${arrow}</button>`;
}
function updateArticle() {
  const {item:t,def,ref} = selected, active = currentRef();
  const title = def ? t.topic : t.title;
  const section = def ? "Library definition" : number(t);
  const tag = def ? t.name.split(".")[0] : t.label;
  const controls = def ? "" : `<div class="actions">
      ${stepButton(-1,true)}
      <button id="showChooser" aria-haspopup="dialog" aria-controls="chooser" class="browse">Browse ${t.refs.length} ${icon("chev")}</button>
      ${stepButton(1,true)}</div>`;
  const linked = def ? [statements[t.stmt-1]] : definitions.filter(d => d.stmt===t.n);
  const description = def ? `<div class="review">${esc(t.why)}</div>` :
    `${displayFormula(t)}<div class="review">${review(t)}</div>
     <div class="scope"><strong>Scope</strong> ${math(t.scopeNote)}</div>`;
  const related = linked.length ? `<section class="links">
    <h2>${def ? "Related result" : "Library definitions"}</h2>
    ${linked.map(x => `<a class="navlink" href="${def ? resultLink(x.n) : definitionLink(x.n)}">${esc(def ? number(x)+" · "+x.title : x.topic)} ${icon("arrow")}</a>`).join("")}
    </section>` : "";
  const links = selected.def ? "" : `<span>${t.refs.length} declarations · ${esc(t.label)}</span>`;
  $("article").innerHTML = `
   <div class="row">
    <div><span class="tag">${esc(section)}</span><span class="label">${esc(tag)}</span></div>
    <div class="navigate"><span class="position">${pad(t.n)} / ${def?definitions.length:statements.length}</span>
      ${stepButton(-1,false)}${stepButton(1,false)}</div>
   </div>
   <h1>${esc(title)}</h1>
   ${description}
   <section aria-labelledby="declTitle" id="declaration" class="code-section">
    <div class="row"><h2 id="declTitle">${def ? "Definition" : ref ? "Supporting declaration" : "Main declaration"}</h2>${controls}</div>
    <div class="name">${symbol(active.name)}</div>
    <div class="viewer" id="viewer"></div>
   </section>
   ${related}
   <footer>${links}<span>Lean proof explorer · v2.0 · December 2026 manuscript</span></footer>`;
  if (!def) $("showChooser").onclick = openChooser;
  showCode();
  document.title = section+" · "+title+" · Infinite or indefinite v2.0";
}

function listChoices() {
  const t = selected.item;
  const parts = words($("declSearch").value.trim());
  choiceRefs = [];
  t.refs.forEach((name,i) => {
    if (parts.every(w => refSearch.get(name).includes(w))) choiceRefs.push(i);
  });
  $("decls").innerHTML = choiceRefs.map(i => {
    const r = declarations[t.refs[i]];
    return `<a class="choice" href="${resultLink(t.n,i)}" ${selected.ref===i?'aria-current="true"':''}>
      <code>${symbol(r.name)}</code>
      <small>${i===0?"Main · ":""}${esc(r.kind)} · ${esc(fileName(r))} · ${r.first}–${r.last}</small></a>`;
  }).join("") || '<p class="empty">No matching declarations.</p>';
  $("decls").scrollTop = 0;
}
function openChooser() {
  $("choiceTitle").textContent = number(selected.item)+" · "+selected.item.refs.length+" declarations";
  $("declSearch").value = "";
  listChoices();
  $("chooser").showModal();
  $("declSearch").focus();
  const active = $("decls").querySelector("[aria-current]");
  if (active) active.scrollIntoView({block:"nearest"});
}

let focusDecl = false;
function display() {
  const last = selected;
  selected = route(location.hash);
  const same = last && selected.item===last.item && !selected.def;
  if (!same) mode = "type";
  category = selected.def ? "definition" : "result";
  if (last && last.def !== selected.def) $("search").value = "";
  if ($("chooser").open) $("chooser").close();
  if ($("index").classList.contains("shown")) toggleIndex(false);
  if ($("search").value && last && !same) {
    const visible = selected.def ? filteredDefs.some(d=>d.n===selected.item.n) : filtered.some(x=>x.t.n===selected.item.n);
    if (!visible) $("search").value="";
  }
  makeIndex(false,true);
  updateArticle();
  if (last) $("reading").focus({preventScroll:true});
  if (focusDecl || selected.ref || (same && last.ref!==selected.ref)) $("declaration").scrollIntoView({block:"start"});
  else $("reading").scrollTop=0;
  focusDecl=false;
}

function navigateTo(href, jump) {
  focusDecl = jump;
  if (location.hash === href) display();
  else location.hash = href;
}
document.addEventListener("click",e=>{
  const link = e.target.closest('a[href^="#"]');
  if (!link || e.ctrlKey || e.metaKey || e.shiftKey || e.altKey) return;
  e.preventDefault();
  if (link.id==="skip") { $("reading").focus();return; }
  const inChooser = !!link.closest("#chooser");
  const inList = !!link.closest(".actions");
  const desired = link.getAttribute("href");
  const directSearch = !!link.closest("#entries") && $("search").value.trim() && !route(desired).def &&
    filtered.some(x=>x.t.n===route(desired).item.n && x.count>0);
  navigateTo(desired,inChooser||inList||directSearch);
});
$("search").oninput = () => makeIndex(true);
$("search").onkeydown = e => {
  if (e.key==="Enter") $("entries").querySelector("a")?.click();
  if (e.key==="ArrowDown") { e.preventDefault();$("entries").querySelector("a")?.focus(); }
  if (e.key==="Escape" && $("search").value) {
    e.stopPropagation();e.preventDefault();$("search").value="";makeIndex(true,true);
  }
};
$("resultsButton").onclick = () => pickCategory("result");
$("definitionsButton").onclick = () => pickCategory("definition");
$("openIndex").onclick = () => toggleIndex(!$("index").classList.contains("shown"));
$("closeIndex").onclick = $("veil").onclick = () => toggleIndex(false);
$("closeChooser").onclick = () => $("chooser").close();
$("chooser").onclick = e => {
  if (e.target !== $("chooser")) return;
  const b=$("chooser").getBoundingClientRect();
  if (e.clientX<b.left || e.clientX>b.right || e.clientY<b.top || e.clientY>b.bottom) $("chooser").close();
};
$("declSearch").oninput = listChoices;
$("declSearch").onkeydown = e => {
  if (e.key==="Enter") $("decls").querySelector("a")?.click();
  if (e.key==="ArrowDown") { e.preventDefault();$("decls").querySelector("a")?.focus(); }
};
for (const pane of ["entries","decls"]) $(pane).addEventListener("keydown", e=>{
  if (!["ArrowUp","ArrowDown"].includes(e.key)) return;
  e.preventDefault();
  const rows=Array.from($(pane).querySelectorAll("a"));
  const i=rows.indexOf(e.target)+(e.key==="ArrowUp"?-1:1);
  if (i<0) $(pane==="entries"?"search":"declSearch").focus();
  else rows[i]?.focus();
});
document.addEventListener("keydown",e=>{
  if ($("chooser").open) return;
  if (e.key==="Escape" && narrow.matches) { toggleIndex(false);return; }
  if (e.ctrlKey || e.metaKey || e.altKey || e.target.tagName==="INPUT") return;
  if (e.key==="/") {e.preventDefault();if(narrow.matches) toggleIndex(true);$("search").focus();$("search").select();}
});
narrow.addEventListener("change",()=>toggleIndex(false));
window.addEventListener("hashchange",display);
display();
