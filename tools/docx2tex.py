#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""把 source/统一场论第7版.docx 转成可用 XeLaTeX 直接编译的 TeX 源文件。

设计要点
--------
* 正文逐段转写：中文字符原样保留，数学片段转成 $...$，独立成行的公式转成 \[...\]。
* 作者原稿里的数学是"裸 Unicode"（上标 ²³、组合向量箭头 ⃗、希腊字母 π θ ω、
  运算符 ∂ ∇ ∮ √ × 等），这里按字符语义还原成 LaTeX 数学记号。
* 插图按原 docx 的字节流导出到 figures/，按原始显示尺寸缩放后原位置插入。
* 章节：原文用"一，""二，"……自行编号，转换后仍保留原编号文字，只加排版层级。
* 原稿开头的"目录："与附录前的小目录由 LaTeX 自动目录替代；正文内容不做删改。

用法
----
    python3 tools/docx2tex.py                 # 生成 tex/统一场论第7版.tex 与 tex/figures/
    python3 tools/docx2tex.py --report F      # 另存公式转换对照表，供人工校核
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import sys

from docx import Document
from docx.oxml.ns import qn

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC_DOCX = os.path.join(REPO, "source", "统一场论第7版.docx")
OUT_TEX = os.path.join(REPO, "tex", "统一场论第7版.tex")
OUT_FIG = os.path.join(REPO, "tex", "figures")

# --------------------------------------------------------------------------
# 字符表
# --------------------------------------------------------------------------

GREEK = {
    "α": r"\alpha", "β": r"\beta", "γ": r"\gamma", "δ": r"\delta",
    "ε": r"\varepsilon", "ζ": r"\zeta", "η": r"\eta", "θ": r"\theta",
    "ι": r"\iota", "κ": r"\kappa", "λ": r"\lambda", "μ": r"\mu",
    "ν": r"\nu", "ξ": r"\xi", "ο": "o", "π": r"\pi", "ρ": r"\rho",
    "σ": r"\sigma", "τ": r"\tau", "υ": r"\upsilon", "φ": r"\varphi",
    "χ": r"\chi", "ψ": r"\psi", "ω": r"\omega",
    "Α": "A", "Β": "B", "Γ": r"\Gamma", "Δ": r"\Delta", "Ε": "E",
    "Ζ": "Z", "Η": "H", "Θ": r"\Theta", "Ι": "I", "Κ": "K",
    "Λ": r"\Lambda", "Μ": "M", "Ν": "N", "Ξ": r"\Xi", "Ο": "O",
    "Π": r"\Pi", "Ρ": "P", "Σ": r"\Sigma", "Τ": "T", "Υ": r"\Upsilon",
    "Φ": r"\Phi", "Χ": "X", "Ψ": r"\Psi", "Ω": r"\Omega",
}

SYMBOL = {
    "×": r"\times", "÷": r"\div", "·": r"\cdot", "±": r"\pm", "∓": r"\mp",
    "≈": r"\approx", "≠": r"\neq", "∝": r"\propto", "≤": r"\leq",
    "≥": r"\geq", "∞": r"\infty", "∂": r"\partial", "∇": r"\nabla",
    "▽": r"\nabla", "△": r"\Delta", "□": r"\Box", "⊥": r"\perp",
    "∥": r"\parallel", "→": r"\to", "∫": r"\int", "∮": r"\oint",
    "∯": r"\oiint", "∑": r"\sum", "ħ": r"\hbar", "ℏ": r"\hbar",
}

SUP = {"⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4", "⁵": "5",
       "⁶": "6", "⁷": "7", "⁸": "8", "⁹": "9", "⁻": "-", "⁺": "+"}
SUB = {"₀": "0", "₁": "1", "₂": "2", "₃": "3", "₄": "4", "₅": "5",
       "₆": "6", "₇": "7", "₈": "8", "₉": "9", "₋": "-"}

# 全角 -> 半角（仅用于数学片段；正文另走 escape_text）
FW2HW = {
    "（": "(", "）": ")", "［": "[", "］": "]", "｛": "{", "｝": "}",
    "－": "-", "﹣": "-", "＋": "+", "＝": "=", "＜": "<", "＞": ">",
    "／": "/", "，": ",", "、": ",", "．": ".", "：": ":", "；": ";",
    "’": "'", "‘": "'", "′": "'", "″": "''", "【": "(", "】": ")",
    "\xa0": " ", "\u2002": " ", "\u2003": " ", "\u2009": " ",
}

VEC = "\u20d7"      # 组合向量箭头
BAR = "\u0305"      # 组合上横线

ASCII_MATH = set(
    "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    " +-*/=^_.,:;'\"()[]{}<>|!?"
)

STRONG = set("=×÷±∓∂∇▽△∫∮∯√∑≈≠∝≤≥^_·→□⊥∥" + VEC) | set(SUP) | set(SUB) | set(GREEK)

MATHCHARS = (ASCII_MATH | set(FW2HW) | set(GREEK) | set(SYMBOL)
            | set(SUP) | set(SUB) | {VEC, BAR}) - set("，、：；【】")

CJK = re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff]")
CJK_PUNCT = "，。、；：？！“”‘’（）《》【】…—～·"

SECTION_RE = re.compile(r"^([一二三四五六七八九十]{1,4})，")
EQNUM_RE = re.compile(r"^(.*?)\s*[（(]\s*(\d{1,3})\s*[）)]\s*$")

# docx 里以 OMML 公式对象存在、纯文本层抓不到的片段（段号 -> (前文, 后文, LaTeX)）
OMML_PATCH = {
    298: ("矢量光速度", "向四周", r"\vec{c}"),
    581: ("v t中的", "要缩短", r"x'"),
    736: ("我们令矢量光速", "和和光源", r"\vec{c}"),
    743: ("周围的空间仍然以矢量光速", "向外运动", r"\vec{c}"),
    948: ("引力场A", "沿x轴的分量", r"_{x}"),
    948.1: ("沿x轴的分量", "似乎不会变化", r"A_{x}"),
    1178: ("如果矢径", "的大小不变", r"\vec{r}"),
    2335: ("加质量力", "的作用后", r"(\vec{c}-\vec{v})\dfrac{\mathrm{d}m}{\mathrm{d}t}"),
}

# 原稿第 80 段的节标题漏写了“一，”（原稿目录里是有的），这里按目录补回
HEADING_OVERRIDE = {80: "一，宇宙的构成和统一场论基本原理"}

# 这几段里的行内公式太长，独占一行也放不下，改为行间公式
LONG_INLINE_AS_DISPLAY = {1497}

FIG_EXCLUDE = {1, 2}                # 封面图，单独排在扉页
DROP_RANGES = [(14, 60), (2384, 2387)]   # 手写目录（正文目录、附录小目录）
TAIL_START = 2487                    # 原稿末页的作者符号备忘


# --------------------------------------------------------------------------
# 文本转义
# --------------------------------------------------------------------------

def escape_text(text: str) -> str:
    out = []
    for ch in text:
        if ch in "\\%&#_{}$^~":
            out.append("\\" + ch)
        elif ch in "\xa0\u2002\u2003\u2009":
            out.append(" ")
        else:
            out.append(ch)
    return "".join(out)


# --------------------------------------------------------------------------
# 数学转换
# --------------------------------------------------------------------------

def _match(s: str, i: int, open_ch: str, close_ch: str) -> int:
    """s[i] == open_ch，返回匹配的 close_ch 之后的位置；不匹配则返回 i。"""
    depth = 0
    for j in range(i, len(s)):
        if s[j] == open_ch:
            depth += 1
        elif s[j] == close_ch:
            depth -= 1
            if depth == 0:
                return j + 1
    return i


def _operand(s: str, i: int) -> int:
    """从 i 开始（允许前置空格）取一个数学操作数，返回其结束位置。"""
    while i < len(s) and s[i] == " ":
        i += 1
    if i >= len(s):
        return i
    if s[i] == "{":
        return _match(s, i, "{", "}")
    if s[i] == "(":
        return _match(s, i, "(", ")")
    if s[i] == "[":
        return _match(s, i, "[", "]")
    j = i
    while j < len(s) and (s[j].isalnum() or s[j] == "."):
        j += 1
    if j == i:
        return i + 1
    return j


def _prenormalize(s: str) -> str:
    s = "".join(FW2HW.get(c, c) for c in s)
    s = s.replace("。", "").replace(" ", " ")
    return s


BASE = r"[A-Za-z\u0391-\u03c9]"


def _vectors(s: str) -> str:
    # Bθ⃗ / Er⃗ / C'x⃗：箭头在下标之后，归到基字母上 -> \vec{B}_{\theta}
    s = re.sub("([A-Z])('?)([xyzr\u03b8\u03c6])\\s*" + VEC,
               lambda m: "\\vec{%s%s}_{%s}" % (m.group(1), m.group(2),
                                              {"\u03b8": "\\theta", "\u03c6": "\\varphi"}.get(m.group(3), m.group(3))),
               s)
    # A_0⃗ / h_0⃗：箭头在下标之后，归到基字母上 -> \vec{A}_0
    s = re.sub("(" + BASE + r")_\{([^{}]*)\}" + VEC, r"\\vec{\1}_{\2}", s)
    s = re.sub("(" + BASE + r")_\{([^{}]*)\}\s*" + VEC, r"\\vec{\1}_{\2}", s)
    # X,⃗（原稿在字母后误打逗号）
    s = re.sub("(" + BASE + r"),\s*" + VEC, r"\\vec{\1}", s)
    # X'⃗
    s = re.sub("(" + BASE + r")'\s*" + VEC, r"\\vec{\1'}", s)
    # 普通 X⃗（允许中间有空格）
    s = re.sub("(" + BASE + r")\s*" + VEC, r"\\vec{\1}", s)
    s = re.sub("(" + BASE + r")" + BAR, r"\\bar{\1}", s)
    return s


def _perp(s: str) -> str:
    s = re.sub(r"([A-Za-z])\s*⊥\s*" + VEC + "?", r"\1_{\\perp}", s)
    s = re.sub(r"([A-Za-z])\s*∥\s*" + VEC + "?", r"\1_{\\parallel}", s)
    return s


def _unicode_power(s: str) -> str:
    def rep_sup(m):
        return "^{%s}" % "".join(SUP[c] for c in m.group(0))

    def rep_sub(m):
        return "_{%s}" % "".join(SUB[c] for c in m.group(0))

    s = re.sub("[" + "".join(SUP) + "]+", rep_sup, s)
    s = re.sub("[" + "".join(SUB) + "]+", rep_sub, s)
    return s


def _ascii_power(s: str) -> str:
    out = []
    i = 0
    while i < len(s):
        c = s[i]
        if c in "^_":
            end = _operand(s, i + 1)
            body = s[i + 1:end]
            body = body[1:-1] if body.startswith("{") and body.endswith("}") else body
            body = body[1:-1] if body.startswith("(") and body.endswith(")") else body
            body = body[1:-1] if body.startswith("[") and body.endswith("]") else body
            out.append(("^{%s}" if c == "^" else "_{%s}") % body.strip())
            i = end
        else:
            out.append(c)
            i += 1
    return "".join(out)


def _sqrt(s: str) -> str:
    out = []
    i = 0
    while i < len(s):
        if s[i] == "√":
            end = _operand(s, i + 1)
            while i + 1 < len(s) and s[i + 1] == " ":
                i += 1
            body = s[i + 1:end]
            bracketed = body.startswith("(") and body.endswith(")")
            if bracketed:
                body = body[1:-1]
            if not bracketed:
                # √γ²r² -> \sqrt{\gamma^{2}r^{2}}：裸操作数后面的幂和连乘都属于被开方式
                while end < len(s):
                    m = re.match(r"(_\{[^{}]*\}|\^\{[^{}]*\}|[A-Za-z0-9])", s[end:])
                    if not m:
                        break
                    body += m.group(1)
                    end += len(m.group(1))
            out.append("\\sqrt{%s}" % body.strip())
            i = end
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


FUNCS = ("arcsin", "arccos", "arctan", "sinh", "cosh", "tanh",
         "sin", "cos", "tan", "cot", "sec", "csc",
         "ln", "log", "lg", "exp", "lim", "max", "min", "det")


def _functions(s: str) -> str:
    s = re.sub(r"(?<=[A-Za-z])(sin|cos|tan)(?![A-Za-z])", r" \1", s)
    pat = re.compile(r"(?<![\\A-Za-z])(" + "|".join(FUNCS) + r")(?![A-Za-z])")
    return pat.sub(lambda m: "\\" + m.group(1) + " ", s)


def math_latex(src: str, display: bool = False) -> str:
    s = _prenormalize(src)
    s = _unicode_power(s)
    s = _perp(s)
    s = _vectors(s)
    s = _ascii_power(s)
    s = _sqrt(s)
    s = _functions(s)
    for k, v in GREEK.items():
        s = s.replace(k, v + " ")
    for k, v in SYMBOL.items():
        s = s.replace(k, v + " ")
    s = re.sub(r"\s+", " ", s).strip()
    s = s.strip(" ,;.")
    if display:
        s = re.sub(r"\s*,\s*(?=\S)", r",\\quad ", s)
    return s


# --------------------------------------------------------------------------
# 片段切分
# --------------------------------------------------------------------------

def split_math(text: str):
    """把一段文字切成 [(is_math, 片段)]。"""
    parts = []
    i = 0
    n = len(text)
    while i < n:
        if text[i] in MATHCHARS:
            j = i
            while j < n and text[j] in MATHCHARS:
                j += 1
            parts.append((True, text[i:j]))
            i = j
        else:
            j = i
            while j < n and text[j] not in MATHCHARS:
                j += 1
            parts.append((False, text[i:j]))
            i = j
    return parts


SOFT_TRIM = set(",，、：；。;:'\"")
CLOSE = "）)】]"
OPEN = "（(【["


def _balanced(s: str) -> bool:
    depth = 0
    for ch in s:
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def trim_span(span: str) -> str:
    """剥掉片段两端的标点：逗号类总是剥，括号类只剥不配对的。"""
    core = span.strip()
    while core and core[0] in SOFT_TRIM:
        core = core[1:].lstrip()
    while core and core[-1] in SOFT_TRIM:
        core = core[:-1].rstrip()
    for _ in range(8):
        if not core or _balanced(core):
            break
        if core[-1] in CLOSE:
            core = core[:-1].rstrip()
        elif core[0] in CLOSE:
            core = core[1:].lstrip()
        elif core[0] in OPEN:
            core = core[1:].lstrip()
        elif core[-1] in OPEN:
            core = core[:-1].rstrip()
        else:
            break
    return core


def is_math_span(span: str) -> bool:
    """判断一个候选片段是否值得排成数学（否则按正文处理）。"""
    s = span.strip()
    if not s:
        return False
    if STRONG & set(s):
        return True
    # 撇号当作标识符的一部分：s'、o'、x'
    base = s.rstrip("'’”′")
    if not base:
        return False
    if len(base) == 1 and base.isalpha():
        return True
    if len(base) == 2 and base.isalpha() and base.islower():
        return True
    return False


def render_body(text: str, report=None, idx=None) -> str:
    """把一段正文渲染成 LaTeX（含行内数学）。"""
    text = text.strip()
    if not text:
        return ""
    out = []
    for is_m, span in split_math(text):
        if not is_m:
            out.append(escape_text(span))
            continue
        core = trim_span(span)
        if not core or not is_math_span(core):
            out.append(escape_text(span))
            continue
        start = span.find(core)
        pre, post = span[:start], span[start + len(core):]
        tex = math_latex(core)
        if not tex:
            out.append(escape_text(span))
            continue
        if report is not None:
            report.append((idx, "inline", core, tex))
        out.append(escape_text(pre) + "$" + tex + "$" + escape_text(post))
    line = "".join(out)
    line = re.sub(r"[ \t]{2,}", " ", line).strip()
    line = re.sub(r"\$( +)", r"$\1", line)
    line = re.sub(r"( +)\$", r"\1$", line)
    return expand_sentinels(line)


def render_display(text: str, report=None, idx=None) -> str:
    text = expand_sentinels(text).strip()
    m = EQNUM_RE.match(text)
    tag = None
    if m:
        text, tag = m.group(1), m.group(2)
    tex = math_latex(text, display=True)
    if not tex:
        return ""
    if report is not None:
        report.append((idx, "display", " ".join(text.split()), tex))
    if tag:
        return "\\begin{equation*}\\tag{%s}\n  %s\n\\end{equation*}" % (tag, tex)
    return "\\[\n  %s\n\\]" % tex


def render_with_display(text, report, idx):
    """把段落中最长的一段行内公式提出来单独成行，缓解超长公式压边。"""
    spans = []
    pos = 0
    for is_m, seg in split_math(text):
        if is_m:
            core = trim_span(seg)
            if core and STRONG & set(core):
                start = pos + seg.find(core)
                spans.append((start, start + len(core)))
        pos += len(seg)
    if not spans:
        return [render_body(text, report, idx)]
    a, b = max(spans, key=lambda t: t[1] - t[0])
    out = []
    before = render_body(text[:a], report, idx)
    if before:
        out.append(before)
    out.append(render_display(text[a:b], report, idx))
    after = render_body(text[b:], report, idx)
    if after:
        out.append(after)
    return out


# --------------------------------------------------------------------------
# 主转换
# --------------------------------------------------------------------------

def collect_figures(doc):
    """段号 -> [(media_name, width_cm, height_cm)]"""
    rels = doc.part.rels
    emu2cm = 2.54 / 914400.0
    figs = {}
    for i, p in enumerate(doc.paragraphs):
        for d in p._element.findall(".//" + qn("w:drawing")):
            blips = d.findall(".//" + qn("a:blip"))
            exts = d.findall(".//" + qn("wp:extent"))
            for b in blips:
                rid = b.get(qn("r:embed"))
                name = os.path.basename(rels[rid].target_ref)
                if exts:
                    w = int(exts[0].get("cx")) * emu2cm
                    h = int(exts[0].get("cy")) * emu2cm
                else:
                    w = h = 0.0
                figs.setdefault(i, []).append((name, w, h))
    return figs


def emit_figure(name, w_cm, textwidth_cm=16.0):
    width = min(w_cm, 0.85 * textwidth_cm) if w_cm else 0.85 * textwidth_cm
    return ("\\begin{center}\n"
            "  \\includegraphics[width=%.2fcm]{figures/%s}\n"
            "\\end{center}" % (width, name))


SOURCE_SHA = ""
SENTINEL_OPEN = "\ue000"
SENTINEL_CLOSE = "\ue001"
OMML_LATEX = []


def patch_omml(paras):
    """把 OMML 公式对象还原成哨兵标记，渲染成行内公式后再替换。"""
    for key, (before, after, latex) in OMML_PATCH.items():
        i = int(key)
        t = paras[i]
        pos = t.find(before)
        if pos < 0:
            print("!! OMML 补丁未命中：段 %d / %r" % (i, before), file=sys.stderr)
            continue
        OMML_LATEX.append(latex)
        token = "%s%d%s" % (SENTINEL_OPEN, len(OMML_LATEX) - 1, SENTINEL_CLOSE)
        cut = pos + len(before)
        paras[i] = t[:cut] + " " + token + " " + t[cut:]
    return paras


def expand_sentinels(line: str) -> str:
    return re.sub(SENTINEL_OPEN + r"(\d+)" + SENTINEL_CLOSE,
                  lambda m: "$" + OMML_LATEX[int(m.group(1))] + "$", line)


def sha256_of(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def build(report_path=None):
    doc = Document(SRC_DOCX)
    paras = patch_omml([p.text for p in doc.paragraphs])
    figs = collect_figures(doc)
    report = [] if report_path else None

    lines = []
    skipped = []
    title = None

    body_started = False
    in_appendix = False
    for i, raw in enumerate(paras):
        if any(a <= i <= b for a, b in DROP_RANGES):
            continue
        text = raw.strip()

        # ---- 扉页素材 ----
        if i == 0:
            title = text
            continue
        if i in FIG_EXCLUDE:
            continue
        if 4 <= i <= 12:
            continue

        # ---- 插图 ----
        if i in figs:
            if text:
                rendered = render_body(text, report, i)
                if rendered:
                    lines.append(rendered)
            for name, w, h in figs[i]:
                lines.append(emit_figure(name, w))
            continue

        if not text:
            continue

        # ---- 原稿末页符号备忘 ----
        if i >= TAIL_START:
            continue

        # ---- 章节标题 ----
        if i == 63 and text == "前言":
            lines.append(emit_section("前言"))
            body_started = True
            continue
        if text.startswith("附录：") and len(text) < 60:
            lines.append(emit_section(text))
            body_started = True
            in_appendix = True
            continue
        if i in HEADING_OVERRIDE:
            lines.append(emit_section(HEADING_OVERRIDE[i]))
            body_started = True
            continue
        m = SECTION_RE.match(text.rstrip("。"))
        if m and len(text) < 45 and (m.end() <= 6):
            head = text.rstrip("。")
            lines.append(emit_subsection(head) if in_appendix else emit_section(head))
            body_started = True
            continue

        # ---- 独立公式 ----
        if not CJK.search(text) and STRONG & set(text):
            rendered = render_display(text, report, i)
            if rendered:
                lines.append(rendered)
                continue

        # ---- 超长行内公式改为行间公式 ----
        if i in LONG_INLINE_AS_DISPLAY:
            lines.extend(render_with_display(text, report, i))
            continue

        # ---- 普通正文 ----
        rendered = render_body(text, report, i)
        if rendered:
            lines.append(rendered)

    global SOURCE_SHA
    SOURCE_SHA = sha256_of(SRC_DOCX)
    tex = assemble(title, lines, paras)
    write_outputs(tex, doc, figs)
    if report_path and report:
        write_report(report_path, report)
    return tex, len(lines)


def emit_subsection(text: str) -> str:
    text = re.sub(r"\s+", " ", text).strip()
    return "\\srcsubsection{%s}" % escape_text(text)


def emit_section(text: str) -> str:
    text = re.sub(r"\s+", " ", text).strip()
    return ("\\srcsection{%s}" % escape_text(text).replace(" ", " "))


def assemble(title, lines, paras) -> str:
    head = open(os.path.join(REPO, "tools", "preamble.tex"), encoding="utf-8").read()
    bio = [paras[i].strip() for i in range(5, 13) if paras[i].strip()]
    bio_tex = "\n\n".join(render_body(b) for b in bio if b)

    parts = [head]
    parts.append("%% 本文件由 tools/docx2tex.py 自动生成，请勿手工修改。\n"
                 "%% 底本：source/统一场论第7版.docx（SHA-256 %s）" % SOURCE_SHA)
    parts.append("\\begin{document}")
    parts.append("\\begin{titlepage}\n\\centering\n\\vspace*{2.5cm}")
    parts.append("{\\Huge\\bfseries %s}\\par" % escape_text(title or "统一场论第七版"))
    parts.append("\\vspace{1.2cm}")
    parts.append(emit_figure("image1.png", 7.05))
    parts.append("\\vspace{0.8cm}")
    parts.append(emit_figure("image2.png", 11.87))
    parts.append("\\vfill\n{\\large 张祥前}")
    parts.append("\\end{titlepage}")
    parts.append("\\pagenumbering{roman}")
    parts.append("\\srcsectionstar{作者简介}")
    parts.append(bio_tex)
    parts.append("\\clearpage\n\\tableofcontents\n\\clearpage")
    parts.append("\\pagenumbering{arabic}")
    parts.append("\n\n".join(lines))
    parts.append(emit_appendix_tail(paras))
    parts.append("\\end{document}\n")
    return "\n\n".join(parts)


GREEK_READING = {
    "α": "阿尔法", "β": "贝塔", "γ": "伽马", "δ": "德尔塔", "ε": "伊普西隆",
    "ζ": "泽塔", "η": "伊塔", "θ": "西塔", "ι": "约塔", "κ": "卡帕",
    "λ": "拉姆达", "μ": "谬", "ν": "纽", "ξ": "克西", "ο": "奥密克戎",
    "π": "派", "ρ": "柔", "σ": "西格玛", "τ": "陶", "υ": "宇普西隆",
    "φ": "斐", "χ": "希", "ψ": "普西", "ω": "欧米伽",
    "Α": "阿尔法", "Β": "贝塔", "Γ": "伽马", "Δ": "德尔塔", "Ε": "伊普西隆",
    "Ζ": "泽塔", "Η": "伊塔", "Θ": "西塔", "Ι": "约塔", "Κ": "卡帕",
    "Λ": "拉姆达", "Μ": "谬", "Ν": "纽", "Ξ": "克西", "Ο": "奥密克戎",
    "Π": "派", "Ρ": "柔", "Σ": "西格玛", "Τ": "陶", "Υ": "宇普西隆",
    "Φ": "斐", "Χ": "希", "Ψ": "普西", "Ω": "欧米伽",
}
GREEK_ANNOT = {"ε": "（常用版本）", "φ": "（常用版本）"}


def parse_greek_notes(paras):
    """解析原稿末页的希腊字母速查行：原文形如“阿尔法β \\beta 贝塔γ \\gamma …”。"""
    raw = paras[2488]
    tokens = raw.split("\u2003")
    entries = []
    for i, tok in enumerate(tokens):
        m = re.match(r"^(.*?)([Α-Ωα-ω])$", tok)
        if m and i + 1 < len(tokens) and tokens[i + 1].strip().startswith("\\"):
            entries.append((m.group(2), tokens[i + 1].strip()))
    if not entries or entries[0][0] != "α":
        entries.insert(0, ("α", "\\alpha"))
    # 读音表必须能在原文里找到，避免臆造
    for sym, _ in entries:
        read = GREEK_READING.get(sym, "")
        if read and read not in raw:
            print("!! 读音 %r 不在原稿末页文本中" % read, file=sys.stderr)
    return entries


def emit_appendix_tail(paras) -> str:
    """原稿最后几段是作者的符号备忘（希腊字母表、矢量字母表），整理成附录表格。"""
    entries = parse_greek_notes(paras)
    out = ["\\clearpage", emit_section("附：原稿末页符号备忘")]
    out.append("本节内容取自原稿最后一页，是作者写稿时留下的符号速查表。"
               "转换时把原文的散列整理成表格，符号与读音照录；"
               "原稿里部分大写写法（如 \\texttt{\\textbackslash{}Beta}）在 LaTeX 中并无定义，"
               "“原稿写法”一栏照录，“符号”一栏给出实际字形。")
    out.append("\\srcsubsection{希腊字母}")
    out.append("\\begin{longtable}{ccc}\n\\toprule\n"
               "符号 & 读音 & 原稿写法\\\\\n\\midrule")
    for sym, macro in entries:
        glyph = GREEK.get(sym, sym)
        read = GREEK_READING.get(sym, "") + GREEK_ANNOT.get(sym, "")
        out.append("%s & %s & \\texttt{\\textbackslash{}%s}\\\\"
                   % ("$" + glyph + "$", escape_text(read), macro.lstrip("\\")))
    out.append("\\bottomrule\n\\end{longtable}")

    def vecrows(letters, per=7):
        rows = []
        for k in range(0, len(letters), per):
            rows.append("\\noindent " +
                        "\\quad ".join("$\\vec{%s}$" % c for c in letters[k:k + per]) +
                        "\\par")
        return "\n".join(rows)

    out.append("\\clearpage")
    out.append("\\srcsubsection{矢量字母}")
    out.append("大写：")
    out.append(vecrows("ABCDEFGHIJKLMNOPQRSTUVWXYZ"))
    out.append("小写：")
    out.append(vecrows("abcdefghijklmnopqrstuvwxyz"))
    out.append("平均值（上划线）：")
    out.append(vecrows("xabvEr"))
    return "\n\n".join(out)


def write_outputs(tex, doc, figs):
    os.makedirs(os.path.dirname(OUT_TEX), exist_ok=True)
    os.makedirs(OUT_FIG, exist_ok=True)
    with open(OUT_TEX, "w", encoding="utf-8") as f:
        f.write(tex)

    wanted = set()
    for items in figs.values():
        for name, w, h in items:
            wanted.add(name)
    rels = doc.part.rels
    for rid, rel in rels.items():
        target = rel.target_ref
        if not target.startswith("media/"):
            continue
        name = os.path.basename(target)
        if name not in wanted:
            continue
        blob = rel.target_part.blob
        with open(os.path.join(OUT_FIG, name), "wb") as f:
            f.write(blob)


def write_report(path, report):
    with open(path, "w", encoding="utf-8") as f:
        for idx, kind, src, tex in report:
            f.write("[%05d] %-7s %s\n         -> %s\n" % (idx, kind, src, tex))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--report")
    args = ap.parse_args()
    tex, n = build(args.report)
    print("生成 %s（%d 块内容）" % (OUT_TEX, n))
