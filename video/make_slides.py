from PIL import Image, ImageDraw, ImageFont
import os, json

W, H = 1920, 1080
BG = (11, 18, 32)
PANEL = (18, 28, 46)
ACCENT = (78, 161, 255)
TEXT = (230, 237, 247)
DIM = (147, 164, 191)
GREEN = (63, 185, 80)
AMBER = (210, 153, 34)

FONT_MED = "/System/Library/Fonts/STHeiti Medium.ttc"
FONT_LIG = "/System/Library/Fonts/STHeiti Light.ttc"

def font(path, size):
    return ImageFont.truetype(path, size)

def wrap(draw, text, f, max_w):
    lines, cur = [], ""
    for ch in text:
        trial = cur + ch
        if draw.textlength(trial, font=f) <= max_w:
            cur = trial
        else:
            # prefer breaking after spaces / punctuation
            cut = cur.rfind(" ")
            if cut > len(cur) * 0.5:
                lines.append(cur[:cut])
                cur = cur[cut + 1:] + ch
            else:
                lines.append(cur)
                cur = ch
    if cur:
        lines.append(cur)
    return lines

def base_canvas(idx, total, section):
    img = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(img)
    # top bar
    d.rectangle([0, 0, W, 8], fill=ACCENT)
    # header
    d.text((120, 64), section, font=font(FONT_LIG, 30), fill=DIM)
    label = f"{idx:02d} / {total:02d}"
    d.text((W - 120 - d.textlength(label, font=font(FONT_LIG, 30)), 64), label,
           font=font(FONT_LIG, 30), fill=DIM)
    # footer
    d.line([120, H - 92, W - 120, H - 92], fill=(38, 52, 76), width=2)
    d.text((120, H - 72), "zhang-unified-field-lean", font=font(FONT_LIG, 24), fill=DIM)
    right = "lake build 2807 jobs · 0 sorry · axioms: propext / choice / Quot.sound"
    d.text((W - 120 - d.textlength(right, font=font(FONT_LIG, 24)), H - 72),
           right, font=font(FONT_LIG, 24), fill=DIM)
    return img, d

def title_slide():
    img = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(img)
    d.rectangle([0, 0, 16, H], fill=ACCENT)
    d.text((150, 260), "张祥前《统一场论》的 Lean 形式化", font=font(FONT_MED, 84), fill=TEXT)
    d.text((150, 380), "结题报告", font=font(FONT_MED, 56), fill=ACCENT)
    d.line([150, 490, 150 + 520, 490], fill=(38, 52, 76), width=3)
    d.text((150, 530), "25 项已证 · 1 项未决 · 35 个模块 · 179 条定理", font=font(FONT_LIG, 36), fill=DIM)
    d.text((150, 600), "Lean v4.33.1 + Mathlib · 一次构建通过 · 无 sorry", font=font(FONT_LIG, 32), fill=DIM)
    d.text((150, 860), "2026-11-30 · zhang-unified-field-lean", font=font(FONT_LIG, 28), fill=(93, 110, 138))
    return img

def bullets_slide(idx, total, section, title, items, note=None):
    img, d = base_canvas(idx, total, section)
    d.text((120, 150), title, font=font(FONT_MED, 60), fill=TEXT)
    y = 290
    for kind, text in items:
        color = {"ok": GREEN, "no": AMBER, "plain": DIM}[kind]
        if kind == "ok":
            # draw the check mark (the CJK font lacks U+2713)
            d.line([(126, y + 24), (138, y + 38), (162, y + 6)], fill=GREEN, width=6)
        else:
            marker = {"no": "○", "plain": "•"}[kind]
            d.text((120, y), marker, font=font(FONT_MED, 40), fill=color)
        lines = wrap(d, text, font(FONT_LIG, 38), W - 120 - 120 - 70)
        for ln in lines:
            d.text((190, y), ln, font=font(FONT_LIG, 38), fill=TEXT)
            y += 62
        y += 22
    if note:
        d.text((120, H - 150), note, font=font(FONT_LIG, 30), fill=DIM)
    return img

def table_slide(idx, total):
    img, d = base_canvas(idx, total, "三扇区合流")
    d.text((120, 150), "统一的最终形态：强度 = 耦合 × 角密度", font=font(FONT_MED, 56), fill=TEXT)
    rows = [
        ("扇区", "角密度", "通量随半径"),
        ("引力", "count / Ω（均匀）", "不变"),
        ("电磁", "(count+ − count-) / Ω", "不变"),
        ("核力", "ρ · e^(−μr) · (1 + μr)", "指数衰减"),
    ]
    x0, y0 = 120, 300
    widths = [220, 760, 420]
    for r, row in enumerate(rows):
        y = y0 + r * 120
        if r == 0:
            d.rectangle([x0, y, x0 + sum(widths), y + 88], fill=PANEL)
        x = x0
        for c, cell in enumerate(row):
            f = font(FONT_MED if r == 0 else FONT_LIG, 36 if r else 34)
            d.text((x + 28, y + 26), cell, font=f, fill=ACCENT if r == 0 else TEXT)
            x += widths[c]
    d.text((120, 860), "同一代数、同一条反平方通量核；μ = 0 时核力扇区退回均匀密度，三者代数上重合。",
           font=font(FONT_LIG, 34), fill=DIM)
    return img

def main():
    os.makedirs("video/slides", exist_ok=True)
    total = 7
    slides = []
    slides.append(("01", title_slide()))
    slides.append(("02", bullets_slide(2, total, "方法与口径", "怎么验证", [
        ("plain", "底本：第 7 版整理修订本；逐条翻译书中公式与主张"),
        ("plain", "工具链：Lean v4.33.1 + Mathlib（rev 0df444a360ea）"),
        ("ok", "验证口径：lake build 通过、无 sorry、公理足迹仅标准三条"),
        ("no", "一个上限：保证“在此编码下成立”，不保证转写忠实于原文"),
    ])))
    slides.append(("03", bullets_slide(3, total, "现状", "当前状态", [
        ("ok", "清单：25 项已勾选 / 1 项未决"),
        ("ok", "规模：35 个登记模块、179 条定理、3399 行"),
        ("ok", "构建：lake build 2807 jobs，一次通过"),
        ("ok", "审计：164 个声明 #check + #print axioms，0 错误、无 sorryAx"),
    ])))
    slides.append(("04", bullets_slide(4, total, "六条实质性结论", "形式化真正产生的东西", [
        ("no", "N1 标量共同源锁死电荷质量比"),
        ("no", "N2 标量源装不下中性物质（正质量、零电荷无解）"),
        ("no", "N3 仅凭运动数据不能预测场（欠定性）"),
        ("no", "N4 第 9 章场不能是核力：切向、∝ 速度、非静态"),
        ("no", "N5 短程屏蔽不能由公理推出，必须额外引入"),
        ("no", "N6 扇区化修复了独立性，代价是零预言"),
    ], note="原文里没有这些句子——它们是形式化自己长出来的。")))
    slides.append(("05", table_slide(5, total)))
    slides.append(("06", bullets_slide(6, total, "唯一未决项 P2-13", "分布形式的电高斯定律与法拉第定律", [
        ("ok", "(a) 几何核心、面积分桥接、曲面测度与换元"),
        ("ok", "(b) 散度为零、坐标搬运、盒子零通量"),
        ("ok", "(d) 弱形式 grad φ · E 的积分为零、无源安培-麦克斯韦"),
        ("no", "(c) 包围电荷的 δ 源：受限于 Mathlib 缺少分布拉普拉斯"),
        ("no", "盒壳分解已证，但椭球无法写成有限盒子之并"),
    ])))
    slides.append(("07", bullets_slide(7, total, "结论", "形式化没有证明这个理论成立", [
        ("plain", "也没有证明它不成立；它把理论能说什么、不能说什么钉死了"),
        ("plain", "已证部分与标准电动力学、引力同构：没有可区分的新预言"),
        ("plain", "核力扇区只能靠外加屏蔽边界条件装进来，且 μ 是自由参数"),
        ("ok", "复核：lake build；lake env lean ChecklistAudit.lean"),
    ], note="文档：README.md（总文档）· CHECKLIST.md（逐条索引）")))
    for name, im in slides:
        im.save(f"video/slides/slide_{name}.png")
    print("saved", len(slides), "slides")

if __name__ == "__main__":
    main()
