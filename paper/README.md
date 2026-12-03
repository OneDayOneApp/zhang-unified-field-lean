# 《空间的雨》——给一个统一场论做机器体检

面向普通读者的通俗读物：张祥前《统一场论》第七版的 Lean 4 形式化之旅。
正文 16 章 + 序 + 尾声 + 4 个附录，约 5.3 万字。

## 编译

```sh
cd paper && ./build.sh      # 或 xelatex 空间的雨——统一场论形式化通俗读本.tex 两遍
```

需要 TeX Live 2025+（ctexbook、amsmath、amsthm、booktabs、longtable、tabularx、tikz、hyperref）。
macOS 之外把 `空间的雨——统一场论形式化通俗读本.tex` 里的 `fontset=mac` 改成 `fontset=fandol`。

产物：`空间的雨——统一场论形式化通俗读本.pdf`。

站点（`../docs/`）用的是 PDF 的 ASCII 副本 `docs/assets/spaces-rain.pdf`；
书稿更新后，同步复制一份过去再提交，GitHub Pages 会自动重建。

## 结构

| 部 | 章 | 内容 |
| --- | --- | --- |
| 序 | — | 一个值得认真对待的梦 |
| 一 · 裁判 | 1–3 | 张祥前其人其书；Lean 是什么；翻译的十个小决定 |
| 二 · 复现 | 4–8 | 动量与螺旋；洛伦兹变换；质量与引力；电与磁；力的四个候选人 |
| 三 · 意外 | 9–13 | 标量共同源的三条不可能性；核力的误会；短程的代价；两张收据 |
| 四 · 深处 | 14–16 | 点电荷高斯定律的分布形式；三扇区合流；裁判的边界 |
| 尾声 | — | 如果张祥前遇见费曼 |
| 附录 | A–D | 名词小词典；二十六条清单；复现命令；技术索引 |

## 写作约定

- 每章一个主比喻（见 `notes/style-guide.md` 的分配表），全书的比喻不重复。
- 技术细节放在灰色 `technote` 里，可跳过；每章末尾有 3 条 `takeaway`。
- 所有数字、结论、Lean 声明以 `notes/facts.md` 为准；正文不出现硬编号的章节交叉引用。

## 事实来源

- 底本：`../tex/统一场论第7版.tex`（由 `../source/统一场论第7版.docx` 转写）。
- 形式化：仓库根目录的 47 个 Lean 模块；统计口径见 `../README.md`。
- 底本版权归张祥前所有；本书只摘录短句用于评论与核验。

## 目录说明

| 路径 | 说明 |
| --- | --- |
| `空间的雨——统一场论形式化通俗读本.tex` | 主文件（扉页、目录、分部、章节输入） |
| `preamble.tex` | 导言区（版式、定理环境、三种盒子、记号宏） |
| `sections/` | 各章 `.tex` |
| `notes/facts.md` | 全书事实清单（写作时的唯一依据） |
| `notes/style-guide.md` | 声音、结构、比喻分配、LaTeX 接口 |
| `tests/` | 单章编译包装（`xelatex -output-directory=/tmp/... test-chXX.tex`） |
| `build.sh` | 编译脚本 |
