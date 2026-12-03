#!/bin/sh
# 编译《统一场论》第七版 TeX 版本。
# 需要 XeLaTeX + ctex；macOS 字体由导言区的 fontset=mac 指定。
set -e
cd "$(dirname "$0")"

if command -v latexmk >/dev/null 2>&1; then
    latexmk -xelatex -interaction=nonstopmode -halt-on-error "统一场论第7版.tex"
else
    xelatex -interaction=nonstopmode "统一场论第7版.tex"
    xelatex -interaction=nonstopmode "统一场论第7版.tex"
fi

echo "完成：统一场论第7版.pdf"
