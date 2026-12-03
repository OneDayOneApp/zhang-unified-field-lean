#!/bin/sh
# 编译《空间的雨——统一场论形式化通俗读本》。
set -e
cd "$(dirname "$0")"
NAME="空间的雨——统一场论形式化通俗读本"
if command -v latexmk >/dev/null 2>&1; then
    latexmk -xelatex -interaction=nonstopmode -halt-on-error "$NAME.tex"
else
    xelatex -interaction=nonstopmode -halt-on-error "$NAME.tex"
    xelatex -interaction=nonstopmode -halt-on-error "$NAME.tex"
fi
echo "完成：$NAME.pdf"
