#!/usr/bin/env python3
"""Neural Chinese narration for the closing-report video.

Run with the venv that has sherpa-onnx:
    /tmp/ttsv/bin/python video/make_voice.py

Model: vits-zh-hf-fanchen-C (single speaker, 16 kHz), downloaded from the
sherpa-onnx release assets.  The voice is Chinese-only: Latin words are OOV
and get dropped, so the narration below is written in pure Chinese.
"""
import os
import wave
import numpy as np
import sherpa_onnx

BASE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(BASE, "audio_neural")
MODEL_DIR = "/tmp/tts/vits-zh-hf-fanchen-C"

NARRATION = {
    "01": "这是张祥前《统一场论》形式化项目的结题报告。我们以第七版整理修订本为底本，"
          "把书中的公式与主张逐条翻译成机器可检验的定理，并核验它们能推出什么、推不出什么。",
    "02": "方法上，证明助手与数学库的版本固定在四点三三。所有结论都满足同一口径，"
          "全项目构建通过，源码中没有未完成的占位证明，每条关键定理的可依赖公理只有三条标准公理。"
          "需要说明的是，形式化保证的是在这套编码下结论成立，并不保证编码忠实于原文。",
    "03": "当前状态，清单二十五项已勾选，一项未决。二十九个登记模块，一百五十二条定理，约两千七百行。"
          "一次构建两千七百九十五个任务全部通过。审计脚本对一百三十个声明做了类型检查与公理检查，零错误。",
    "04": "形式化真正产生的是六条结论。前两条刻画标量共同源的代价，电荷质量比被锁死，"
          "而且装不下中性物质。第三条说明只凭运动数据无法预测场。第四条是最强的一击，"
          "第九章的候选场在任何标量耦合下都是切向的、与速度成正比的，不可能是核力。"
          "第五条说明短程性必须作为独立边界条件引入。第六条是修复的代价，"
          "扇区化让质量和电荷独立，但同时不施加任何约束，因此没有新预言。",
    "05": "三个扇区最终收拢成同一个代数式，源强度等于耦合乘以角密度。引力用计数密度，"
          "电磁用带符号计数密度，核力用屏蔽密度。前两者通量与半径无关，后者随距离指数衰减。"
          "当屏蔽参数为零时，核力扇区退回均匀密度，三者在代数上重合。",
    "06": "唯一未决的是分布形式的电高斯定律与法拉第定律。其中几何核心、面积分桥接、曲面测度与换元"
          "都已完成。散度为零、坐标搬运、远离电荷的盒子零通量、以及电荷之外的弱形式也都已证出。"
          "剩下的是包围电荷的分布源，也就是库仑场的散度等于四点派的δ函数。这一步卡在数学库缺少"
          "分布拉普拉斯与带洞区域的散度定理，本项目不从零构建这个基础件。",
    "07": "所以结论是，形式化没有证明这个理论成立，也没有证明它不成立。"
          "它把这个理论能说什么、不能说什么、缺什么、要付什么代价钉死了。"
          "复核只需两条命令，运行项目构建，以及运行审计脚本。文档见仓库里的三份说明文件。",
}


def build_tts():
    cfg = sherpa_onnx.OfflineTtsConfig(
        model=sherpa_onnx.OfflineTtsModelConfig(
            vits=sherpa_onnx.OfflineTtsVitsModelConfig(
                model=f"{MODEL_DIR}/vits-zh-hf-fanchen-C.onnx",
                lexicon=f"{MODEL_DIR}/lexicon.txt",
                tokens=f"{MODEL_DIR}/tokens.txt",
                dict_dir=f"{MODEL_DIR}/dict",
            ),
            num_threads=2,
            provider="cpu",
        ),
        rule_fsts=f"{MODEL_DIR}/date.fst,{MODEL_DIR}/number.fst",
        max_num_sentences=1,
    )
    return sherpa_onnx.OfflineTts(cfg)


def main():
    os.makedirs(OUT, exist_ok=True)
    tts = build_tts()
    for key in sorted(NARRATION):
        audio = tts.generate(NARRATION[key], sid=0, speed=0.92)
        sr = int(audio.sample_rate)
        pcm = (np.asarray(audio.samples, dtype=np.float32) * 32767).astype("<i2")
        path = os.path.join(OUT, f"{key}.wav")
        w = wave.open(path, "wb")
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(sr)
        # small fade-in/out to avoid clicks
        n = len(pcm)
        fade = int(0.02 * sr)
        if n > 2 * fade:
            env = np.ones(n, dtype=np.float32)
            env[:fade] = np.linspace(0, 1, fade)
            env[-fade:] = np.linspace(1, 0, fade)
            pcm = (pcm.astype(np.float32) * env).astype("<i2")
        w.writeframes(pcm.tobytes())
        w.close()
        print(f"{key}: {n / sr:.1f}s @ {sr} Hz")


if __name__ == "__main__":
    main()
