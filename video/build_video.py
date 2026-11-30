#!/usr/bin/env python3
"""Assemble the closing-report video from slides + neural narration WAVs.

Narration WAVs come from video/make_voice.py (sherpa-onnx, zh-CN).
"""
import json
import os
import subprocess

BASE = os.path.dirname(os.path.abspath(__file__))
SLIDES = os.path.join(BASE, "slides")
AUDIO = os.path.join(BASE, "audio_neural")
CLIPS = os.path.join(BASE, "clips")
OUT = os.path.join(BASE, "unified-field-lean-report.mp4")

PAD = 0.6          # silence after each narration
FADE = 0.5         # video fade in/out
LOUDNORM = "loudnorm=I=-16:TP=-1.5:LRA=11"


def run(cmd):
    return subprocess.run(cmd, check=True, capture_output=True, text=True)


def duration(path):
    out = run(["ffprobe", "-v", "error", "-show_entries", "format=duration",
               "-of", "json", path]).stdout
    return float(json.loads(out)["format"]["duration"])


def main():
    os.makedirs(CLIPS, exist_ok=True)
    keys = sorted(f[:-4] for f in os.listdir(AUDIO) if f.endswith(".wav"))
    clips = []
    for key in keys:
        wav = os.path.join(AUDIO, f"{key}.wav")
        dur = duration(wav) + PAD
        clip = os.path.join(CLIPS, f"{key}.mp4")
        fade_out = max(dur - FADE - 0.1, 0.1)
        vf = f"fade=t=in:st=0:d={FADE},fade=t=out:st={fade_out:.2f}:d={FADE}"
        af = f"{LOUDNORM},apad=pad_dur={PAD}"
        run(["ffmpeg", "-y", "-loop", "1", "-framerate", "30",
             "-i", os.path.join(SLIDES, f"slide_{key}.png"),
             "-i", wav,
             "-vf", vf, "-c:v", "libx264", "-preset", "medium", "-crf", "20",
             "-pix_fmt", "yuv420p", "-t", f"{dur:.2f}",
             "-c:a", "aac", "-b:a", "160k", "-ar", "44100",
             "-af", af, "-shortest", clip])
        clips.append(clip)
        print(f"{key}: {dur:.1f}s")
    list_path = os.path.join(CLIPS, "list.txt")
    with open(list_path, "w") as f:
        for c in clips:
            f.write(f"file '{c}'\n")
    run(["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", list_path,
         "-c", "copy", OUT])
    print("output:", OUT, f"{duration(OUT):.1f}s")


if __name__ == "__main__":
    main()
