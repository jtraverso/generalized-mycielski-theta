from pathlib import Path
import argparse
import os
import re

import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

mpl.rcParams.update({
    "font.family": "STIXGeneral",
    "mathtext.fontset": "stix",
    "font.size": 14,
    "svg.fonttype": "path",
    "svg.hashsalt": "mycielski-one-step",
    "axes.unicode_minus": False,
    "path.simplify": False,
})
parser = argparse.ArgumentParser(description="Draw the quarter-circle construction in Figure 1.")
parser.add_argument("--language", choices=["en", "es"], default="en")
args = parser.parse_args()
spanish = args.language == "es"
os.environ.setdefault("SOURCE_DATE_EPOCH", "1796169600")
fig, ax = plt.subplots(figsize=(4.55, 4.00))
fig.subplots_adjust(left=0.02, right=0.995, bottom=0.015, top=0.995)
ax.set_aspect("equal", adjustable="box")
ax.set_xlim(-0.10,1.20)
ax.set_ylim(-0.16,1.16)
ax.axis("off")
ink, accent, free, rule = "#222628", "#145C70", "#83898C", "#555B5D"
for end in [(1.12, 0), (0, 1.10)]:
    ax.annotate("", xy=end, xytext=(0,0),
                arrowprops=dict(arrowstyle="-|>", lw=.85, color=ink,
                                mutation_scale=9, shrinkA=0, shrinkB=0))
ax.text(-.035,-.034,"0",ha="right",va="top",color=ink,fontsize=12)
ax.text(1.135,0,"$y$",va="center",color=ink,fontsize=16)
ax.text(-.035,1.105,"$v$",ha="right",va="center",color=ink,fontsize=16)
ax.text(-.035,1,"1",ha="right",va="center",color=ink,fontsize=12)
ax.plot([-.013,0],[1,1], lw=.8,color=ink)
ax.plot([1,1],[0,-.016], lw=.8,color=ink)
ax.text(1.018,-.027,"1",ha="left",va="top",color=ink,fontsize=12)

# On the unit circle the support line intersects the two rational endpoints.
left, right = (7/25,24/25), (24/25,7/25)
alpha = np.arctan2(right[1],right[0])
beta = np.arctan2(left[1],left[0])
for lo, hi, col, width in [
    (0,alpha,free,1.25), (beta,np.pi/2,free,1.25), (alpha,beta,accent,3.2)
]:
    angle = np.linspace(lo,hi,85)
    ax.plot(np.cos(angle),np.sin(angle),color=col,lw=width,solid_capstyle="round",zorder=3)
ax.plot([.16,1.09],[1.24-.16,1.24-1.09],color=rule,lw=1.05,
        dashes=(4,3.0),solid_capstyle="butt",zorder=2)
ax.plot([right[0], right[0]],[0,right[1]],color=rule,lw=.8,
        dashes=(1.3,2.4),zorder=1)
ax.plot([right[0],right[0]],[0,-.02],color=ink,lw=.8)
for pt in (left,right):
    ax.plot(*pt,marker="o",ms=4.8,mec=accent,mew=1.3,mfc="white",zorder=4)
arrow=dict(arrowstyle="-",lw=.7,color=rule,shrinkA=2.4,shrinkB=3)
ax.annotate(r"$(7/25,\,24/25)$", xy=left,xytext=(.31,1.05),
            ha="left",va="center",color=ink,fontsize=12.5,arrowprops=arrow)
ax.annotate(r"$(24/25,\,7/25)$", xy=right,xytext=(.79,.21),
            ha="right",va="center",color=ink,fontsize=12.5,arrowprops=arrow)
ax.annotate("Arco factible" if spanish else "Feasible arc",xy=(.75,np.sqrt(1-.75**2)),xytext=(.85,.84),
            ha="left",va="center",color=accent,fontsize=13,
            arrowprops=dict(arrowstyle="-",color=accent,lw=.75,shrinkA=2,shrinkB=2.5))
ax.text(.45,.62,r"$y+v=31/25$",ha="center",va="center",
        color=rule,fontsize=13,rotation=-45,rotation_mode="anchor")
ax.text(.967,-.095,r"$U_s(x)=24/25$",ha="right",va="center",color=ink,fontsize=13.5)
fig_dir = Path(__file__).resolve().parents[1] / "preprints/MYCIELSKI/01_manuscript/figures"
out = fig_dir / ("one-step-feasibility_es.svg" if spanish else "one-step-feasibility.svg")
fig.savefig(out, format="svg", metadata={"Date": None, "Creator": "Matplotlib"})
fig.savefig(out.with_suffix(".pdf"), metadata={"Creator": "Matplotlib", "CreationDate": None, "ModDate": None})
title = "Amplitudes factibles en el cuarto de círculo" if spanish else "Feasible successors on the quarter unit circle"
description = ("El arco factible va de (7/25, 24/25) a (24/25, 7/25). La mayor amplitud es 24/25."
               if spanish else "The feasible arc runs from (7/25, 24/25) to (24/25, 7/25). The largest successor is 24/25.")
svg = re.sub(r'(<svg\b[^>]*)(>)', r'\1 role="img" aria-labelledby="one-step-title one-step-desc"\2', out.read_text(), count=1)
svg = svg.replace("<metadata>", f'<title id="one-step-title">{title}</title>\n<desc id="one-step-desc">{description}</desc>\n<metadata>', 1)
out.write_text(svg)
