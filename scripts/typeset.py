"""Build TeX and PDF editions from the canonical English and Spanish Markdown.

The two series preambles are the published INTEGRAL/STEINER-PROFILES templates.
Requires Pandoc 3 and XeLaTeX with Latin Modern, English and Spanish babel.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "preprints/MYCIELSKI"
LAYOUT = PAPER / "03_reproducibility/layout"


def latex(markdown):
    return subprocess.run(
        [os.environ.get("PANDOC", "pandoc"), "--from=gfm+tex_math_dollars",
         "--to=latex", "--wrap=none", "--no-highlight"],
        input=markdown, text=True, capture_output=True, check=True,
    ).stdout.strip()


def frontmatter(title, author, meta, lang):
    """Use precisely the title/author/date arrangement of the series."""
    name, affiliation, contacts = author.splitlines()
    name = name.strip("* ")
    lines = [latex(affiliation.strip())]
    for label, url in re.findall(r"\[([^\]]+)\]\(([^)]+)\)", contacts):
        lines.append(r"\href{" + url + "}{" + label.replace("ORCID ", "ORCID: ") + "}")
    edition, doi, repository = [line.strip(" *") for line in meta.splitlines()]
    title = latex(title.removeprefix("# "))
    pdf_title = title.replace("``", "“").replace("''", "”")
    return "\n".join([
        r"\hypersetup{pdfauthor={" + name + "},pdftitle={" + pdf_title + "},pdflang={"
        + ("en-US" if lang == "en" else "es-CL") + "},colorlinks=true,linkcolor=blue,urlcolor=blue,citecolor=blue}",
        r"\title{" + title + r"}\author{" + name + r"\\\small " + r"\\\small ".join(lines)
        + r"}\date{}\begin{document}\raggedbottom\maketitle",
        r"\begin{center}\textbf{" + latex(edition).replace(" · ", " --- ") + r"}\\" + latex(doi) + r"\\" + latex(repository) + r"\end{center}",
    ])


def format_tables(content):
    """Keep each short table with its rows and give multiline headings space."""
    def table(match):
        body = match[2]
        alignments = match[1]
        weights = {"lll": [.25, .33, .33], "lrrrr": [.27, .12, .16, .16, .16]}[alignments]
        columns = "".join(r">{\raggedright\arraybackslash}p{" + f"{x}\\linewidth" + "}" for x in weights)
        header, rows = body.split(r"\endhead")
        rows = rows.partition(r"\endlastfoot")[2].strip()
        return "\n".join([r"\begin{table}[H]\centering\small", r"\begin{tabular}{@{}"+columns+r"@{}}",
                          header.strip(), rows, r"\bottomrule", r"\end{tabular}\end{table}"])
    return re.sub(r"\\begin\{longtable\}\[\]\{@\{\}([lr]+)@\{\}\}(.*?)\\end\{longtable\}", table, content, flags=re.S)


def break_code(match):
    code=match[1].replace("ᶜ", r"\textsuperscript{c}")
    code=code.replace(r"\_", r"\_\allowbreak{}")
    code=re.sub(r"(?<=[a-z])(?=[A-Z])|(?<=[./])", lambda _:r"\allowbreak{}",code)
    code=re.sub(r"[0-9a-f]{40}", lambda m:r"\allowbreak{}".join(m[0][i:i+8] for i in range(0,40,8)),code)
    return r"\texttt{" + code + "}"


def make_source(path):
    lang = path.stem.rsplit("_", 1)[1]
    title, byline, meta, body = path.read_text(encoding="utf8").strip().split("\n\n", 3)
    preamble=(LAYOUT/f"series_{lang}.tex").read_text(encoding="utf8")
    content = format_tables(latex(body))
    image = re.compile(r"^(?:\\pandocbounded\{)?\\includesvg(?:\[keepaspectratio\])?"
                       r"\{([^{}]+)\.svg\}\}?\n\n(\\emph\{Fig[^\n]+)", re.M)
    content = image.sub(lambda m: "\n".join([
        r"\begin{figure}[H]\centering",
        r"\includegraphics[width=.53\linewidth]{" + m[1] + ".pdf}",
        r"\par\smallskip\begin{minipage}{.94\linewidth}\small " + m[2],
        r"\end{minipage}\end{figure}"]), content)
    if path.stem.startswith("companion_"):
        # The reproducibility instructions form a self-contained final page.
        content = content.replace(r"\subsection{4. ", r"\clearpage" + "\n" + r"\subsection{4. ", 1)
    content = re.sub(r"\\texttt\{([^{}]+)\}", break_code, content)
    content = re.sub(r"(\\textbf\{(?:Theorem|Lemma|Proposition|Corollary|Teorema|Lema|Proposición|Corolario) [^}]+\})",
                     lambda m: r"\Needspace{5\baselineskip}" + m[1], content)
    content = content.replace(r"\(\square\)", r"\nobreak\hfill\(\square\)")
    return preamble+"\n"+frontmatter(title,byline,meta,lang)+"\n"+content+"\n"+r"\end{document}"+"\n"


def build(path):
    tex = path.with_suffix(".tex")
    source = make_source(path)
    env = dict(os.environ)
    env.setdefault("SOURCE_DATE_EPOCH", "1796169600")
    env.update(FORCE_SOURCE_DATE="1", TZ="UTC")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        (work/tex.name).write_text(source, encoding="utf8")
        if (path.parent/"figures").is_dir():
            shutil.copytree(path.parent/"figures", work/"figures")
        cmd = [os.environ.get("XELATEX","xelatex"), "-halt-on-error", "-interaction=nonstopmode", tex.name]
        for _ in range(2):
            result = subprocess.run(cmd, cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(f"{tex.name}\n{result.stdout[-3500:]}")
        log=(work/tex.with_suffix(".log").name).read_text(errors="replace")
        diagnostics=[line for line in log.splitlines() if any(s in line for s in (
            "Overfull", "Missing character:", "undefined references", "undefined citations"))]
        if diagnostics:
            raise RuntimeError(f"{tex.name}\n"+"\n".join(diagnostics))
        tex.write_text(source, encoding="utf8", newline="\n")
        shutil.copyfile(work/tex.with_suffix(".pdf").name,path.with_suffix(".pdf"))
        print(path.with_suffix(".pdf").name, hashlib.sha256(path.with_suffix(".pdf").read_bytes()).hexdigest(),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path, help="Markdown sources (defaults to all four)")
    files = parser.parse_args().files or sorted([*PAPER.glob("01_manuscript/*.md"), *PAPER.glob("05_formalization/companion_*.md")])
    for path in files:
        build(path.resolve())
