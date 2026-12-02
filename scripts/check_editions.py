#!/usr/bin/env python3
"""Check MYCIELSKI's EN/ES Markdown, TeX and PDF. Requires PyMuPDF and Pillow.

Run from any directory. Use --output PATH to retain the JSON report.
"""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from statistics import median
import re
import unicodedata

import fitz
from PIL import Image


DEFAULT_PACKAGE = Path(__file__).resolve().parents[1] / "preprints" / "MYCIELSKI"
MATH = re.compile(r"\$\$[\s\S]*?\$\$|\$[^$\n]+\$")
TEX_MATH = re.compile(r"\\\[([\s\S]*?)\\\]|\\\(([\s\S]*?)\\\)")
TAG = re.compile(r"\\tag\{([\d.]+)\}")
URL = re.compile(r"(?<!!)\[[^\]\n]+\]\(([^)\n]+)\)")
AUTHOR = "Juan Pablo Traverso Gianini"
A4_BP = (595.276, 841.890)
BODY_FACE = "LMRoman10-Regular"
BODY_SIZE_BP = 10.909
COMPANION = ("https://github.com/jtraverso/generalized-mycielski-theta/blob/main/"
             "preprints/MYCIELSKI/05_formalization/companion_{language}.pdf")
PALOMAR = {
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-17-000009&version=2",
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-21-000003&version=1",
}
CERTO = "https://pypi.org/project/certo-math/0.40.0/"
MU = "https://github.com/jinshanmu/LovaszTheta/tree/37019ecfa2c34ce22c8a9fe9f54e97efb01c71df"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def plain_key(s):
    normalized = unicodedata.normalize("NFKC", s).casefold()
    return "".join(c for c in normalized if c.isalnum())


def md_math(s):
    return [(m[0].startswith("$$"), m[0].strip("$")) for m in MATH.finditer(s)]


def normalized_math(entries):
    return [(display, re.sub(r"\s+", "", formula)) for display, formula in entries]


def check_mirror(left, right):
    """Permit the translator to reorder inline expressions within a paragraph."""
    left_blocks, right_blocks = left.split("\n\n"), right.split("\n\n")
    errors = []
    if len(left_blocks) != len(right_blocks):
        errors.append("The language editions differ in paragraph count.")
    for index, (a, b) in enumerate(zip(left_blocks, right_blocks), 1):
        if Counter(md_math(a)) != Counter(md_math(b)):
            errors.append(f"Formula content differs in paragraph {index}.")
    if TAG.findall(left) != TAG.findall(right):
        errors.append("Equation numbers or their order differ.")
    number = r"\(\d+\.\d+\)"
    if [Counter(re.findall(number, s)) for s in left_blocks] != [
        Counter(re.findall(number, s)) for s in right_blocks
    ]:
        errors.append("References of the form (section.equation) differ between editions.")
    return {"paragraphs_per_language": [len(left_blocks), len(right_blocks)],
            "formula_occurrences": len(md_math(left)), "errors": errors}


def pdf_checks(path, md, tex, is_manuscript, language, doi):
    errors = []
    source_title = next(s[2:] for s in md.splitlines() if s.startswith("# "))
    source_cover = md.split("\n## ", 1)[0]
    forms = md_math(md)
    tex_forms = [(m[1] is not None, m[1] if m[1] is not None else m[2])
                 for m in TEX_MATH.finditer(tex)]
    if normalized_math(forms) != normalized_math(tex_forms):
        errors.append("Markdown and TeX mathematical expressions differ.")
    headings = [(len(m[1]) - 1, m[2])
                for m in re.finditer(r"^(#{2,3}) (.+)$", md, re.MULTILINE)]
    expected_uris = {x for x in URL.findall(md) if x.startswith(("https://", "mailto:"))}
    expected_local_links = {str(Path(x).with_suffix(".pdf")) for x in URL.findall(md)
                            if not x.startswith(("https://", "mailto:"))}
    required_citations = PALOMAR | {CERTO, MU, COMPANION.format(language=language)}
    if is_manuscript and not required_citations.issubset(expected_uris):
        errors.append("Source is missing the absolute companion link or a pinned software or Palomar citation.")
    if expected_local_links:
        errors.append("The standalone document contains a relative external hyperlink.")
    doi_url = "https://doi.org/" + doi
    if f"DOI [{doi}]({doi_url})" not in source_cover:
        errors.append("Source cover must display and link to the DOI in the publication index.")
    if not re.search(r"\\documentclass\[[^\]]*11pt[^\]]*a4paper[^\]]*\]\{article\}", tex):
        errors.append("LaTeX does not declare the series's 11pt A4 article class.")
    if not re.search(r"\\usepackage\[margin=1in\]\{geometry\}", tex):
        errors.append("LaTeX does not declare the series's one-inch margins.")
    expected_tags = TAG.findall(md)
    expected_figure_files = [path.parent / Path(x).with_suffix(".pdf")
                             for x in re.findall(r"!\[[^\]]+\]\(([^)]+)\)", md)]
    figure_stream_hashes = {}
    for figure in expected_figure_files:
        with fitz.open(figure) as source:
            figure_stream_hashes[digest(source[0].read_contents())] = figure.name

    page_reports, tags_on_page, figure_pages = [], {}, []
    links, files, section_errors = set(), set(), []
    body_characters = 0
    body_starts, body_ends = [], []
    with fitz.open(path) as pdf:
        metadata_title = pdf.metadata.get("title", "")
        if plain_key(metadata_title) != plain_key(source_title):
            errors.append("PDF title metadata differs from the Markdown title.")
        lang = pdf.xref_get_key(pdf.pdf_catalog(), "Lang")[1]
        if lang.split("-")[0] != language:
            errors.append("PDF language metadata differs from the source language.")
        first_page = pdf[0].get_text()
        if plain_key(source_title) not in plain_key(first_page):
            errors.append("The document title is missing from the rendered cover.")
        if not re.search(r"\bDOI\s*:?\s+" + re.escape(doi) + r"(?![0-9])", first_page):
            errors.append("The rendered cover is missing the indexed DOI.")
        if doi_url not in {link.get("uri") for link in pdf[0].get_links()}:
            errors.append("The cover DOI link differs from the publication index.")
        if "preprint10" not in plain_key(first_page):
            errors.append("The preprint version is missing from the rendered cover.")
        forbidden = ("private release", "release candidate", "private draft", "review draft",
                     "revisión privada", "privada para revisión", "borrador", "candidato", "candidata")
        if any(word in first_page.casefold() or word in source_cover.casefold() for word in forbidden):
            errors.append("A review-stage label remains on the cover.")
        outlines = pdf.get_toc()
        if [(level, heading) for level, heading, _ in outlines] != headings:
            errors.append("The PDF bookmarks do not match the source headings.")
        if pdf.metadata.get("author") != AUTHOR:
            errors.append("PDF author metadata differs from the stated author.")
        for page in pdf:
            n = page.number + 1
            text = page.get_text()
            key = plain_key(text)
            for _, heading, destination in outlines:
                if n == destination and plain_key(heading) not in key:
                    section_errors.append([n, heading])
            words = page.get_text("words")
            rect = page.rect
            if page.rotation != 0 or max(abs(rect.width - A4_BP[0]), abs(rect.height - A4_BP[1])) > 0.2:
                errors.append(f"Page {n} is not portrait A4.")
            for block in page.get_text("dict", flags=fitz.TEXTFLAGS_TEXT)["blocks"]:
                for line in block["lines"]:
                    for span in line["spans"]:
                        if span["font"] == BODY_FACE and abs(span["size"] - BODY_SIZE_BP) < 0.05:
                            body_characters += len(span["text"].strip())
            body_words = [w for w in words if 50 < w[1] < rect.height - 62]
            if body_words:
                body_starts.append(min(w[0] for w in body_words))
                body_ends.append(max(w[2] for w in body_words))
            # Exclude standalone footer numbers from the minimum body-text check.
            body_count = sum(word[1] < rect.height - 50 for word in words)
            if body_count < 5:
                errors.append(f"Page {n} is blank or has fewer than five body tokens.")
            footer = [w for w in words if w[1] > rect.height - 62 and w[4] == str(n)
                      and abs((w[0] + w[2]) / 2 - rect.width / 2) < 2]
            if len(footer) != 1:
                errors.append(f"Printed page number {n} is missing or out of sequence.")
            if any(not rect.contains(fitz.Rect(*word[:4])) for word in words):
                errors.append(f"Text bounds extend beyond page {n}.")
            rendered = page.get_pixmap(colorspace=fitz.csGRAY, alpha=False)
            mask = Image.frombytes("L", (rendered.width, rendered.height), rendered.samples)
            ink = mask.point(lambda x: 255 if x < 190 else 0).getbbox()
            if not ink or min(ink[0], ink[1], rendered.width - ink[2], rendered.height - ink[3]) < 8:
                errors.append(f"Blank rendering or ink inside the outer 8 points of page {n}.")
            for w in words:
                tag = re.fullmatch(r"\(([\d.]+)\)", w[4])
                if tag and tag[1] in expected_tags and abs(w[2] - (rect.width - 72)) < 3:
                    tags_on_page.setdefault(tag[1], set()).add(n)
            for link in page.get_links():
                if link.get("uri"):
                    links.add(link["uri"])
                if link.get("file"):
                    files.add(link["file"])
                    if not (path.parent / link["file"]).is_file():
                        errors.append(f"Missing local PDF link target {link['file']}.")
            for ref, *_ in page.get_xobjects():
                name = figure_stream_hashes.get(digest(pdf.xref_stream(ref)))
                if name:
                    figure_pages.append({"page": n, "embedded_vector_source": name})
            page_reports.append({"page": n, "body_text_tokens": body_count,
                                 "ink_bbox_points_at_72_dpi": ink})
        if body_characters < 300:
            errors.append("The published series body font and size were not found in running text.")
        if not body_starts or abs(median(body_starts)-72) > 3:
            errors.append("The median left edge of the text is not at the series margin.")
        if not body_ends or abs(median(body_ends)-(A4_BP[0]-72)) > 8:
            errors.append("The right edge of the text is inconsistent with the series margins.")
        if section_errors:
            errors.append(f"Bookmark destinations omit heading text: {section_errors}")
        if set(tags_on_page) != set(expected_tags):
            errors.append("Missing right-margin equation label in extracted PDF text.")
        if {v["embedded_vector_source"] for v in figure_pages} != {p.name for p in expected_figure_files}:
            errors.append("A source vector figure does not match any embedded PDF form.")
        if links != expected_uris or files != expected_local_links:
            errors.append("The PDF hyperlinks differ from the source or its companion PDF target.")
        complete_key = plain_key(" ".join(p.get_text() for p in pdf))
        if plain_key(AUTHOR) not in complete_key:
            errors.append("The name of the author is absent from the PDF body.")
        if is_manuscript:
            for marker in ("3.0047352591985448115", "3.0047352591985448116", "coneTransform_at_two"):
                if plain_key(marker) not in complete_key:
                    errors.append(f"Missing expected manuscript text {marker!r}.")
            for marker in (("The dual maximizes", "The primal minimizes") if language == "en"
                           else ("El dual maximiza", "El primal minimiza")):
                if plain_key(marker) not in complete_key:
                    errors.append(f"Missing identification of optimization programs: {marker}.")
        else:
            if "python3reproducepy" not in complete_key or "76" not in complete_key:
                errors.append("Missing reproduction command or audit count in companion.")
    return {"filename": path.name, "sha256": digest(path.read_bytes()), "pages": len(page_reports),
            "format": "A4 portrait", "regular_body_font": BODY_FACE, "regular_body_point_size_bp": BODY_SIZE_BP,
            "body_characters_in_regular_series_font": body_characters,
            "median_text_edges_bp": [round(median(body_starts), 2), round(median(body_ends), 2)],
            "cover_doi": doi, "document_language": lang, "bookmarks": len(headings), "display_math": sum(d for d, _ in forms),
            "inline_math": sum(not d for d, _ in forms), "equation_labels_at_right_margin":
            {tag: sorted(tags_on_page.get(tag, set())) for tag in expected_tags},
            "expected_external_links_verified": sorted(links),
            "local_link_targets": sorted(files), "embedded_vector_figures": figure_pages,
            "page_layout": page_reports, "errors": errors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, default=DEFAULT_PACKAGE)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = {"scope": "Markdown–TeX formula comparison and bilingual source alignment. Verification of "
                       "PDF cover, version and indexed DOI, hyperlinks, bookmarks, printed equation numbers, "
                       "vector figure, A4 geometry, series typography, page numbers, and page-edge clipping.",
              "language_pairs": {}, "editions": []}
    index = json.loads((args.package.parents[1] / "PUBLICATION_INDEX.json").read_text(encoding="utf-8"))
    doi = index["doi"]
    if not re.fullmatch(r"10\.5281/zenodo\.[0-9]+", doi):
        raise ValueError("Expected a Zenodo DOI in the publication index.")
    all_errors = []
    for group, stem, folder in (("manuscripts", "mycielski_theta", "01_manuscript"),
                                ("companions", "companion", "05_formalization")):
        sources = []
        for lg in ("en", "es"):
            file_base = args.package / folder / f"{stem}_{lg}"
            md = file_base.with_suffix(".md").read_text(encoding="utf-8")
            tex = file_base.with_suffix(".tex").read_text(encoding="utf-8")
            sources.append(md)
            single = pdf_checks(file_base.with_suffix(".pdf"), md, tex, group == "manuscripts", lg, doi)
            report["editions"].append(single)
            all_errors.extend(single["errors"])
        comparison = check_mirror(*sources)
        report["language_pairs"][group] = comparison
        all_errors.extend(comparison["errors"])
    report["passed"] = not all_errors
    serialized = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        if not all_errors:
            args.output.write_text(serialized, encoding="utf-8", newline="\n")
        print(f"{len(report['editions'])} PDFs checked; {len(all_errors)} finding(s).")
        for error in all_errors:
            print(error)
    else:
        print(serialized, end="")
    return 1 if all_errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
