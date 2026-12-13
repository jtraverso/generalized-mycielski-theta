"""Verify the exported preprint, local links, source freeze and integrity manifests.

This integrity check uses the Python standard library. Full mathematical replays
are documented in the audit report and in the numerical and Lean packages.
"""
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "preprints/MYCIELSKI"
FORMAL = PAPER / "05_formalization"
VERSION = "mycielski-theta-lean-v1.0"
ARCHIVE = "generalized-mycielski-theta-v1.0.zip"

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def verify_manifest(base, manifest, exclude_archives=False):
    lines = manifest.read_text().splitlines()
    listed = set()
    for line in lines:
        expected, name = line.split("  ", 1)
        rel = PurePosixPath(name)
        require(not rel.is_absolute() and ".." not in rel.parts and name not in listed, name)
        path = base / name
        require(path.is_file() and digest(path) == expected, f"SHA-256 mismatch: {name}")
        listed.add(name)
    files = {p.relative_to(base).as_posix() for p in base.rglob("*") if p.is_file()
             and p != manifest and ".git" not in p.relative_to(base).parts and "__pycache__" not in p.parts
             and not (exclude_archives and p.relative_to(base).parts[0] == "archives")}
    require(files == listed, f"Inventory disagreement: {sorted(files ^ listed)}")
    return len(listed)

def safe_names(z):
    names = z.namelist()
    require(len(set(names)) == len(names) and not z.testzip(), "ZIP integrity failure")
    for name in names:
        p = PurePosixPath(name)
        require(not p.is_absolute() and ".." not in p.parts, name)
    return names

def check_documents():
    for f in ROOT.rglob("*.md"):
        for target in re.findall(r'\]\(([^()\s]+)\)', f.read_text()):
            if target.startswith(("https://","http://","mailto:","#")):
                continue
            require((f.parent / target.split("#")[0]).exists(), f"Broken relative link: {f.name} -> {target}")
    en, es = [(PAPER / "01_manuscript" / ("mycielski_theta_"+lang+".md")).read_text() for lang in ("en", "es")]
    displays = lambda s: re.findall(r'^\$\$\n(.*?)\n\$\$$',s,re.M | re.S)
    require(displays(en) == displays(es) and len(displays(en)) == 46, "Bilingual display equations")
    for directory, stem in [(PAPER/"01_manuscript", "mycielski_theta"),(FORMAL,"companion")]:
        for lang in ("en","es"):
            for ext in ("md","tex","pdf"):
                p=directory/(stem+"_"+lang+"."+ext)
                require(p.stat().st_size>1000, str(p))
                if ext == "pdf":
                    require(p.read_bytes().startswith(b"%PDF-"), p.name)

def check_freeze():
    archive = FORMAL / (VERSION + ".zip")
    checksum = (FORMAL / (archive.name+".sha256")).read_text().split()
    require(checksum == [digest(archive),archive.name], "Lean archive SHA-256")
    ci_dir = PAPER/"02_validation/lean"
    build = json.loads((ci_dir/"build.json").read_text())
    require(build["conclusion"] == "success" and build["axiom_queries"] == 76, "Lean CI evidence")
    with ZipFile(archive) as z, TemporaryDirectory() as temp:
        safe_names(z)
        for f in ("build.json","checking-axioms.log"):
            require(z.read(VERSION+"/validation/"+f) == (ci_dir/f).read_bytes(), f)
        z.extractall(temp)
        proof = Path(temp)/VERSION
        log = proof / "validation/checking-axioms.log"
        require(digest(log) == build["axiom_output_sha256"] and ".coneTransform_at_two'" in log.read_text(), "CI axiom log")
        subprocess.run([sys.executable, "reproduce.py", "--audit-log", str(log)], cwd=proof, check=True)

def check_records():
    checks=PAPER/"03_reproducibility/results"
    data=json.loads((checks/"verification.json").read_text())
    require(data["graph_programs"]==60 and data["matrices_verified_by_exact_inertia"]==120, "Exact matrix audit")
    require(data["regenerated_or_replayed_cli_certificates"]==44 and data["separated_heights"]==list(range(5)), "Certo replay")
    require(data["max_full_vs_scalar"]<2e-5 and data["max_layer_vs_scalar"]<2e-5, "SDP comparison")
    algebra=json.loads((checks/"algebra.json").read_text())
    require([h["quotient"] for h in algebra["horner"]]==[181,-31], "Horner")
    require(len(algebra["certo_polynomial_certificates"])==3, "Polynomial audit")
    heights=json.loads((checks/"height_summary.json").read_text())
    require(heights["total_rows"]==240 and heights["decimal_working_precision"]==220, "Height audit")
    editorial=json.loads((PAPER/"02_validation/editorial.json").read_text())
    for item in editorial["editions"]:
        matches=list(PAPER.glob("*/"+item["filename"]))
        require(len(matches)==1 and digest(matches[0])==item["sha256"] and not item["errors"], item["filename"])
    require(len(editorial["editions"])==4, "Four typeset editions")
    release=json.loads((ROOT/"publication/MYCIELSKI_RELEASE_AUDIT.json").read_text())
    # The audit record describes the preprint 1.0 release. CITATION.cff was updated afterwards
    # (repository relicensed under Apache-2.0), so compare with the copy frozen in the release archive.
    archive=ROOT/"archives"/ARCHIVE
    if archive.is_file():
        with ZipFile(archive) as z:
            frozen=hashlib.sha256(z.read("CITATION.cff")).hexdigest()
        require(release["cff_sha256"]==frozen, "CFF validation record (release archive)")
    else:
        require(release["cff_sha256"]==digest(ROOT/"CITATION.cff"), "CFF validation record")
    require(json.loads((ROOT/"PUBLICATION_INDEX.json").read_text())["status"]=="public-preprint", "Publication status")

def main():
    root_count=verify_manifest(ROOT, ROOT/"manifest_sha256.txt", True)
    paper_count=verify_manifest(PAPER, PAPER/"04_integrity/manifest_sha256.txt")
    check_documents()
    check_freeze()
    check_records()
    archive=ROOT/"archives"/ARCHIVE
    if archive.parent.exists() and any(archive.parent.iterdir()):
        require(archive.is_file(), "Missing distribution archive")
        require((archive.parent/(ARCHIVE+".sha256")).read_text().split()==[digest(archive),ARCHIVE], "Distribution SHA-256")
        # The archive is the frozen preprint 1.0 distribution. Its paper package must stay
        # byte-identical in the repository; root files (licensing, README, palomar/, workflows)
        # may evolve after the release and are covered by manifest_sha256.txt instead.
        prefix=PAPER.relative_to(ROOT).as_posix()+"/"
        with ZipFile(archive) as z:
            members=[m for m in safe_names(z) if m.startswith(prefix)]
            inventory={p.relative_to(ROOT).as_posix() for p in PAPER.rglob("*") if p.is_file()
                       and "__pycache__" not in p.parts}
            require(set(members)==inventory, "Distribution inventory (paper package)")
            for name in members:
                require(z.read(name)==(ROOT/name).read_bytes(), "Distribution differs: "+name)
    print(f"PASS: {root_count} root-manifest entries; {paper_count} preprint entries; bilingual documents, proof freeze and audit evidence.")

if __name__=="__main__":
    main()
