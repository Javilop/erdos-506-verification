#!/usr/bin/env python3
"""Rebuild a pinned Lean proof of Erdős 506 and check it against Formal Conjectures."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import time
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parent
PROJECT = json.loads((ROOT / "project.json").read_bytes())
N = PROJECT["number"]
REVIEW = f"Review{N}"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
SPACE = "(EuclideanSpace ℝ (Fin 2))"
HOSTS = ("https://github.com/leanprover-community/", "https://github.com/leanprover/")
FORBIDDEN = re.compile(
    r"(?<![\w.'])(?:sorry|admit|axiom|unsafe|opaque|native_decide|implemented_by|extern|"
    r"initialize|builtin_initialize|run_cmd|run_elab|run_meta|ofReduceBool|ofReduceNat|"
    r"#eval|#exit|IO|System|skipKernelTC)(?![\w'])")
OPTIONS = {"maxHeartbeats", "maxRecDepth", "linter.unnecessarySeqFocus"}
MAIN = "theorem erdos_506 (n : ℕ) (hn : 4 ≤ n) :"
LARGE = ("theorem erdos_506.variants.large_n (n : ℕ) (hn : 393 < n) :",
         "theorem erdos_506_large_n (n : ℕ) (hn : 393 < n) :")
LARGE_VALUE = "(n - 1).choose 2 + 1 - (n - 1) / 2"


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run(cwd, *args, capture=False):
    return sp.run(args, cwd=cwd, check=True, text=True,
                  stdout=sp.PIPE if capture else None).stdout


def git(cwd, *args):
    return run(cwd, "git", "--no-optional-locks", "-c", "advice.detachedHead=false",
               *args, capture=True).strip()


def retry(action):
    for attempt in range(3):
        try:
            return action()
        except (sp.CalledProcessError, OSError):
            if attempt == 2:
                raise
            time.sleep(10 * 2 ** attempt)


def checkout(path, url, revision):
    require(url.startswith("https://github.com/") and re.fullmatch("[0-9a-f]{40}", revision),
            "Only pinned public GitHub sources are expected")
    path.mkdir(parents=True)
    git(path, "init", "-q")
    git(path, "remote", "add", "origin", url)
    retry(lambda: git(path, "fetch", "-q", "--depth=1", "--no-tags", "origin", revision))
    git(path, "checkout", "-q", "--detach", revision)
    require(git(path, "rev-parse", "HEAD") == revision, f"Revision mismatch in {path.name}")
    require(not git(path, "status", "--porcelain"), f"Dirty checkout: {path.name}")
    print("Verified", url, revision)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def download(url, expected):
    def fetch():
        with urlopen(Request(url, headers={"User-Agent": "lean-source-review"}), timeout=80) as r:
            return r.read()
    data = retry(fetch)
    require(digest(data) == expected, f"Source mismatch at {url}")
    return data.decode()


def check_pins(upstream):
    files = {}
    for row in (ROOT / "sources.sha256").read_text().splitlines():
        h, name = row.split("  ", 1)
        p = upstream / name
        require(not p.is_symlink() and p.resolve().is_relative_to(upstream.resolve())
                and name not in files, "Invalid source path " + name)
        require(digest(p.read_bytes()) == h, f"Source mismatch {name}")
        files[name] = h
    return files


def strip_comments(text):
    # Lean block comments nest, so count their depth.
    out, depth, i = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif two == "--":
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "Unterminated comment")
    return "".join(out)


def screen(text, name):
    # A textual screen in addition to the kernel and axiom checks below.
    code = strip_comments(text)
    hit = FORBIDDEN.search(code)
    require(not hit, f"Unexpected token {hit and hit.group(0)} in {name}")
    for option in re.findall(r"\bset_option\s+([\w.]+)", code):
        require(option in OPTIONS, f"Unexpected option {option} in {name}")


def imports(text):
    return re.findall(r"^(?:(?:public|meta|private) )*import (?:all )?([\w.]+)\s*$", text, re.M)


def compact(text):
    return "".join(text.split())


def block(text, start, end):
    require(text.count(start) == 1, "Missing or repeated: " + start)
    return text.split(start, 1)[1].split(end, 1)[0]


def statement(text, start, answer):
    body = compact(block(text, start, ":= by"))
    require(body.endswith(compact(answer)), "Answer position after " + start)
    return body[:-len(compact(answer))]


def compare(fc, notation, upstream, review):
    require('notation "ℝ²" => EuclideanSpace ℝ (Fin 2)' in notation, "Meaning of ℝ²")
    fc = fc.replace("ℝ²", SPACE)
    upstream = upstream.replace("Point2", SPACE)
    count = "noncomputable def numCircles"
    target = compact(block(fc, count, "\n\n"))
    require(compact(block(review, count, "\n\n")) == target, "numCircles in the adapter")
    require(compact(block(upstream, count, "\n\n")) == target, "numCircles upstream")
    target = statement(fc, MAIN, "(erdos_506.answer n)")
    require(statement(review, MAIN, "(answer n)") == target, "Statement in the adapter")
    require(statement(upstream, MAIN, "(v1Target n)") == target, "Statement upstream")
    require(f"def erdos_506.variants.large_n.answer (n : ℕ) : ℕ := {LARGE_VALUE}\n" in fc,
            "Catalogue value for large n")
    require(statement(review, LARGE[1], f"({LARGE_VALUE})") ==
            statement(fc, LARGE[0], "(erdos_506.variants.large_n.answer n)"),
            "Large-n statement in the adapter")
    answer = block(review, "def answer (n : ℕ) : ℕ :=", "\n\n")
    require(compact(answer) == compact("if n = 6 then 8 else if n = 7 then 11 else if n = 8 "
                                       f"then 17 else {LARGE_VALUE}"), "Adapter answer")


def compare_controls(fc, notation, upstream, review):
    changes = [(3, "P.card = n ∧", "P.card = n + 1 ∧"), (3, "¬ Cospherical", "Cospherical"),
               (3, "3 ≤", "2 ≤"), (3, "IsLeast", "IsGreatest"), (3, "(answer n)", "(answer (n + 1))"),
               (2, "P.card = n ∧ ¬Collinear", "P.card = n ∧ Collinear"), (2, "Sphere Point2", "Set Point2"),
               (0, "Finset ℝ²", "Set ℝ²"), (1, "(Fin 2)", "(Fin 3)"), (3, "393 < n", "39 < n")]
    for i, a, b in changes:
        words = [fc, notation, upstream, review]
        require(a in words[i], "Control text absent: " + a)
        words[i] = words[i].replace(a, b, 1)
        try:
            compare(*words)
        except RuntimeError:
            continue
        raise RuntimeError("Missed altered text " + a)
    return len(changes)


def prepare(upstream):
    checkout(upstream, "https://github.com/" + PROJECT["repo"], PROJECT["commit"])
    repo = upstream / PROJECT["subdir"]
    pins = check_pins(upstream)
    require((repo / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
            "Different toolchain")
    manifest = json.loads((repo / "lake-manifest.json").read_bytes())
    packages = [{k: p[k] for k in ("name", "url", "rev")} for p in manifest["packages"]]
    require(packages == PROJECT["packages"], "Different package pins")
    require(all(p["url"].startswith(HOSTS) and re.fullmatch(r"\w+", p["name"]) for p in packages),
            "Unexpected package source")
    require([p["rev"] for p in packages if p["name"] == "mathlib"] == [PROJECT["mathlib"]],
            "Different Mathlib revision")
    lakefile = (repo / "lakefile.toml").read_text()
    require(not (repo / "lakefile.lean").exists() and "[[require]]" in lakefile and
            lakefile.count("name = ") == 3, "Unexpected Lake configuration")
    graph, external, todo = {}, set(), [PROJECT["root"]]
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        text = (repo / (name.replace(".", "/") + ".lean")).read_text()
        screen(text, name)
        deps = imports(text)
        external |= {d for d in deps if not d.startswith("Erdos506")}
        graph[name] = [d for d in deps if d.startswith("Erdos506")]
        todo.extend(graph[name])
    require(all(d == "Mathlib" or d.startswith("Mathlib.") for d in external),
            "Import outside Mathlib")
    require(len(graph) == PROJECT["modules"] and "Erdos506.Canonical" in graph,
            "Unexpected import closure")
    audit = (repo / "AxiomsAudit.lean").read_text()
    screen(audit, "AxiomsAudit")
    require(imports(audit) == [PROJECT["root"]], "Audit imports")
    expected = {"LICENSE", *(f"{PROJECT['subdir']}/{n}" for n in (
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "AxiomsAudit.lean"))}
    expected |= {f"{PROJECT['subdir']}/{m.replace('.', '/')}.lean" for m in graph}
    require(set(pins) == expected, "Pins do not match the import closure")
    require("Apache License" in (upstream / "LICENSE").read_text()[:200], "License")
    review = (ROOT / (REVIEW + ".lean")).read_text()
    screen(review, REVIEW)
    require(imports(review) == [PROJECT["root"]], "Review imports")
    require(re.findall(r"^#print axioms ([\w.]+)$", review, re.M) == PROJECT["reports"],
            "Report order")
    require(review.count("  fail_if_success\n    have _changed") == PROJECT["controls"],
            "Control count")
    url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{PROJECT['fc_commit']}/"
    fc, notation = (download(url + path, h) for path, h in PROJECT["fc_files"].items())
    upstream_text = (repo / "Erdos506/Canonical.lean").read_text()
    compare(fc, notation, upstream_text, review)
    controls = compare_controls(fc, notation, upstream_text, review)
    print(f"PASS {len(pins)} source hashes, {len(graph)} modules in the import closure, "
          f"package pins, statement comparison and {controls} altered-text controls")
    return repo, sorted(graph)


def reports(text, expected):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                      text)
    require([name for name, _ in rows] == expected and len(set(expected)) == len(expected),
            "Missing, duplicate or unexpected axiom report")
    for name, value in rows:
        actual = {v.strip() for v in value.split(",")} if value else set()
        require(actual <= STANDARD, f"Unexpected axioms for {name}: {sorted(actual)}")


def lean_file(repo, name, strict):
    flags = ["-DwarningAsError=true"] if strict else []
    result = sp.run(["lake", "env", "lean", *flags, "-Dformat.width=1000000", name + ".lean"],
                    cwd=repo, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    print(result.stdout)
    require(result.returncode == 0 and "error:" not in result.stdout, "Lean failed on " + name)
    require("declaration uses 'sorry'" not in result.stdout, "sorry in " + name)
    return result.stdout


def build(upstream, repo, modules):
    version = run(ROOT, "lean", "--version", capture=True)
    require(PROJECT["lean_commit"] in version and f"version {PROJECT['lean_version']}," in version,
            "Lean version")
    print(version)
    for pkg in PROJECT["packages"]:
        checkout(repo / ".lake" / "packages" / pkg["name"], pkg["url"], pkg["rev"])
    retry(lambda: run(repo, "lake", "exe", "cache", "get"))
    start = time.time()
    run(repo, "lake", "build", PROJECT["root"])
    print(f"PASS lake build {PROJECT['root']} in {(time.time() - start) / 60:.1f} minutes")
    check_pins(upstream)
    for pkg in PROJECT["packages"]:
        path = repo / ".lake" / "packages" / pkg["name"]
        require(git(path, "rev-parse", "HEAD") == pkg["rev"] and
                not git(path, "status", "--porcelain", "--untracked-files=no"),
                "Edited dependency " + pkg["name"])
    lib = repo / ".lake" / "build" / "lib" / "lean"
    built = {str(p.relative_to(lib))[:-len(".olean")].replace(os.sep, ".")
             for p in lib.rglob("*.olean")}
    require(set(modules) <= built, "A module of the import closure was not built")
    print(f"PASS {len(modules)} upstream modules compiled")
    audit = (repo / "AxiomsAudit.lean").read_text()
    names = re.findall(r"^#print axioms ([\w.]+)$", audit, re.M)
    require(len(names) == PROJECT["author_reports"], "Author audit size")
    reports(lean_file(repo, "AxiomsAudit", True), names)
    print(f"PASS {len(names)} axiom reports of the author's audit")
    target = repo / (REVIEW + ".lean")
    require(not target.exists(), "Review file name already used upstream")
    shutil.copyfile(ROOT / (REVIEW + ".lean"), target)
    text = lean_file(repo, REVIEW, False)
    reports(text, PROJECT["reports"])
    for bad in ["", text.replace("propext", "sorryAx", 1),
                text.replace("Quot.sound", "Erdos506.helper", 1)]:
        try:
            reports(bad, PROJECT["reports"])
        except RuntimeError:
            continue
        raise RuntimeError("Bad axiom report accepted")
    print(f"PASS {len(PROJECT['reports'])} adapter axiom reports, "
          f"{PROJECT['controls']} rejected targets, three negative report checks")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="compare texts without running Lean")
    args = parser.parse_args()
    work = ROOT / ".work"
    work.mkdir()
    os.environ.pop("LEAN_PATH", None)
    upstream = work / "upstream"
    repo, modules = prepare(upstream)
    if args.sources_only:
        print("Source checks only. Lean has not been run.")
        return
    build(upstream, repo, modules)
    print("PASS all checks")


if __name__ == "__main__":
    main()
