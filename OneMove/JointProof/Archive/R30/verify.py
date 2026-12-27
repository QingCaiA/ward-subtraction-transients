"""Fresh compilation, public statement and assumption audit, and kernel replay."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CORE = """Data Nim Rows Wave Step Initial Growth Caps Stable Transfer Formula
Primitive Onset Arithmetic Scale Delay Periods Pulse Restrictions Inverse
Identification Sampling Results""".split()
LEGACY = "Basic Period Expansion Coverage Game Sharp Classification Maki Recognition Prefixes".split()
URL = "https://github.com/QingCaiA/subtraction-intervals.git"
REV = "2c354f5fbae4824e0779736646f04a87c36da093"
ALLOW = {"propext", "Quot.sound", "Classical.choice"}
parser = argparse.ArgumentParser()
parser.add_argument("--legacy", type=Path, help="offline copy of subtraction-intervals")
parser.add_argument("--core-only", action="store_true", help="skip the cross-project comparison")
parser.add_argument("--record", action="store_true", help="replace verification.txt after a full pass")
opts = parser.parse_args()
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
log = []


def check(test, message):
    if not test:
        raise SystemExit(message)


def report(s):
    log.append(s)
    print(s)


def run(*cmd):
    report("$ " + " ".join(cmd))
    p = subprocess.run(cmd, cwd=build, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8")
    out = p.stdout.rstrip()
    if out:
        report(out)
    report(f"exit {p.returncode}")
    check(p.returncode == 0 and not re.search(r"\b(warning|error):", out), "Check failed")
    return out


def stage(module, source, expected=None):
    name = module + ".lean"
    raw = (source / name).read_bytes().replace(b"\r\n", b"\n")
    digest = hashlib.sha256(raw).hexdigest()
    if expected is not None:
        check(digest == expected, f"Dependency changed: {name}")
    report(digest + "  " + name)
    text = raw.decode("utf-8")
    check(not re.search(r"\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|extern|implemented_by"
                        r"|run_tac|run_cmd|trustCompiler|set_option\s+debug\.\w+)\b", text),
          "Unexpected construct in " + name)
    (build / name).write_bytes(raw)
    return text


def compile_one(module):
    run("lean", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean")


def audit(modules, target):
    items = []
    for module in modules:
        prefix = "Ward." if module in ("Nim", "Primitive") else "Ward.Params."
        for kind, name in re.findall(r"^(theorem|def|abbrev|noncomputable def) (\w+)",
                                     sources[module], re.M):
            items.append((kind, prefix + name))
    names = [name for _, name in items]
    if target == "Compare":
        old = ["Band.sg", "Band.sg_iff"] + ["Band.Params." + s for s in
            "band_pos band_sg period_pos outcome_period_iff grundy_period_iff triple_break".split()]
        names += old
    script = "import " + target + "\n" + "".join(
        f"#check {name}\n#print axioms {name}\n" for name in names)
    filename = "Audit" + target + ".lean"
    (build / filename).write_bytes(script.encode())
    out = run("lean", "-DwarningAsError=true", filename)
    audited = []
    for name, ax in re.findall(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$",
                               out, re.M):
        check(not ax or set(ax.split(", ")) <= ALLOW, f"Unexpected dependency for {name}: {ax}")
        audited.append(name)
    check(audited == names and len(set(names)) == len(names), "Incomplete axiom report")
    count = sum(k == "theorem" for k, _ in items)
    report(f"PASS {target} | {count} public theorems and {len(items)-count} definitions"
           f" | {len(names)-len(items)} prior declarations | allowed {sorted(ALLOW)}")
    out = run("leanchecker", "--fresh", "--verbose", target)
    check("replaying " + target + " with --fresh" in out, "Missing replay confirmation")
    report(f"PASS {target} | fresh kernel replay of import closure")


with tempfile.TemporaryDirectory(prefix="ward-check-") as tmp:
    build = Path(tmp)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(build)
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_SRC_PATH", None)
    env["GIT_TERMINAL_PROMPT"] = "0"
    shutil.copyfile(ROOT / "lean-toolchain", build / "lean-toolchain")
    check("version 4.36.0," in run("lean", "--version"), "Expected Lean 4.36.0")
    check({p.stem for p in ROOT.glob("*.lean")} == set(CORE + ["Compare"]), "Module inventory changed")
    report("Independent three-move proof. SHA-256 uses LF line endings.")
    sources = {m: stage(m, ROOT) for m in CORE}
    for m in CORE:
        compile_one(m)
    audit(CORE, "Results")
    if not opts.core_only:
        report("Comparison dependency " + URL + " @ " + REV)
        dep = opts.legacy
        if not dep:
            run("git", "init", "-q", "legacy")
            run("git", "-C", "legacy", "fetch", "-q", "--depth=1", URL, REV)
            run("git", "-C", "legacy", "checkout", "-q", "--detach", REV)
            dep = build / "legacy"
        hashes = {f: h for h, f in (line.split() for line in
                  (ROOT / "legacy.sha256").read_text().splitlines() if line.strip())}
        for m in LEGACY:
            stage(m, dep, hashes[m + ".lean"])
            compile_one(m)
        sources["Compare"] = stage("Compare", ROOT)
        compile_one("Compare")
        audit(["Compare"], "Compare")
        report("PASS all source compilation, type and axiom reports, and both kernel replays")
        if opts.record:
            (ROOT / "verification.txt").write_bytes(("\n".join(log) + "\n").encode("utf-8"))
