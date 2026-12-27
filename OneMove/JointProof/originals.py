"""Run the three unaltered sets of checks in separate, fresh build directories.

Archive files are the original working-tree bytes. The only runtime edits to
the verifiers are single-thread Lean flags and R18 warnings-as-errors.
"""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
LOCK = "78e9f260823530959823a60335dddb2895046a1d9e5640792695fecc827b92fe"
VERSION = "Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)"
ARCHIVES = {
    "R16": "f467c61d4ff8a5294f584eb5645641304e7237facaa0fec0248c1bb1f1504b13",
    "R18": "a3de30dda4817d6b7c13be32372b90f5050dffd20e4b0eef9524961880e3f813",
    "R30": "9227d06d7de021395243341d67d8088d67b9d8b4471e43ba2b7d707ee2f0cfc0",
}
EXPECTED = {
    "R16": ("Checked 107 public theorem reports.", "replaying PureGame with --fresh",
            "PASS | 14 modules + Audit.lean + fresh kernel replay"),
    "R18": ("PASS: 51 public theorems and 2 definitions.", "replaying Results with --fresh",
            "PASS: fresh replay of Results and its transitive imports."),
    "R30": ("PASS Results | 69 public theorems and 45 definitions | 0 prior declarations",
            "replaying Results with --fresh", "PASS Results | fresh kernel replay of import closure",
            "PASS Compare | 6 public theorems and 2 definitions | 8 prior declarations",
            "replaying Compare with --fresh", "PASS Compare | fresh kernel replay of import closure",
            "PASS all source compilation, type and axiom reports, and both kernel replays"),
}


def check(test, msg):
    if not test:
        raise RuntimeError(msg)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def manifest(d, files):
    return "".join(digest(d / f) + "  " + f + "\n" for f in sorted(files)).encode()


def verify_archive(label, d):
    names = [f.relative_to(d).as_posix() for f in d.rglob("*") if f.is_file()]
    check(hashlib.sha256(manifest(d, names)).hexdigest() == ARCHIVES[label], "Archive " + label)
    return len(names)


def verify_tools():
    lean = Path(shutil.which("lean")).resolve()
    prefix = lean.parent.parent
    check(Path(shutil.which("leanchecker")).resolve() == lean.parent / "leanchecker.exe", "checker path")
    lock = ROOT / "toolchain.sha256"
    check(digest(lock) == LOCK, "Unexpected toolchain lock")
    files = ["bin/lean.exe", "bin/leanchecker.exe"]
    files += [f.relative_to(prefix).as_posix() for f in lean.parent.glob("*.dll")]
    files += [f.relative_to(prefix).as_posix() for f in (prefix / "lib/lean").rglob("*")
              if f.is_file() and f.name.endswith((".olean", ".olean.private", ".olean.server", ".ir"))]
    check(len(files) == 10366 and manifest(prefix, files) == lock.read_bytes(), "Tool mismatch")
    return len(files)


def modify_flags(label, script):
    old, new, count = {
        "R16": (b"run('lean','-DwarningAsError=true'", b"run('lean','-j1','-DwarningAsError=true'", 2),
        "R18": (b'run("lean", "-o"', b'run("lean", "-j1", "-DwarningAsError=true", "-o"', 1),
        "R30": (b'run("lean", "-DwarningAsError=true"', b'run("lean", "-j1", "-DwarningAsError=true"', 2),
    }[label]
    data = script.read_bytes()
    check(data.count(old) == count, "Changed CLI in " + label)
    script.write_bytes(data.replace(old, new))
    check(script.read_bytes().replace(new, old) == data, "Runtime edit " + label)


def main():
    sys.stdout.reconfigure(encoding="utf8", line_buffering=True)
    work = Path(sys.argv[1]).resolve()
    check(not work.is_relative_to(ROOT), "Use a build directory outside the source root")
    logs = work / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    inputs = {tag: verify_archive(tag, ROOT / "Archive" / tag) for tag in ARCHIVES}
    print("Archive files verified", inputs)
    tools = verify_tools()
    print("Verified toolchain files", tools)
    env = {k: v for k, v in os.environ.items() if not k.upper().startswith(("LEAN_", "NODE_", "PYTHON"))}
    env.update(LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    for label in ARCHIVES:
        stage = Path(tempfile.mkdtemp(dir=work, prefix=label + "-"))
        arch = ROOT / "Archive" / label
        pkg = stage / "src"
        shutil.copytree(arch, pkg)
        verify_archive(label, pkg)
        tmp = stage / "temp"
        tmp.mkdir()
        env.update(TEMP=str(tmp), TMP=str(tmp), TMPDIR=str(tmp))
        entry = "verify.mjs" if label == "R16" else "verify.py"
        modify_flags(label, pkg / entry)
        cmd = ["node", entry] if label == "R16" else [sys.executable, "-B", "-X", "utf8", entry]
        if label == "R30":
            shutil.copytree(ROOT / "Archive/R18", stage / "legacy")
            verify_archive("R18", stage / "legacy")
            cmd += ["--legacy", str(stage / "legacy")]
        filename = logs / (label + ".log")
        print("Running", label, stage)
        t0 = time.monotonic()
        with filename.open("wb") as log:
            def emit(s):
                log.write((s + "\n").encode())
                log.flush()
            emit(label + " | isolated empty builds, LEAN_NUM_THREADS=1, -j1 -DwarningAsError=true")
            emit("Verified toolchain files: %d | toolchain.sha256 SHA-256 %s" % (tools, LOCK))
            for tag, n in inputs.items():
                emit("%s | verified %d files | sorted path manifest SHA-256 %s" % (tag, n, ARCHIVES[tag]))
            emit("Archive verifier SHA-256 " + digest(arch / entry))
            emit("Runtime verifier SHA-256 " + digest(pkg / entry))
            emit("$ " + subprocess.list2cmdline(cmd))
            p = subprocess.run(cmd, cwd=pkg, env=env, stdout=log, stderr=subprocess.STDOUT)
            emit("Verifier exit %d | elapsed %.2fs" % (p.returncode, time.monotonic() - t0))
            p.check_returncode()
        out = filename.read_text(encoding="utf8")
        for marker in (VERSION,) + EXPECTED[label]:
            check(out.count(marker) == 1, label + " missing or duplicate " + marker)
        check(not re.search(r"\b(?:warning|error):", out), label + " diagnostic")
        calls = re.findall(r"^\$ lean (?!-[-]version)(.*)$", out, re.M)
        check(len(calls) == {"R16": 15, "R18": 13, "R30": 36}[label] and
              all(c.startswith("-j1 -DwarningAsError=true ") for c in calls), label + " Lean calls")
        verify_archive(label, arch)
        print("PASS", label, len(calls), "Lean compile/audit calls")


if __name__ == "__main__":
    main()
