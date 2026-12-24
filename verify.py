"""Verify the distributed files and repeat the sloped-layer and projective checks. No network access."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
FILES = {".gitattributes", "README.md", "sloped-families.tex", "sloped-families.pdf",
         "Fibres.lean", "check.py", "examples.py", "checks.txt", "verify.py",
         "mixed/README.md", "mixed/Pattern.lean", "mixed/cubic.py",
         "mixed/mixed-quadratics.pdf", "mixed/mixed-quadratics.tex",
         "mixed/rows.py", "mixed/shifted.py",
         "projective/README.md", "projective/projective.tex", "projective/projective.pdf",
         "projective/projective.py", "projective/checks.txt"}


def main():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ", 1)
        if name not in FILES or name in seen:
            raise SystemExit(f"Unexpected manifest entry {name}")
        seen.add(name)
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Checksum mismatch for {name}")
    if seen != FILES:
        raise SystemExit(f"Incomplete manifest, missing {sorted(FILES - seen)}")
    print(f"Verified {len(seen)} file hashes")
    outputs = []
    for script in ("check.py", "examples.py"):
        result = subprocess.run([sys.executable, "-B", script], cwd=ROOT, check=True,
                                capture_output=False, stdout=subprocess.PIPE,
                                text=True, encoding="utf-8")
        outputs.append(result.stdout)
        print(f"Finished {script}")
    if "".join(outputs) != (ROOT / "checks.txt").read_text(encoding="utf-8"):
        raise SystemExit("Output differs from checks.txt. Compare the scripts individually.")
    print("Both sloped-layer transcripts match.")
    projective = ROOT / "projective"
    output = subprocess.check_output([sys.executable, "-B", "projective.py"], cwd=projective,
                                     text=True, encoding="utf-8")
    if output != (projective / "checks.txt").read_text(encoding="utf-8"):
        raise SystemExit("Projective output differs from projective/checks.txt.")
    print("Projective transcript matches. See mixed/README.md for the quadratic checks.")


if __name__ == "__main__":
    main()
