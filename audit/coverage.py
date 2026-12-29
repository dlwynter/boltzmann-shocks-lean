"""Check that the solution root reaches every local library source."""
from pathlib import Path
import hashlib
import re

ROOT = Path(__file__).resolve().parents[1]
libraries = ("Shock", "HardSpheres", "OAI")
files = {}
for name in libraries:
    for path in [ROOT / (name + ".lean"), *(ROOT / name).rglob("*.lean")]:
        files[".".join(path.relative_to(ROOT).with_suffix("").parts)] = path
imports = re.compile(r"^import\s+([\w.]+)", re.MULTILINE)


def local_closure(root):
    pending = [root]
    visited = set()
    while pending:
        name = pending.pop()
        if name in visited:
            continue
        visited.add(name)
        for dep in imports.findall(files[name].read_text()):
            if dep == "Challenge":
                raise SystemExit(f"{name} depends on the placeholder challenge")
            if dep.partition(".")[0] in libraries:
                pending.append(dep)
    return visited


analytic = local_closure("Shock.Gevrey.Analytic")
for module in ("Phase", "Slab", "Unweighted", "Uniform"):
    if "Shock.Gevrey." + module in analytic:
        raise SystemExit(f"Per-profile analyticity imports Shock.Gevrey.{module}")
print("Per-profile analyticity imports no translated phase or uniform recovery module.")
visited = local_closure("Shock")
missing = sorted(set(files) - visited)
if missing:
    raise SystemExit(f"Unreachable local modules {missing}")
for lib in libraries:
    print(lib, sum(k.partition(".")[0] == lib for k in visited))
challenge = (ROOT / "Challenge.lean").read_bytes()
if hashlib.sha256(challenge).hexdigest() != "8ed1ca1d9d3ccf23351f3361ad667bce7c5d99160e66b544b2b79d65608b7e5d":
    raise SystemExit("Approved statement changed")
statement = challenge.decode()
plain = (ROOT / "Shock/Plain.lean").read_text()
if any(not dep.startswith("Mathlib.") for dep in imports.findall(plain)):
    raise SystemExit("Unexpected dependency in the plain definitions")
if imports.sub("", statement.split("/-! ## Main theorems")[0]).strip() != imports.sub("", plain.split("end HardSphereShock")[0]).strip():
    raise SystemExit("Plain definitions changed")
headers = re.compile(r"^theorem (\w+[\s\S]*?) := by", re.MULTILINE)
targets = headers.findall(statement)
if len(targets) != 21 or [t.split()[0] for t in targets[-2:]] != ["gevrey_decay", "analytic_profile"]:
    raise SystemExit("Unexpected challenge target count")
# The approved extension follows the original two main and fourteen sanity targets.
sanity = headers.findall((ROOT / "Shock/Sanity.lean").read_text())
if len(sanity) != 14 or sanity != targets[2:16]:
    raise SystemExit("Sanity statement mismatch")
main = headers.findall((ROOT / "Shock/Solution.lean").read_text())
if len(main) != 7 or main != targets[:2] + targets[16:]:
    raise SystemExit("Main statement mismatch")
print("Root covers all library sources. Challenge digest, definitions and all 21 theorem headers match.")
