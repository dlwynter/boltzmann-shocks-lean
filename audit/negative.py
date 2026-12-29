"""Challenge the real audit with two separately compiled, temporary roots."""
from pathlib import Path
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
source = (root / "Shock.lean").read_text(encoding="utf-8")
library = root / ".lake/build/lib/lean"
cases = [
    ("axiom", "axiom InjectedAxiom : False", "Local axiom InjectedAxiom"),
    ("placeholder", "theorem InjectedHole : False := by sorry",
     "Unexpected transitive axiom sorryAx in InjectedHole"),
]
for label, probe, expected in cases:
    with tempfile.TemporaryDirectory(prefix="shock-negative-") as tmp:
        work = Path(tmp)
        (work / "Shock.lean").write_text(source + "\n" + probe + "\n", encoding="utf-8")
        # Use the real dependencies but keep the test root and its compiled copy temporary.
        (work / "Shock").symlink_to(library / "Shock", target_is_directory=True)
        subprocess.run(["lean", "-DautoImplicit=false", "-o", "Shock.olean", "Shock.lean"],
                       cwd=work, check=True)
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        proc = subprocess.run(["lean", str(root / "audit/Verify.lean")], cwd=work,
                              env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode == 0 or expected not in proc.stdout:
            raise SystemExit(f"Unexpected audit result for {label}\n{proc.stdout}")
        print(f"Negative test rejected {label} as expected. {expected}", flush=True)
