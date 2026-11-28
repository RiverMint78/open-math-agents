"""Use under 'lake env python' in the pinned formal-conjectures checkout."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", nargs="?", choices=("TriangleMarks", "TriangleFive"),
                        default="TriangleMarks")
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    lean = shutil.which("lean")
    if lean is None:
        raise SystemExit("Lean was not found in the current Lake environment")
    # Resolve the executable while the pinned checkout is the working directory.
    # Elan's proxy otherwise selects its toolchain again in the scratch directory.
    prefix = subprocess.check_output([lean, "--print-prefix"], text=True).strip()
    executable = Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        package = scratch / "Conway99"
        package.mkdir()
        for name in ("TriangleMixing.lean", args.proof + ".lean"):
            shutil.copyfile(source / name, package / name)
        env = os.environ.copy()
        paths = [str(scratch)]
        paths.extend(str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p)
        env["LEAN_PATH"] = os.pathsep.join(paths)
        subprocess.run([executable, "-j", "1", "-o", "Conway99/TriangleMixing.olean",
                        "Conway99/TriangleMixing.lean"], cwd=scratch, env=env, check=True)
        subprocess.run([executable, "-j", "1", f"Conway99/{args.proof}.lean"],
                       cwd=scratch, env=env, check=True)
