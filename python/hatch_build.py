"""Puts the program `check` and the licences of what is inside it into the package. Needs Lean."""
import pathlib, shutil, subprocess
from hatchling.builders.hooks.plugin.interface import BuildHookInterface
from packaging.tags import platform_tags

ROOT = pathlib.Path(__file__).resolve().parent.parent


class BuildHook(BuildHookInterface):
    def initialize(self, version, build_data):
        subprocess.run(["lake", "build", "--wfail", "check"], cwd=ROOT, check=True)
        program = ROOT / ".lake/build/package/check"
        program.parent.mkdir(exist_ok=True)
        shutil.copy(ROOT / ".lake/build/bin/check", program)
        subprocess.run(["strip", program], check=True)
        lean = pathlib.Path(subprocess.run(["lean", "--print-prefix"], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip())
        build_data["force_include"] |= {
            str(program): "govlean/bin/check",
            str(ROOT / "LICENSE"): "govlean/licenses/LICENSE",
            str(lean / "LICENSE"): "govlean/licenses/lean/LICENSE",
            str(lean / "LICENSES"): "govlean/licenses/lean/LICENSES",  # GMP and others that Lean links
            str(ROOT / "python/licenses"): "govlean/licenses/lean",  # what Lean links and does not list there
        }
        # The program works with any Python, but only on the kind of system that built it.
        build_data["tag"] = f"py3-none-{next(platform_tags())}"
