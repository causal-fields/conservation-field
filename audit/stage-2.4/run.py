"""Run Stage 2.4 measurements in an isolated Go module copy."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULE = HERE.parents[1] / "go-proto"
CONTROLS = (
    "PermanentDiskBurnContracts",
    "CascadingWriteOffContingentRetry",
    "FreezePreventsInFlightOversell",
    "ContingentSalesIsolatedOnCascadingFailure",
    "FreezeClearsHealingOnRebootedSurvivor",
    "MajorityWriteOffRejectsMinorityAndRetiredPadding",
)
CASES = [
    ("Control", CONTROLS, 0, ()),
    ("C1", ("SurvivorProofCoverage",), 1, (
        "--- PASS: TestSurvivorProofCoverage/proofs_4 ",
        "--- FAIL: TestSurvivorProofCoverage/proofs_3 ",
        "total=100, initial=100", "total=101, initial=100",
        "consumption exceeds initial quota by 1\n",
    )),
    ("C2", ("RecipientAgreement",), 1, (
        "--- PASS: TestRecipientAgreement/split_false ",
        "--- FAIL: TestRecipientAgreement/split_true ",
        "total=60, initial=60", "total=80, initial=60",
        "consumption exceeds initial quota by 20\n",
    )),
    ("C3", ("ReleaseHistorySize",), 0, tuple(
        f"cycles={count} avail=[1 1] backlog=0 Orders={count} Released={count} "
        for count in (1, 32, 128)
    ) + ("after restart and retry ID 1: consumed=[128 128] returned=[128 128] Orders=128 Released=128",)),
]


def main():
    env = dict(os.environ, GOWORK="off", GOFLAGS="-buildvcs=false")
    print(subprocess.check_output(["go", "version"], text=True, env=env).strip())
    matched = True
    with tempfile.TemporaryDirectory() as temp:
        module = Path(temp) / "go-proto"
        shutil.copytree(MODULE, module, ignore=shutil.ignore_patterns(".field-test-*"))
        for label, names, expected, markers in CASES:
            if label == "C1":
                for probe in HERE.glob("*_test.go.txt"):
                    shutil.copyfile(probe, module / probe.stem)
            pattern = "^Test(" + "|".join(names) + ")$"
            cmd = ["go", "test", "-race", "-count=1", "-v", "-run", pattern, "."]
            print(f"\n[{label}]", *cmd, flush=True)
            result = subprocess.run(cmd, cwd=module, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end="")
            outcome = "PASS" if expected == 0 else "FAIL"
            required = list(markers) + [f"--- {outcome}: Test{name} " for name in names]
            ok = (result.returncode == expected and "WARNING: DATA RACE" not in result.stdout
                  and all(marker in result.stdout for marker in required))
            print(f"[{label}] exit={result.returncode} baseline_match={ok}")
            matched &= ok
    print(f"all_baseline_observations_matched={matched}")
    return 0 if matched else 1


if __name__ == "__main__":
    sys.exit(main())
