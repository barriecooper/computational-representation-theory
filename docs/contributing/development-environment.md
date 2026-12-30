# Lean development environment

[Issue #233](https://github.com/barriecooper/computational-representation-theory/issues/233) commissions this repository-owned configuration. The [Lean toolchain](../../lean/lean-toolchain) and [Lake manifest](../../lean/lake-manifest.json) specify the dependencies. [Mathlib cache roots](../../scripts/mathlib-cache-roots.txt) are shared by local setup and hosted CI. When Lean imports change, check whether their transitive dependencies are covered by these roots, update the shared list as needed, and verify acquisition and build from fresh state.

## Linux quick start

From the checkout root, run the following.

```bash
scripts/lean-dev setup
scripts/lean-dev verify
```

The scripts find the Lean package relative to their own location, including in a checkout path containing spaces. Automatic bootstrap supports Linux x86_64 with Bash, Git, curl, tar, sha256sum, mktemp, standard Unix utilities and a writable checkout and state. Use a platform with Lean and Mathlib binary support and a C toolchain for Lake's native builds. On other platforms, provide a working Elan installation for the pinned Lean release before setup. Other platforms have yet to be verified.

- `setup` installs checksum-verified Elan when needed, installs the pinned toolchain and fetches missing Mathlib artifacts. It prepares dependencies for a separate CRT build. Lake validates the root targets without building them after acquisition and skips acquisition when the warmed targets pass the same check. `cache` explicitly runs the same targeted acquisition used in CI.
- `verify` checks tracked source layout, incrementally builds the library and audit, checks the audit and both benchmark sources with warnings as errors, builds both benchmark modules, and runs the isolated assurance fixtures. It checks the toolchain file and manifest against HEAD before and after. Hosted CI runs this entry point after checking out the exact head and fetching the pinned cache.
- `audit-tests` runs only the assurance fixtures using the pinned toolchain. See the [verification coverage and boundaries](README.md#lean-assurance-coverage).
- `check` checks the committed pins, selected toolchain and representative artifact presence. These artifacts can come from an older revision. Lake checks their freshness during a build.
- `exec` runs a command in the Lean package after checking the committed pins and confirming the toolchain is installed. Use `scripts/lean-dev exec lake build` for an incremental build and `scripts/lean-dev exec bash` for an interactive shell there. Plain `lean` and `lake` in a separate shell require the Elan shim directory on that shell's PATH.

Setup and subsequent invocations use the same `ELAN_HOME` (default `$HOME/.elan`) and `MATHLIB_CACHE_DIR` (default `${XDG_CACHE_HOME:-$HOME/.cache}/mathlib`). Supply absolute paths for overrides. Save overrides in the calling environment for subsequent shells. Lake retains unpacked dependency and project artifacts in `lean/.lake`; the Mathlib cache directory holds downloaded archives. Keep all three locations across tasks when available. The wrappers unset inherited `LEAN_PATH`.

## Codex install and start

Mount the repository at `/workspace/computational-representation-theory`, enable package manager domains, and add `cache.mathlib.org` to the allowlist. The historical base image identifier is unknown. Choose a Linux x86_64 image with the prerequisites above. A fresh environment requires network access for the Elan and Lean releases and for the pinned package and cache downloads. Elan 4.5.0 fetches Lean release metadata from `release.lean-lang.org`. If the environment blocks that host, report the blocker and obtain approval for any allowlist change before retrying the automatic install. An existing trusted installation of the exact pin can be used with the same scripts.

For the default mount and a persistent user home, provision the snapshot with this install command. Setup prepares dependencies, then verification builds and checks CRT before the first task. The script logs separate timings for acquisition and the build and verification steps.

```bash
/workspace/computational-representation-theory/scripts/lean-dev setup &&
  /workspace/computational-representation-theory/scripts/lean-dev verify
```

For installs where the home is ephemeral, configure persistent absolute `ELAN_HOME` and `MATHLIB_CACHE_DIR` in the environment shared by install and tasks. Keep the checkout and its `lean/.lake` if the platform supports persisting them. The ordinary Linux entrypoint does not depend on `/workspace`.

Use the following start skill text.

> Use the task's existing checkout and preserve its revision and local changes. Check [space and warm starts](#space-and-warm-starts) before copying or repairing state. From its root run `scripts/lean-dev check`. If state is incomplete, run `scripts/lean-dev setup` and `scripts/lean-dev verify` as the explicit repair. Retain Elan, the Mathlib cache and `lean/.lake` across tasks. Use `scripts/lean-dev exec lake build` to check freshness or build after changes. Report repair and build times separately.

For a pinned task, configure the mount to the task commit before installation, confirm `git rev-parse HEAD`, then run that commit's scripts. Before merge, the researcher can test independently by provisioning a disposable environment at the exact PR head and running setup, verify, a repeated setup, and check in a separate shell. Use an independent checkout at the PR head when the task checkout must stay at another revision. A historical revision without these scripts uses its historical instructions. Compare timings and record the verified SHA and cache paths before replacing the existing configuration.

## Retry the automatic bootstrap independently

The initial blank Codex test received HTTP 403 from Elan’s release metadata endpoint, `https://release.lean-lang.org`. The minimal proposed allowlist addition is exactly `release.lean-lang.org`, subject to researcher approval. Retain the package-manager preset and the existing `cache.mathlib.org` grant. The successful steps used GitHub for the package clones and releases, including the `release-assets.githubusercontent.com` redirect, and `cache.mathlib.org` for the Mathlib cache. No additional denied host was observed during the isolated run with a preinstalled Lean release. End-to-end automatic installation under the proposed policy and independent fresh Codex verification are pending.

In a disposable Linux x86_64 Codex environment, mount the exact PR head at the standard path with an empty `lean/.lake`. Apply the proposed host grant only after approval. Run the following in the install phase, with `EXPECTED_PR_HEAD` set to the full reviewed SHA. Choose unused state paths, persist those settings into the task environment, and run the final two commands in a separate task shell.

```bash
cd /workspace/computational-representation-theory
export ELAN_HOME=/workspace/crt-bootstrap-test/elan
export MATHLIB_CACHE_DIR=/workspace/crt-bootstrap-test/mathlib-cache
test "$(git rev-parse HEAD)" = "${EXPECTED_PR_HEAD:?Set the reviewed PR head SHA}" &&
  test ! -e lean/.lake &&
  test ! -e "$ELAN_HOME" &&
  test ! -e "$MATHLIB_CACHE_DIR" &&
  time scripts/lean-dev setup &&
  time scripts/lean-dev verify
```

```bash
cd /workspace/computational-representation-theory
export ELAN_HOME=/workspace/crt-bootstrap-test/elan
export MATHLIB_CACHE_DIR=/workspace/crt-bootstrap-test/mathlib-cache
time scripts/lean-dev check && time scripts/lean-dev setup
```

## Migration and rollback

Keep your existing installation and cache paths during evaluation. For a workspace using the historical paths below, set these exports in both the Codex install environment and the start skill before running the commands above.

```bash
export ELAN_HOME=/workspace/.computational-representation-theory/elan
export MATHLIB_CACHE_DIR=/workspace/.computational-representation-theory/mathlib-cache
```

Setup installs the pinned release through Elan if it is missing. Existing Elan-linked toolchains can continue to be used if they have the exact pinned name and are trusted. For a legacy standalone snapshot, use the old environment for historical tasks or install the pinned toolchain into a separate Elan home for comparison. Keep the historical installation until acceptance. To roll back, restore the previous Codex install command and start skill and their original path settings. Existing paths and checkout artifacts remain available.

If the toolchain or cache is damaged, retry with new absolute state paths and a separate clone at the same commit, preserving the existing paths for diagnosis. Compare checkout SHA, pins, source build, strict audit and benchmark checks. Record download, cold compilation, warm startup and incremental verification separately. Hosted CI independently checks the exact PR head using the committed workflow.

## Space and warm starts

Work at the requested revision in a private checkout. Keep one writable Lake build per active checkout. Do not run two writers against the same build or package state. A trusted, already prepared snapshot can save the cost of downloading Lean, expanding upstream packages and compiling unchanged project modules. Keep it in place when it belongs to this checkout. An independent release qualification still starts from a [clean candidate](release-readiness.md#candidate-checks).

From the root, check the shell’s [state paths](#migration-and-rollback), especially if the account or home directory changed. The following inspection needs Python 3 and Git. With no command the [resource helper](../../scripts/crt-resources) only reads state. It measures the filesystem of the nearest existing ancestor of the build path. Check separate volumes individually.

```bash
git status --short --branch
scripts/crt-resources
scripts/crt-resources --volume "${TMPDIR:-/tmp}"
du -shL lean/.lake/build lean/.lake/packages
du -sh "${ELAN_HOME:-$HOME/.elan}" "${MATHLIB_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/mathlib}"
```

Missing directories are normal before installation. Count linked targets once. A linked compiler may be outside the Elan directory. On a prepared machine use `scripts/lean-dev exec lean --print-prefix` to locate it. File totals can include inherited layers and shared files. Free bytes on the writable volume determine whether another copy fits.

For a fresh CRT build **with dependencies already prepared**, budget at least 2 GiB free for the project and another 512 MiB for a full reference and temporary output with the generator installed. Allow more for other work, growth or a clean installation. These are planning margins from [the fresh build](https://github.com/barriecooper/computational-representation-theory/issues/474#issuecomment-8216709367) and [the efficiency pilot](https://github.com/barriecooper/computational-representation-theory/issues/480), not guaranteed bounds or mandatory thresholds for incremental work. For example, `scripts/crt-resources --min-free-mib 2560 --min-ram-mib 4096` fails before starting any supplied command if either estimate is insufficient. Recheck during a long run. Memory-backed scratch also consumes RAM and can disappear between commands. Do not copy the entire build there as a routine startup step. When short on space, preserve the original state and use a larger private volume or request a larger snapshot.

### Older trusted snapshot, newer sources

Before using inherited products check the producer revision, OS and architecture, exact compiler and Lake version, dependencies, configuration and build options. Only reuse products from a trusted producer in a compatible environment. Never use PR artifacts to seed main or deployment. A name, timestamp or trace does not authenticate a cache. If provenance is unknown, compatibility differs or restore fails, preserve the suspect copy and prepare a separate fresh checkout. Do not mix a partial restore into a working build.

After the checkout has been prepared at the requested SHA, compare the actual producer commit with the new tree. Set `producer` to the full known SHA. Stop on a configuration difference. Review the source delta to decide what to build first.

```bash
set -e
git diff --exit-code "${producer:?set the trusted producer SHA}" -- \
  lean/lean-toolchain lean/lake-manifest.json lean/lakefile.toml scripts/mathlib-cache-roots.txt
git diff --stat "$producer" -- lean/CRT.lean lean/CRT
scripts/lean-dev check
```

A successful check establishes presence. For an optional freshness diagnostic run `scripts/lean-dev exec lake --no-build build`. Inspect a failure. Out-of-date targets need an incremental build. For missing upstream products use the documented setup procedure. Do not fetch again on every warm start. For example, during edits and then on frozen inputs run

```bash
scripts/crt-resources -- scripts/lean-dev exec lake build CRT.Algebraic.Observation.TiltDecision
scripts/crt-resources -- scripts/lean-dev verify
```

Use the relevant module for your edit. If a preview is useful, [choose a reference mode](../../Explorations/README.md#build-the-local-reference) that contains the result. A targeted build or smaller preview cannot discharge the final checks. The full verifier runs the audit, benchmark checks and failure controls even on a warm tree.

When a second checkout really needs a private copy, the following Linux example starts with an **empty** project build directory in a new checkout with compatible dependencies. Set `seed` to the absolute path of the trusted producer’s `lean/.lake/build`. Run in Bash. This copies the library and verification products with traces and hashes, leaving behind generated setup manifests and unrelated trees. It preserves the source and avoids shared writable hard links. It does not create a second copy of Mathlib. Keep the producer until the incremental build and full verification have succeeded. Discard only the private disposable copy when no longer needed.

```bash
set -euo pipefail
test -d "${seed:?set the trusted build path}/lib/lean/CRT"
mkdir lean/.lake/build
(
  cd "$seed"
  tar --exclude='*.setup.json' -cf - \
    lib/lean/{CRT,CRT.*,Audit.*,SATBenchmark.*,EventErasureBenchmark.*} \
    ir/{CRT,CRT.*,Audit.*,SATBenchmark.*,EventErasureBenchmark.*}
) | tar -C lean/.lake/build -xf -
```

### Comparing runs

Use `scripts/crt-resources -- COMMAND ...` from the root. It streams combined output, propagates failures and counts successful Lake `Built` records for CRT and Mathlib separately. Scheduled jobs and replayed messages are excluded. Record the SHA, local edits, pins, tool versions, input state and concurrent load. The helper samples free space and Linux available memory once per second, accounting for a visible cgroup v2 limit. Short peaks can be missed and unrelated writes can affect the delta. These external observations depend on Python, OS accounting and Lake log formatting. They support timing and sizing decisions only. The Lean conclusions do not depend on the counters.

For a matched comparison, hold upstream packages fixed and build the target in a fresh disposable checkout. Save this trusted main build including traces. Compare separate initially empty, restored and immediately repeated builds of the same target. Repeat with a README edit, a new declaration in `TiltDecision` and then independently in its upstream module `Completion`. Count actual rebuilt modules. Time copying and compression separately. Keep all test edits disposable. Run `scripts/test-build-pilot` locally with Python 3, Bash and jq for the wrapper and publication guard controls. The pilot installs no hosted CRT cache. There is no remote seed to expire, remove or roll back.
