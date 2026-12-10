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

> Use the task's existing checkout and preserve its revision and local changes. From its root run `scripts/lean-dev check`. If state is incomplete, run `scripts/lean-dev setup` and `scripts/lean-dev verify` as the explicit repair. Retain Elan, the Mathlib cache and `lean/.lake` across tasks. Use `scripts/lean-dev exec lake build` to check freshness or build after changes. Report repair and build times separately.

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
