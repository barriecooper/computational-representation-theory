# Lean development environment

[Issue #233](https://github.com/barriecooper/computational-representation-theory/issues/233) commissions this repository-owned configuration. The [Lean toolchain](../../lean/lean-toolchain) and [Lake manifest](../../lean/lake-manifest.json) specify the dependencies. [Mathlib cache roots](../../scripts/mathlib-cache-roots.txt) are shared by local setup and hosted CI. When Lean imports change, check whether their transitive dependencies are covered by these roots, update the shared list as needed, and verify acquisition and build from fresh state.

## Linux quick start

From the checkout root, run the following.

```bash
scripts/lean-dev setup
scripts/lean-dev verify
```

The scripts find the Lean package relative to their own location, including in a checkout path containing spaces. Automatic bootstrap supports Linux x86_64 with Bash, Git, curl, tar, sha256sum, mktemp, standard Unix utilities and a writable checkout and state. Use a platform with Lean and Mathlib binary support and a C toolchain for Lake's native builds. On other platforms, provide a working Elan installation for the pinned Lean release before setup. Other platforms have yet to be verified.

- `setup` installs checksum-verified Elan when needed, installs the pinned toolchain and fetches missing Mathlib artifacts. It checks root targets with Lake before fetching on a warm checkout. `cache` explicitly runs the same targeted acquisition used in CI.
- `verify` incrementally builds the library and audit, checks the audit with warnings as errors, builds both benchmark modules and checks both sources with warnings as errors. It checks the toolchain file and manifest against HEAD before and after.
- `check` checks the committed pins, selected toolchain and representative artifact presence. These artifacts can come from an older revision. Lake checks their freshness during a build.
- `exec` runs a command under the pinned toolchain in the Lean package. Use `scripts/lean-dev exec lake build` for an incremental build and `scripts/lean-dev exec bash` for an interactive shell there. Plain `lean` and `lake` in a separate shell require the Elan shim directory on that shell's PATH.

Setup and subsequent invocations use the same `ELAN_HOME` (default `$HOME/.elan`) and `MATHLIB_CACHE_DIR` (default `${XDG_CACHE_HOME:-$HOME/.cache}/mathlib`). Supply absolute paths for overrides. Save overrides in the calling environment for subsequent shells. Lake retains unpacked dependency and project artifacts in `lean/.lake`; the Mathlib cache directory holds downloaded archives. Keep all three locations across tasks when available. The wrappers unset inherited `LEAN_PATH`.

## Codex install and start

Mount the repository at `/workspace/computational-representation-theory`, enable package manager domains, and add `cache.mathlib.org` to the allowlist. The historical base image identifier is unknown. Choose a Linux x86_64 image with the prerequisites above. A fresh environment requires network access for the Elan and Lean releases and for the pinned package and cache downloads. Elan 4.5.0 fetches Lean release metadata from `release.lean-lang.org`. If the environment blocks that host, report the blocker and obtain approval for any allowlist change before retrying the automatic install. An existing trusted installation of the exact pin can be used with the same scripts.

For the default mount and a persistent user home, use this install command.

```bash
/workspace/computational-representation-theory/scripts/lean-dev setup
```

For installs where the home is ephemeral, configure persistent absolute `ELAN_HOME` and `MATHLIB_CACHE_DIR` in the environment shared by install and tasks. Keep the checkout and its `lean/.lake` if the platform supports persisting them. The ordinary Linux entrypoint does not depend on `/workspace`.

Use the following start skill text.

> Use the task's existing checkout and preserve its revision and local changes. From its root run `scripts/lean-dev check`. If state is incomplete, run `scripts/lean-dev setup` and `scripts/lean-dev verify` as the explicit repair. Retain Elan, the Mathlib cache and `lean/.lake` across tasks. Use `scripts/lean-dev exec lake build` to check freshness or build after changes. Report repair and build times separately.

For a pinned task, configure the mount to the task commit before installation, confirm `git rev-parse HEAD`, then run that commit's scripts. Before merge, the researcher can test independently by provisioning a disposable environment at the exact PR head and running setup, verify, a repeated setup, and check in a separate shell. Use an independent checkout at the PR head when the task checkout must stay at another revision. A historical revision without these scripts uses its historical instructions. Compare timings and record the verified SHA and cache paths before replacing the existing configuration.

## Migration and rollback

Keep your existing installation and cache paths during evaluation. Point the new wrappers at those paths with the same environment overrides. Setup installs the pinned release through Elan if it is missing. Existing Elan-linked toolchains can continue to be used if they have the exact pinned name and are trusted. For a legacy standalone snapshot, use the old environment for historical tasks or install the pinned toolchain into a separate Elan home for comparison. Keep the historical installation until acceptance. To roll back, restore the previous Codex install command and start skill and their original path settings. Existing paths and checkout artifacts remain available.

If the toolchain or cache is damaged, retry with new absolute state paths and a separate clone at the same commit, preserving the existing paths for diagnosis. Compare checkout SHA, pins, source build, strict audit and benchmark checks. Record download, cold compilation, warm startup and incremental verification separately. Hosted CI independently checks the exact PR head using the committed workflow.
