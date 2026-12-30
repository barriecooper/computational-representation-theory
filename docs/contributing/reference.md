# Reading and publishing the CRT reference

The [project address](https://barriecooper.github.io/computational-representation-theory/) serves one current build after first deployment. Check [#350](https://github.com/barriecooper/computational-representation-theory/issues/350) for publication evidence. Before publication use the [local instructions](../../Explorations/README.md#build-the-local-reference) or the Actions preview. Search for **cycle defect**, open the energy result, check strict positivity and follow the source range. The revision in the footer and inventory identifies the checkout for local edits.

The last published revision can lag main. The [v0.3.0 release](https://github.com/barriecooper/computational-representation-theory/releases/tag/v0.3.0) predates these chapters and commentary. For a stable citation use the full GitHub blob link with line range. Module paths and topic results can change. Keep a copy of the archive and its SHA-256 for historical reading. No earlier Pages snapshots were found during preflight. Inventory existing paths before changing this policy and preserve or explicitly migrate published snapshots.

## Review an archive

Download **reference-** followed by the reviewed SHA from [automatic runs](https://github.com/barriecooper/computational-representation-theory/actions/workflows/lean.yml) or [manual and historical runs](https://github.com/barriecooper/computational-representation-theory/actions/workflows/reference.yml) while retained (14 days). Unzip the Actions wrapper, then run from the matching committed checkout with the tarball outside it.

```bash
preview=$(mktemp -d)
tar -xzf /path/to/crt-reference.tar.gz -C "$preview"
site="$preview/computational-representation-theory"
test "$(jq -r .revision "$site/inventory.json")" = "$(git rev-parse HEAD)"
python3 Explorations/check-site.py "$site"
python3 -m http.server 8000 --bind 127.0.0.1 --directory "$preview"
```

Open [the local project path](http://127.0.0.1:8000/computational-representation-theory/). Only run trusted reviewed code. Treat PR artifacts as untrusted active content. Use an isolated browser profile. The [reader checks](../evidence/reference-comparison.md) describe optional browser automation. Rebuild an expired preview from its commit using that checkout's generator instructions.

## First publication

1. Before merging, an administrator should create the **github-pages** environment under Settings → Environments. Allow only the main branch, require a human reviewer for deployment and disable bypass where available. Keep secrets out. Main had no protection at preflight. Require review in repository practice and consider a main ruleset requiring reviewed PRs and Lean verification. Preserve existing protections. The reference check can be skipped on unrelated PRs.
2. Select **GitHub Actions** under Settings → Pages → Build and deployment → Source. Leave the domain unset. Confirm Actions allows the pinned official actions and Pages OIDC deployment. Do not select branch publishing. If a site now exists, reconcile its contents before proceeding.
3. Review the PR preview and both checks on the exact candidate. After researcher merge, check the main SHA and approve only the matching deployment after verification. The merged-PR test confirms provenance. It cannot establish human review on its own.
4. Inspect the deployment URL and inventory against the run SHA. Refresh a deep declaration URL, test topic and stock search, inspect network requests for missing assets, visit all chapters, edit instructions and pinned GitHub lines. Record the URL, run, commit, results and limitations on #350 before closure.

## Operation and recovery

[Lean verification](../../.github/workflows/lean.yml) checks every PR head and every push to main. New first-attempt runs for the same PR supersede one another. Retries and main runs have independent groups. The build job has read-only contents access, no persisted checkout credentials, no deployment environment and a 45-minute limit. It runs verification once on the exact revision. [Build measurements](development-environment.md#comparing-runs) appear in its log.

The [selector](../../scripts/reference-needed) compares the PR head with its merge base, or the push with the preceding tip. It includes both sides of renames, checks all paths and requests the site when history is uncertain. CRT sources, pins, Explorations, mathematics guides, notices and reference tooling select the full build. Other changes still require verification.

The [question reader](../../Explorations/reference_imports.py) uses the [question index](../../lean/statements/README.md#find-a-result-by-question) and the headings in linked guides. Changes anywhere under `lean/statements/` select the full build, even for prose in an unlinked guide. When generator inputs change, check the selector and run `scripts/test-build-pilot` from the repository root. Its temporary Git histories test each input in isolation on PRs and pushes. A PR that edits the selector already requests the site and cannot demonstrate statement-only routing by itself.

For a selected site, the same runner [checks labs and builds the full reference](../../scripts/ci-reference) using the verified workspace. No CRT archive is transferred or cached. Look in **verify** for the detailed logs. Site or upload errors stay separate from Lean errors. The **reference** job has no checkout or token permissions. It requires successful verification, site and review archive outcomes, plus successful Pages packaging on a main push. An absent outcome cannot satisfy the check. After a site failure rerun all jobs on the reviewed revision to rebuild the artifact. Rerunning just the result check cannot repair it.

[Manual dispatch](../../.github/workflows/reference.yml) on main can refresh the reference after unrelated changes. It performs its own full verification and site checks. Its deployment job uses Actions read access to require a successful Lean workflow push for that SHA. A pending, failed, cancelled, missing or mismatched result blocks this route.

Only main packages Pages. Automatic deployment requires both checks in the same run. Both routes use the same serialized, checkout-free deployment policy and **github-pages** environment. Approve only after checking the current main SHA. The job checks the associated merged PR and the current tip immediately before using Pages write and OIDC on that run's artifact. A direct push cannot pass the merged-PR guard. Never supply PR products to a main build.

If builds fail, inspect the first failing step and preserve the last good site. Retry transient downloads on the same tip. For stale runs dispatch on the newer merged main instead. If approval outlasts the short-lived Pages artifact, rebuild. For an incident, inspect the retained good archive locally, revert the offending changes in a reviewed PR, regenerate, compare with that archive and verify the new main revision. This restores the known good content with fresh source links. Never promote a PR archive or replay a stale deployment. Check for a newer main push during deployment and verify the final live revision.

[Pages limits](https://docs.github.com/en/pages/getting-started-with-github-pages/github-pages-limits) include a 1 GB site, 10 minute deployment timeout and soft 100 GB/month bandwidth. The soft ten builds per hour limit excludes custom Actions builds. [Custom workflows](https://docs.github.com/en/pages/getting-started-with-github-pages/using-custom-workflows-with-github-pages) use a gzip tar under 10 GB without hard or symbolic links. The site directory is the payload. The preview symlink is outside it. Recheck limits and action inputs when upgrading. CRT and [doc-gen4](https://github.com/leanprover/doc-gen4/tree/b3ed25bf7905565f793c47f2a13737d742d96f14) use Apache 2.0. The site carries LICENSE.txt and NOTICE.txt, marks adaptations and uses local scripts, styles and icon with system fonts.
