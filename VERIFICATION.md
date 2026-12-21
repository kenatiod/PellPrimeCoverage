# How to check the publication copy

The [Challenge](Challenge.lean) fixes the mathematical surface. Its six lists contain explicit values, so the scope of each family theorem can be read without a generator. The [configuration](comparator.json) lists the six definitions as well as twenty theorems. [publication.sha256](publication.sha256) pins these two files in this edition.

## Independent checks

Use Linux with Python 3.11 or later, Ruby 3.1 or later, Git, elan and bubblewrap. The Lean toolchain, Lakefile and Mathlib manifest are committed. Run from the project root with Bash.

```sh
set -euo pipefail
sha256sum -c publication.sha256
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
ruby -ryaml -rjson -e 'puts JSON.generate(YAML.safe_load(File.read("formalization.yaml")))' | python3 scripts/check-publication.py
lake exe cache get
lake build
lake env lean Check.lean | tee audit.log
python3 scripts/audit.py
bash scripts/verify-comparator.sh 2>&1 | tee comparator.log
```

These commands are also collected in [verify.sh](scripts/verify.sh). The template validator checks the metadata structure and unfilled fields. The project checker compares the abstract, declaration inventory and source locations. Neither substitutes for the registry's own metadata and editorial checks.

For the proof audit, [Check.lean](Check.lean) imports only Solution and prints the axioms of the twenty selected declarations. The audit rejects missing or extra reports and any axiom outside the three allowed. Twenty intentional proof-hole warnings in Challenge are expected. The Lean compiler can also report style or deprecated-name warnings. An error, failed audit, rejected comparison or unsuccessful kernel run needs investigation.

## What changed after the mathematical freeze

The [original statement snapshot](https://github.com/kenatiod/PrimeCompleteLean/tree/a88cac34a57e88ee9cd4508194c4039eca237606/challenge) fixed the theorem types and literal lists. The [original full proof](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50506061422) passed before the publication port. The publication copy adds Lean module headers and public visibility and expands six list docstrings. Through v2 the mathematical declarations and Comparator configuration remained unchanged. The Challenge file hash consequently differs from the original.

The publication project has 18 Lean files. Most of the Challenge consists of literal data. The file exceeds the preferred 300 lines but stays within the [documented source limits](https://palomar-registry.org/how-to-submit). The largest generated source has fewer than 6,000 lines.

The project retains the verified Lean v4.35.0-rc2 and Mathlib pair. This toolchain meets the [minimum](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json) checked during preparation but is outside the [current Verso support window](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/verso-toolchains.json). Rendering on this version is best effort. The local comparison does not test the registry's rendered page size, remote sandbox or independent editorial assessment. Check the current policy and actual rendering result before treating a snapshot as registered.

## Version 3

Relative to [v2](https://github.com/kenatiod/PellPrimeCoverage/tree/689d6c60e30a03d1b7e85387571289ed8b888492), only the type of `divisor_matching` changes among the 20 compared declarations. Its implementation in [General.lean](PrimeComplete/Track2/General.lean) retains the prime and first-occurrence guarantees of `divisor_prime_assignment` and applies `primitive_rank_dvd_half_order` to the same witnesses. The six lists and Comparator configuration are unchanged. Run the checks above on the exact v3 commit. The historical runs below cover earlier versions only.

## Earlier publication build evidence

The [publication module run](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50508644054/job/155847743307) built the Lean sources and checked all twenty theorem reports against the axiom policy. Comparator reported acceptance by con-ron (29,487 declarations), nanoda and the Lean default kernel.

The [final packaging run for the reviewed edition](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50510210295/job/155852613241) checked the metadata and reproduced all 37 standalone files at commit `0e429a2`. The subsequent v2 editorial revision changes only the abstract, README, attribution, metadata and this note. The Lean files, comparison configuration and toolchain are unchanged.
