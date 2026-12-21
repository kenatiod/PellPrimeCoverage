#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c publication.sha256
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
ruby -ryaml -rjson -e 'puts JSON.generate(YAML.safe_load(File.read("formalization.yaml")))' | python3 scripts/check-publication.py
lake exe cache get
lake build
lake env lean Check.lean | tee audit.log
python3 scripts/audit.py
bash scripts/verify-comparator.sh 2>&1 | tee comparator.log
