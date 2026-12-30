#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build LevyIntegration
lake env lean -DwarningAsError=true Audit.lean
for check in checks/*.lean
do
  printf 'Checking %s\n' "$check"
  lake env lean -DwarningAsError=true "$check"
done
