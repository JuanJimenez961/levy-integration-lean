#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build LevyIntegration
lake env lean Audit.lean
