#!/bin/sh
# Run from any directory after installing Elan and Git.
set -eu
cd "$(dirname "$0")/.."
lake --wfail build
lake env lean scripts/Check.lean
lake env lean scripts/Audit.lean
