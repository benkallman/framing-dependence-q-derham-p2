#!/usr/bin/env bash
# Runs the five standalone pure-Python-3 (stdlib only) verifiers, each copied into a
# fresh empty temporary directory and executed with "python3 -I".
# Then runs the built-in negative control of verify_run90f_wagner_p2_audit.py
# with --perturb, which must exit with code 1.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
V="$HERE/verifiers"
fail=0

run_one() {
  local script="$1"; shift
  local expected="$1"; shift
  local tmp rc extra status args
  args="$*"
  [ -n "$args" ] || args="none"
  tmp="$(mktemp -d)"
  cp "$V/$script" "$tmp/"
  ( cd "$tmp" && python3 -I "$script" "$@" > stdout.txt 2> stderr.txt )
  rc=$?
  extra="$(cd "$tmp" && ls -A | grep -v -x -e "$script" -e stdout.txt -e stderr.txt | wc -l)"
  status="OK"
  if [ "$rc" -ne "$expected" ] || [ "$extra" -ne 0 ]; then status="UNEXPECTED"; fail=1; fi
  printf '%-45s args=%-10s exit=%s expected=%s extra_files=%s  %s\n' "$script" "$args" "$rc" "$expected" "$extra" "$status"
  tail -n 1 "$tmp/stdout.txt" | sed 's/^/    /'
  rm -rf "$tmp"
}

run_one verify_run90b_qpd_closure_and_neg_control.py 0
run_one verify_run90c_erratum.py 0
run_one verify_run90d_curved_chart_canonical.py 0
run_one verify_run90e_rem614_tot.py 0
run_one verify_run90f_wagner_p2_audit.py 0
run_one verify_run90f_wagner_p2_audit.py 1 --perturb

if [ "$fail" -eq 0 ]; then
  echo "ALL VERIFIER EXPECTATIONS MET (5/5 pass with exit 0; --perturb exits 1)."
else
  echo "SOME VERIFIER EXPECTATIONS NOT MET."
fi
exit "$fail"
