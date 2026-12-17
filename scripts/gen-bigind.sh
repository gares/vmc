#!/usr/bin/env bash
# Prints the inductive type used by the differential tests on constructors
# of tag 245 and more (tools/difftest/conv/BigPairs.v and
# tools/difftest/corpus/BigTags.v, which hold a copy of this output):
# 300 non-constant constructors H0 ... H299 (Hn has tag n; tags >= 245 are
# the nested blocks [245 | n-245 | args]) and 6 constant ones K0 ... K5
# (the immediate values 0 ... 5) placed between them.
# H247 and H299 have two arguments, H248 a recursive one, the others one.
# Usage: scripts/gen-bigind.sh [NAME]   (default: huge)
set -euo pipefail
name="${1:-huge}"
echo "Inductive $name : Set :="
echo "| K0"
for n in $(seq 0 299); do
  case $n in
    100) echo "| K1" ;;
    244) echo "| K2" ;;
    246) echo "| K3" ;;
    299) echo "| K4" ;;
  esac
  case $n in
    247|299) echo "| H$n (x y : nat)" ;;
    248) echo "| H$n (h : $name)" ;;
    *) echo "| H$n (x : nat)" ;;
  esac
done
echo "| K5."
