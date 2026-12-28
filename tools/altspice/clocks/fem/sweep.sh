#!/bin/sh
set -eu
# sh sweep.sh 3 /path/to/AltSpice work
cd "$(dirname "$0")"
n="$1"
out="$3"
mkdir -p "$out"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
node loads.cjs "$n" "$2" > "../h0$n/loads.json"
for case in catch inner center high;do
  for level in 0 1 2 3 4 5;do
    python contact.py "$n" "$case" "$level" "$out"
  done
done
