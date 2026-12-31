#!/usr/bin/env bash
set -euo pipefail
echo "START $(date -Is)"
sha256sum full-generated/*.json
python3 -I seed_pair_witness.py 1000000
python3 -I verify_seed_pair_witness.py r7-seed-witness.json
g++ -O3 -std=c++17 r4_ladder_gen.cpp -o r4_ladder_gen
./r4_ladder_gen
g++ -O3 -std=c++17 r7_sparse_ladder.cpp -o r7_sparse_ladder
./r7_sparse_ladder 20000000000 r7-ladder.tsv
python3 -I trim_low_ladders.py
python3 gen_r7_seed_shards.py --limit-blocks 0
cmp r7-seed-shards-manifest.json full-generated/r7-seed-shards-manifest.json
echo "SEED_MANIFEST_MATCH"
python3 gen_r7_ladder_shards.py --full
cmp r7-ladder-shards-manifest.json full-generated/r7-ladder-shards-manifest.json
echo "LADDER_MANIFEST_MATCH"
sha256sum r7-*-shards-manifest.json r7-trimmed.tsv r7-seed-witness.json
echo "REGEN_EXIT=0 $(date -Is)"
