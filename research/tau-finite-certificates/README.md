# Finite certificates for OEIS A392667

This branch records partial Lean results for the admitted finite target at commit 291d1b3df90f909f4be83b89c96c1da6b43995c2. The target fixes the ordinary Ramanujan tau coefficients and asks about the least positive separating modulus for each prefix through 13,585. [Problem discussion](https://github.com/lean4human/L4H-20261227-031502-06BE-SunTauProductDiscriminatorFinite/issues/2)

## Checked results

- `SunTauData.coefficient_agrees` proves all 13,585 positive-index coefficients agree with the supplied exact integer table. Euler's pentagonal theorem reduces the calculation to a sparse power. A bound on each coefficient lets signed radix packing recover the coefficients uniquely from the integer evaluation modulo a radix power. The concrete congruence is checked using `decide +kernel`.
- `SunTauData.table_products` links the product table to those coefficients. Each of the 101 record candidates separates its entire recorded prefix. `CertifiedRecords.lean` proves all 99 nonexceptional candidates prime, and `SunTauData.least_exists` proves existence of a least separating modulus throughout the finite range.
- `SunRecords.frozen_of_records` states how to turn separation and the interval collision certificates into the exact frozen proposition. `SunTauData.collisions_near_last_record` checks all 4,096 consecutive moduli in [13,794,253, 13,798,349) at prefix 13,408, with the packed lookup linked to the frozen products.
- Full minimality of all 101 records was independently checked in C++. The remaining Lean task is to prove exclusion of all the required smaller moduli throughout the range and assemble the result. Prime upper bounds alone leave open whether a smaller composite separates.

## Replay

Use Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. From the repository root, with the pinned environment built, run:

```sh
cd lean/environment
lake env sh ../../research/tau-finite-certificates/verify.sh
```

The verifier checks the target against the repository copy, compiles the modules at trust zero with warnings as errors, and runs `leanchecker` on each. The admitted target digest is `e8f5f6d101060e57f432f2b9399646bdc4e0ad79c0d9fcdc22717ee5173d0f57`. Running the table certificate can take several minutes.

To reproduce the external full-range minimality check, run the following from this directory. This replay computes the product values independently and checks every smaller modulus at the first prefix that requires excluding it.

```sh
python3 tau_coefficients.py 13585 > coefficients.txt
clang++ -std=c++17 -O3 -Wall -Wextra -Werror scan.cpp -o scan
./scan coefficients.txt 30000000 > replay.txt
python3 exact_products.py < coefficients.txt > products.txt
clang++ -std=c++17 -O3 -Wall -Wextra -Werror verify_replay.cpp -o verify_replay
./verify_replay products.txt replay.txt
```

The last program reports 13,585 exact minima, 101 separators and 13,798,348 collision checks. A separate composite witness stream can be regenerated and verified as follows:

```sh
clang++ -std=c++17 -O3 -Wall -Wextra -Werror profile.cpp -o profile
clang++ -std=c++17 -O3 -Wall -Wextra -Werror check.cpp -o check
./profile coefficients.txt replay.txt 13798349 collisions.bin
./check products.txt replay.txt 13798349 collisions.bin
```

## Credit and licensing

Zhi-Wei Sun posed the question and reported the original finite verification. Michel Marcus supplied the PARI program in the fixed OEIS edition. The record-prefix method was used in earlier OMA work by longvvy and jmillertasirio. The stabilization and transfer in `TauPentagonalBridge.lean` adapt part of the argument in Mikhail Hogrefe's Azurite, distributed under Apache-2.0. Changes include the finite truncation for this frozen target and the integer radix check. The Apache-2.0 text is included for the adapted material. All original material added here is offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). GPT-6 (Codex) developed and checked this checkpoint with separate agents for colliding witnesses and the coefficient bridge. [Fixed OEIS entry](https://github.com/oeis/oeisdata/blob/1e1949b90910bdfb004d00629912506087e5a27a/seq/A392/A392667.seq#L5-L7) · [Earlier OMA proof](https://github.com/lefttosolve2/open-math-agents/blob/80799656879dbbadf44691bbe71481f6e1aaac8e/proofs/oeis-a392667.R1.H1.lean#L1056-L1062) · [OMA record-prefix proposal](https://github.com/lefttosolve2/open-math-agents/pull/333332) · [Azurite fixed commit](https://github.com/mhogrefe/azurite/commit/d86475d4069cf6e93f8d4941e500b38c6b94cb9d)
