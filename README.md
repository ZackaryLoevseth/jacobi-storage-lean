# Lean proofs for "When storing the matrix breaks a Jacobi iteration: the critical condition number for 4×4 matrices"

The paper: https://hexagonmath.org/2612.08275. The numbers of theorems below are those of its version 1.

Theorems 1 and 2 of the paper are proved here in Lean 4 with Mathlib, as they are stated there, for real matrices and rounding to p significant bits. There is no `sorry` in any proof and no extra hypothesis, and the only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## Where to start

- [Challenge.lean](Challenge.lean) has all definitions and the four main statements, without proofs. It needs only Mathlib and has about 120 lines. Whether the Lean statements say what the paper says can be judged from this file alone.
- [Solution.lean](Solution.lean) proves the same four statements from the library in `Jacobi/`.
- [formalization.yaml](formalization.yaml) has the sources, other formal proofs about the Jacobi iteration, the differences between the paper and the Lean statements, and how AI was used.
- The proofs written out for a reader are in the paper.

`Challenge.lean` contains the word `sorry` four times, because its statements have no proofs on purpose. Lean's own tool `lake comparator` checks that `Solution.lean` proves exactly these statements with exactly these definitions.

## What is proved

A crossing is a symmetric positive definite 4×4 matrix with unit diagonal whose Jacobi iteration converges, and diverges after every entry has been rounded once to p significant bits. κ is the condition number, κ_p its infimum over all crossings, and D = 2^(p+1). Without rounding the iteration can fail to converge only if κ ≥ 3 (Arioli and Romani 1985).

| Paper | Statement | In `Challenge.lean` | In the library |
|---|---|---|---|
| Theorem 1 | For even p ≥ 4, κ_p = 3 − 6/(2^(p+3) + 1), and no crossing attains it | `theorem_1` | `even_precision`, `kappaInf_even` |
| Theorem 1, inputs whose entries have at most p' bits, p' ≥ p + 3 | For even p ≥ 4 the minimum is (D + 3g)/(D − g). It is attained exactly at the matrices with all off-diagonal entries equal to g/D and their conjugates by diagonal sign matrices | `theorem_1_bits` | `even_precision_bits`, `even_precision_bits_iff` |
| Theorem 2 | For odd p ≥ 5 and C = 3 − 3/√2: 3 − C/(D − 3/4) ≤ κ_p ≤ 3 − C/D + 5/D² | `theorem_2` | `odd_precision`, `odd_lower` |
| Theorem 2, the pattern | For odd p ≥ 5 a crossing with κ < 3 − 3/(4D − 1) is stored with the off-diagonal entries (H, H, H−1, H, H−1, H−2)/D in the order 12, 13, 14, 23, 24, 34, where H = (D + 2)/3, up to a permutation and a diagonal sign conjugation | `theorem_2_pattern` | `odd_pattern` |
| Lemma 4 | The reduction to a few rounded matrices | | `reduction` |

All names begin with `JacobiStorage.`. `gridEntry p q` is g/D of the paper, with q for p'.

## The definitions

- `roundEven`, `roundSig`: the nearest integer and the nearest number with p significant bits, ties to even, no limit on the exponent.
- `store`: every entry is rounded once. The ones on the diagonal stay.
- `Crossing`: positive definite, unit diagonal, all eigenvalues of 1 − A below 1 in absolute value, and one eigenvalue of 1 − store p A above 1 in absolute value.
- `cond`: largest over smallest eigenvalue. `kappaInf`: the infimum over all crossings.
- `HasBits q A`: rounding to q bits changes no entry of A.

The definition of `roundSig` was also compared with NumPy's conversions of binary64 to binary16 and to binary32 on 80,000 numbers, half of them ties or next to a tie, all within the range of normal numbers. There was no difference.

## What is not covered

- Theorem 3 (binary64 stored as binary16). Its last step is a computation in exact fractions; the programs are with the paper.
- Matrices of other sizes than 4×4, and p below 4.
- The case of inputs with at most p + 1 or p + 2 bits, the numerical values in the table, and the remarks at the end of the paper.
- The bound of Arioli and Romani for the iteration without rounding, which the paper quotes. The proofs do not use it.

## Where the proof is

| File in `Jacobi/` | Content |
|---|---|
| `Definitions.lean` | the definitions, with the same text as in `Challenge.lean` |
| `Basic.lean` | eigenvalues and the quadratic form |
| `Rounding.lean` | rounding: error, order, ties |
| `Reduce.lean`, `Reduction.lean` | Lemma 4 |
| `EvenCore.lean`, `Even.lean`, `EvenBits.lean`, `EvenAttained.lean` | Theorem 1 |
| `OddCore.lean`, `Odd.lean`, `OddUpper.lean` | Theorem 2 |

Some case distinctions in `EvenCore.lean` and `OddCore.lean` were written out by a small script.

## How it was checked

- All files compiled from an empty output folder: `logs/fresh-build.txt`.
- `lake comparator` compared `Solution.lean` with `Challenge.lean`. Lean's kernel and two independent checkers, [nanoda](https://github.com/ammkrn/nanoda_lib) and con-ron, accepted the proofs with only the three standard axioms allowed: `logs/comparator.txt`.
- As a control, the same check refused six copies of `Challenge.lean` with one changed constant, hypothesis or definition each, and a proof that doesn't fit its statement (`scripts/controls.py`): `logs/controls.txt`.
- `#print axioms` on the four statements and eight theorems of the library: `logs/axioms.txt`.
- Claude, GPT and Gemini compared the Lean definitions and statements with those of the paper and found no difference in content except the ones listed in `formalization.yaml`. No person has done this line by line.

GitHub runs the build and the comparison again after every change.

## Build

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean-toolchain`, `lake-manifest.json`):

```
lake exe cache get
lake build
scripts/print-axioms.sh
scripts/verify-comparator.sh
scripts/controls.py
```

The last two need Linux and `bubblewrap`. `verify-comparator.sh` comes from the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) (Apache 2.0).

## Credit

The paper has the references, and says who found what and how AI models were used. The proofs in Lean were written by Anthropic's Claude.

- Mario Arioli and Francesco Romani (Numerische Mathematik 46, 1985) proved the bound without rounding, from which the number 3 comes.
- Lindquist, Appelhans, Jackson and Derlaga (arXiv:2610.06414) and Yamazaki and Szyld (arXiv:2612.03055) study iterations of this kind with a matrix stored in a lower precision.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
