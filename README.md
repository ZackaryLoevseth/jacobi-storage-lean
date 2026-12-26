# Lean proofs for "When storing the matrix breaks a Jacobi iteration: the critical condition number for 4×4 matrices"

Lean 4 with Mathlib. Theorems 1 and 2 of the paper are proved here as they are stated there, for real matrices and rounding to p significant bits. There is no `sorry` and no extra hypothesis, and the only axioms are Lean's three standard ones (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

A crossing is a symmetric positive definite 4×4 matrix with unit diagonal whose Jacobi iteration converges, and diverges after every entry has been rounded once to p significant bits. κ is the condition number, κ_p its infimum over all crossings.

| Paper | Statement | In Lean (`JacobiStorage.`) |
|---|---|---|
| Theorem 1 | For even p ≥ 4, κ_p = 3 − 6/(2^(p+3) + 1), and no crossing attains it | `even_precision`, `kappaInf_even` |
| Theorem 1, inputs with p' ≥ p + 3 bits | The minimum is (D + 3g)/(D − g). It is attained exactly at the matrices with all off-diagonal entries equal to g/D and their conjugates by diagonal sign matrices | `even_precision_bits`, `even_precision_bits_iff` |
| Theorem 2 | For odd p ≥ 5, with D = 2^(p+1) and C = 3 − 3/√2: 3 − C/(D − 3/4) ≤ κ_p ≤ 3 − C/D + 5/D² | `odd_precision`, `odd_lower` |
| Theorem 2, the pattern | A crossing with κ < 3 − 3/(4D − 1) is stored as (H, H, H−1, H, H−1, H−2)/D, up to a permutation and a diagonal sign conjugation | `odd_pattern` |
| Lemma 4 | The reduction to a few rounded matrices | `reduction` |

`gridEntry p q` is g/D of the paper, with q for p'.

## What is not covered

- Theorem 3 (binary64 stored as binary16). Its last step is a computation in exact fractions; the programs are with the paper.
- The case of inputs with p + 1 or p + 2 bits, the numerical values in the table, and the remarks at the end of the paper.
- The bound of Arioli and Romani for the iteration without rounding, which the paper quotes. The proofs do not use it.

## Do the Lean statements say what the paper says?

`Jacobi/Basic.lean`, lines 12 to 47, has all definitions the statements need:

- `roundEven`, `roundSig`: the nearest integer and the nearest number with p significant bits, ties to even, no limit on the exponent.
- `store`: every entry is rounded once. The ones on the diagonal stay.
- `Crossing`: positive definite, unit diagonal, all eigenvalues of 1 − A below 1 in size, and one eigenvalue of 1 − store p A above 1 in size.
- `cond`: largest over smallest eigenvalue. `kappaInf`: the infimum over all crossings.

`HasBits` and `gridEntry` are at the top of `Jacobi/EvenBits.lean`. `Jacobi/Axioms.lean` prints the statements in full.

The definition of `roundSig` was also compared with NumPy's conversions of binary64 to binary16 and to binary32 on 80,000 numbers, half of them ties or next to a tie. There was no difference.

## Where the proof is

| File | Content |
|---|---|
| `Basic.lean` | definitions; eigenvalues and the quadratic form |
| `Rounding.lean` | rounding: error, order, ties |
| `Reduce.lean`, `Reduction.lean` | Lemma 4 |
| `EvenCore.lean`, `Even.lean`, `EvenBits.lean`, `EvenAttained.lean` | Theorem 1 |
| `OddCore.lean`, `Odd.lean`, `OddUpper.lean` | Theorem 2 |

Some case distinctions in `EvenCore.lean` and `OddCore.lean` were written out by a small script.

## How it was checked

- All files compiled from an empty output folder: `logs/fresh-build.txt`.
- `#print axioms`: `logs/axioms.txt`.
- A second checker, [nanoda](https://github.com/ammkrn/nanoda_lib) (Rust, separate from Lean's kernel): `logs/nanoda.txt`. As a control, the same file is refused when one of the three axioms is not allowed.

## Build

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (`lean-toolchain`, `lake-manifest.json`):

```
lake exe cache get
lake build
```

## Credit

The paper has the references, and says who found what and how AI models were used. The proofs in Lean were written by Anthropic's Claude.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
