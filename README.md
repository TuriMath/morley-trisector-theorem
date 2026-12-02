# Morley's trisector theorem

**Statement.** The adjacent angle trisectors of any triangle meet in the vertices of an equilateral triangle.

**Source.** Wikipedia, "Morley's trisector theorem"; Freek Wiedijk, *Formalizing 100 Theorems*, item 84.

**Status.** verified, Tier 2.

This is a machine-checked proof in Lean 4 and Mathlib, from [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

## What is here

| File | What it is |
|---|---|
| [`Theorems/MorleyTrisector/A.lean`](Theorems/MorleyTrisector/A.lean) | The statement, formalized independently by one agent |
| [`Theorems/MorleyTrisector/B.lean`](Theorems/MorleyTrisector/B.lean) | The statement, formalized independently by a second agent, blind to the first |
| [`Theorems/MorleyTrisector/Equiv.lean`](Theorems/MorleyTrisector/Equiv.lean) | Proof that A and B say the same thing |
| [`Theorems/MorleyTrisector/Proof.lean`](Theorems/MorleyTrisector/Proof.lean) | The proof of the theorem |
| [`data/tasks/MorleyTrisector.json`](data/tasks/MorleyTrisector.json) | Metadata: attempts, Mathlib lemmas used, notes |
| [`locked.txt`](locked.txt) | Hashes of A, B and Equiv. They may never change once locked |

## How it was proved

Proved for statement B, then transported to statement A via the locked Equiv (`equiv.mpr`). Counter-clockwise triangle: arguments of (C-A)/(B-A), (A-B)/(C-B), (B-C)/(A-C) are 3a,3b,3c with a+b+c=pi/3. Adjacent trisector pair meets at X0+(X1-X0)*K(e^{ia},e^{ib}), K X Y = X^2(1-Y^2)/(1-X^2Y^2) (sine rule), so the Morley points are exactly these; equilaterality is the polynomial identity R-P = e^{i pi/3}(Q-P) modulo (uvw)^2-uvw+1=0 (certificate found with sympy, checked by field_simp/ring). Clockwise case = counter-clockwise case for (B,A,C). Does not use any Morley-type Mathlib lemma (none exists).

Mathlib lemmas used: `Complex.arg_mul_coe_angle`, `Complex.arg_div_coe_angle`, `Complex.arg_mul_cos_add_sin_mul_I`, `Complex.norm_mul_exp_arg_mul_I`, `Complex.arg_inv`, `Complex.angle_eq_abs_arg`, `Real.Angle.angle_eq_iff_two_pi_dvd_sub`, `Real.sin_pos_of_pos_of_lt_pi`, `Complex.norm_exp_ofReal_mul_I`, `AffineEquiv.affineIndependent_iff`, `LinearIsometry.angle_map`, `EuclideanGeometry.collinear_of_angle_eq_zero`.

## Checking it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

The gate rejects any `sorry`, any axiom beyond Lean's three standard ones, any proof that does not prove exactly statement A, and any change to a locked file. CI runs it on every push. Toolchain and Mathlib are pinned in `lean-toolchain` and `lake-manifest.json`.
