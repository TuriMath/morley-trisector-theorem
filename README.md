# Morley's trisector theorem

The adjacent angle trisectors of any triangle meet in the vertices of an equilateral triangle.

**Source:** Wikipedia, "Morley's trisector theorem"; Freek Wiedijk, *Formalizing 100 Theorems*, item 84.
**Status:** verified, Tier 2.

## What is checked

`Theorems/MorleyTrisector/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

Proved in C then transported to statement A via the locked Equiv. Counter-clockwise triangle: arguments of (C-A)/(B-A), (A-B)/(C-B), (B-C)/(A-C) are 3a,3b,3c with a+b+c=pi/3. Adjacent trisector pair meets at X0+(X1-X0)*K(e^{ia},e^{ib}), K X Y = X^2(1-Y^2)/(1-X^2Y^2) (sine rule), so IsMorley characterises the points; equilaterality is the polynomial identity R-P = e^{i pi/3}(Q-P) modulo (uvw)^2-uvw+1=0 (certificate found with sympy, checked by field_simp/ring). Clockwise case = counter-clockwise case for (B,A,C). Does not use any Morley-type Mathlib lemma (none exists).

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
