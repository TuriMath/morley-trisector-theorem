import Mathlib

/-!
# Morley's trisector theorem: statement B (Gauss)

Source (Wikipedia, "Morley's trisector theorem", lead; Freek 100, item 84):
> In plane geometry, Morley's trisector theorem states that in any triangle, the three points of
> intersection of the adjacent angle trisectors form an equilateral triangle, called the first
> Morley triangle or simply the Morley triangle.

## Phrasing

The Euclidean plane is the complex plane `ℂ` (distance `dist z w = ‖z - w‖`). Angles are read off
with `Complex.arg`, which takes values in `(-π, π]`.

For a vertex `V` and the two other vertices `X`, `Y`, the number `arg ((Y - V) / (X - V))` is the
signed angle turning ray `VX` onto ray `VY`; its absolute value is the interior angle at `V`, and
its sign records on which side of line `VX` the vertex `Y` lies. A point `Z` lies on the trisector of
the angle at `V` that is nearest the side `VX` exactly when
`arg ((Z - V) / (X - V)) = arg ((Y - V) / (X - V)) / 3`:
it makes one third of the angle with ray `VX`, turned towards `Y`. Since the right side is nonzero
for a nondegenerate triangle, `Z = V` is excluded (`arg 0 = 0`), so `Z` is on the open ray, not the
whole line.

## Line-by-line mapping

* "in plane geometry" — points are complex numbers `A B C : ℂ`, Euclidean distance `dist`.
* "in any triangle" — `∀ A B C`, nondegenerate: `((C - A) / (B - A)).im ≠ 0`
  (equivalently `A`, `B`, `C` are not collinear; it also forces `A ≠ B`, since `x / 0 = 0`).
* "angle trisectors" — `OnTrisector V X Y Z`: `Z` is on the trisector ray at vertex `V`
  making one third of the angle `XVY` with ray `VX`.
* "adjacent" — for side `AB` the trisector at `A` nearest `AB` and the trisector at `B` nearest
  `BA`; likewise for sides `BC` and `CA` (`IsMorley`).
* "the three points of intersection" — `R` on both trisectors adjacent to `AB`, `P` on both adjacent
  to `BC`, `Q` on both adjacent to `CA`. The statement asserts that such points exist
  (the first conjunct), so nothing is assumed to exist without proof.
* "form an equilateral triangle" — every such triple has
  `dist P Q = dist Q R` and `dist Q R = dist R P` (the second conjunct).
-/

namespace TuriMath.MorleyTrisector.B

open Complex Real

/-- `Z` lies on the trisector at vertex `V` of the angle `XVY` that is nearest the side `VX`:
ray `VZ` makes one third of the angle with ray `VX`, on the same side as `Y`. -/
def OnTrisector (V X Y Z : ℂ) : Prop :=
  arg ((Z - V) / (X - V)) = arg ((Y - V) / (X - V)) / 3

/-- `P`, `Q`, `R` are the intersections of adjacent trisectors of triangle `ABC`:
`R` is next to side `AB`, `P` next to side `BC`, `Q` next to side `CA`. -/
def IsMorley (A B C P Q R : ℂ) : Prop :=
  (OnTrisector A B C R ∧ OnTrisector B A C R) ∧
  (OnTrisector B C A P ∧ OnTrisector C B A P) ∧
  (OnTrisector C A B Q ∧ OnTrisector A C B Q)

/-- Morley: in every nondegenerate triangle the three intersection points of adjacent angle
trisectors exist, and any such three points are pairwise at equal distance. -/
def Statement : Prop :=
  ∀ A B C : ℂ, ((C - A) / (B - A)).im ≠ 0 →
    (∃ P Q R : ℂ, IsMorley A B C P Q R) ∧
    ∀ P Q R : ℂ, IsMorley A B C P Q R → dist P Q = dist Q R ∧ dist Q R = dist R P

/-! ## Sanity section -/

/-- The hypothesis can hold: the triangle `0, 1, i` is nondegenerate. -/
example : ((I - 0) / (1 - 0)).im ≠ 0 := by simp

/-- A collinear triple `0, 1, 2` is rejected. -/
example : ¬ (((2 : ℂ) - 0) / (1 - 0)).im ≠ 0 := by norm_num

/-- Coincident vertices `A = B` are rejected. -/
example (A C : ℂ) : ¬ ((C - A) / (A - A)).im ≠ 0 := by simp

/-- The vertex itself is never on a trisector of a nondegenerate angle: for `0, 1, i`,
`arg (i) / 3 = π / 6 ≠ 0`. -/
example : ¬ OnTrisector 0 1 I 0 := by
  simp only [OnTrisector, sub_zero, arg_zero, div_one, arg_I]
  intro h
  linarith [Real.pi_pos]

/-! ### Concrete case: the equilateral triangle `0, 1, ω₀`

Here every angle is `π / 3`, every trisector makes `π / 9` with its side. We exhibit the three
Morley points explicitly (`R` from the trisectors, `P`, `Q` by rotating `R` through `120°` about
the centre), check all six trisector conditions, and check the triangle `PQR` is equilateral. -/

section Equilateral

noncomputable def c3 : ℂ := ⟨1 / 2, √3 / 2⟩
noncomputable def ctr : ℂ := ⟨1 / 2, √3 / 6⟩
noncomputable def rot3 : ℂ := ⟨-1 / 2, √3 / 2⟩
noncomputable def turn (z : ℂ) : ℂ := ctr + rot3 * (z - ctr)
noncomputable def t9 : ℝ := π / 9
noncomputable def r9 : ℝ := 1 / (2 * Real.cos t9)
noncomputable def R9 : ℂ := ⟨r9 * Real.cos t9, r9 * Real.sin t9⟩

lemma sqrt3_sq : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)

lemma rot3_ne : rot3 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp [rot3] at this

lemma turn_ratio (z v x : ℂ) : (turn z - turn v) / (turn x - turn v) = (z - v) / (x - v) := by
  have e : ∀ a b : ℂ, turn a - turn b = rot3 * (a - b) := fun a b => by simp only [turn]; ring
  rw [e, e, mul_div_mul_left _ _ rot3_ne]

lemma turn_A : turn 0 = 1 := by
  apply Complex.ext <;> simp [turn, ctr, rot3] <;> nlinarith [sqrt3_sq]

lemma turn_B : turn 1 = c3 := by
  apply Complex.ext <;> simp [turn, ctr, rot3, c3] <;> nlinarith [sqrt3_sq]

lemma turn_C : turn c3 = 0 := by
  apply Complex.ext <;> simp [turn, ctr, rot3, c3] <;> nlinarith [sqrt3_sq]

lemma t9_mem : t9 ∈ Set.Ioc (-π) π := by
  constructor <;> simp only [t9] <;> linarith [Real.pi_pos]

lemma negt9_mem : -t9 ∈ Set.Ioc (-π) π := by
  constructor <;> simp only [t9] <;> linarith [Real.pi_pos]

lemma cos_t9_pos : 0 < Real.cos t9 := by
  apply Real.cos_pos_of_mem_Ioo; constructor <;> simp only [t9] <;> linarith [Real.pi_pos]

lemma r9_pos : 0 < r9 := by unfold r9; have := cos_t9_pos; positivity

lemma arg_c3 : arg c3 = π / 3 := by
  have : c3 = Complex.cos ↑(π / 3) + Complex.sin ↑(π / 3) * I := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp [c3]
  rw [this, arg_cos_add_sin_mul_I]; constructor <;> linarith [Real.pi_pos]

lemma arg_one_sub_c3 : arg ((c3 - 1) / (0 - 1)) = -(π / 3) := by
  have : (c3 - 1) / (0 - 1) = Complex.cos ↑(-(π / 3)) + Complex.sin ↑(-(π / 3)) * I := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
      Real.sin_pi_div_three, show (c3 - 1) / (0 - 1) = 1 - c3 by ring]
    apply Complex.ext <;> simp [c3]
    norm_num
  rw [this, arg_cos_add_sin_mul_I]; constructor <;> linarith [Real.pi_pos]

lemma R9_eq : R9 = r9 * (Complex.cos t9 + Complex.sin t9 * I) := by
  apply Complex.ext <;> simp [R9, cos_ofReal_re, sin_ofReal_re]

lemma R9_A : OnTrisector 0 1 c3 R9 := by
  simp only [OnTrisector, sub_zero, div_one, arg_c3, R9_eq]
  rw [arg_mul_cos_add_sin_mul_I r9_pos t9_mem, t9]; ring

lemma R9_B : OnTrisector 1 0 c3 R9 := by
  unfold OnTrisector
  rw [arg_one_sub_c3]
  have hc := cos_t9_pos.ne'
  have : (R9 - 1) / (0 - 1) = r9 * (Complex.cos ↑(-t9) + Complex.sin ↑(-t9) * I) := by
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      show (R9 - 1) / (0 - 1) = 1 - R9 by ring]
    apply Complex.ext <;> simp [R9, cos_ofReal_re, sin_ofReal_re]
    unfold r9; field_simp; ring
  rw [this, arg_mul_cos_add_sin_mul_I r9_pos negt9_mem, t9]; ring

lemma turn_on {V X Y Z : ℂ} (h : OnTrisector V X Y Z) :
    OnTrisector (turn V) (turn X) (turn Y) (turn Z) := by
  unfold OnTrisector at *; rw [turn_ratio, turn_ratio]; exact h

/-- Equilateral triangle `0, 1, c3`: explicit points satisfy all six trisector conditions. -/
lemma equilateral_isMorley : IsMorley 0 1 c3 (turn R9) (turn (turn R9)) R9 := by
  have p1 := turn_on R9_A
  have p2 := turn_on R9_B
  rw [turn_A, turn_B, turn_C] at p1 p2
  have q1 := turn_on p1
  have q2 := turn_on p2
  rw [turn_A, turn_B, turn_C] at q1 q2
  exact ⟨⟨R9_A, R9_B⟩, ⟨p1, p2⟩, ⟨q1, q2⟩⟩

lemma dist_turn (z w : ℂ) : dist (turn z) (turn w) = dist z w := by
  have h : ‖rot3‖ = 1 := by
    rw [Complex.norm_def, Real.sqrt_eq_one, normSq_apply]; simp [rot3]; nlinarith [sqrt3_sq]
  have e : turn z - turn w = rot3 * (z - w) := by simp only [turn]; ring
  rw [Complex.dist_eq, Complex.dist_eq, e, norm_mul, h, one_mul]

lemma rot3_cube : rot3 ^ 3 = 1 := by
  have s : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [pow_succ, rot3] <;> ring_nf
  · linear_combination (3 / 8) * s
  · linear_combination (-√3 / 8) * s

lemma turn_turn_turn (z : ℂ) : turn (turn (turn z)) = z := by
  simp only [turn]; linear_combination (z - ctr) * rot3_cube

/-- Concrete check of the conclusion: these Morley points of the equilateral triangle are pairwise
equidistant, as the theorem predicts. -/
example : dist (turn R9) (turn (turn R9)) = dist (turn (turn R9)) R9 ∧
    dist (turn (turn R9)) R9 = dist R9 (turn R9) := by
  have d1 : dist (turn R9) (turn (turn R9)) = dist R9 (turn R9) := dist_turn _ _
  have d2 := dist_turn (turn R9) (turn (turn R9))
  rw [turn_turn_turn, d1] at d2
  exact ⟨d1.trans d2.symm, d2⟩

/-- The existence half of `Statement` holds for this triangle. -/
example : ((c3 - 0) / (1 - 0)).im ≠ 0 ∧ ∃ P Q R : ℂ, IsMorley 0 1 c3 P Q R := by
  refine ⟨?_, _, _, _, equilateral_isMorley⟩
  simp [c3]

end Equilateral

end TuriMath.MorleyTrisector.B
