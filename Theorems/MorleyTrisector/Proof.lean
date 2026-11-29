import Theorems.MorleyTrisector.Equiv

/-!
# Morley's trisector theorem: proof (Euler)

Strategy (everything in `ℂ`, then transported to statement A by `equiv`).

For a counter-clockwise triangle `A B C` let `3α, 3β, 3γ` be the arguments of
`(C-A)/(B-A)`, `(A-B)/(C-B)`, `(B-C)/(A-C)`; they sum to `π`.  Each pair of adjacent trisectors
meets in the point given by the sine rule, written with `u = e^{iα}` etc. as
`K u v = u²(1-v²)/(1-u²v²)`.  Hence `IsMorley` *characterises* the three points, and
`R - P = e^{iπ/3} (Q - P)` is a polynomial identity (modulo `(uvw)² - uvw + 1 = 0`).
The clockwise case is the counter-clockwise one for `B A C`.
-/

namespace TuriMath.MorleyTrisector.Proof

open scoped Real

open Complex TuriMath.MorleyTrisector.Equiv

noncomputable def K (X Y : ℂ) : ℂ := X ^ 2 * (1 - Y ^ 2) / (1 - X ^ 2 * Y ^ 2)

lemma K_alg (X Y : ℂ) (hX : X ≠ 0) (hY : Y ≠ 0) (h : (X * Y)⁻¹ - X * Y ≠ 0) :
    X ^ 2 * (1 - Y ^ 2) / (1 - X ^ 2 * Y ^ 2) =
      ((Y⁻¹ - Y) * I / 2) / (((X * Y)⁻¹ - X * Y) * I / 2) * X := by
  have e : (X * Y)⁻¹ - X * Y = (1 - X ^ 2 * Y ^ 2) / (X * Y) := by field_simp
  have h1 : 1 - X ^ 2 * Y ^ 2 ≠ 0 := by
    intro h0; apply h; rw [e, h0]; simp
  field_simp

lemma K_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < π) :
    K (exp (a * I)) (exp (b * I)) = ((Real.sin b / Real.sin (a + b) : ℝ) : ℂ) * exp (a * I) := by
  have hs : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hab
  have hsc : Complex.sin ((a + b : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_sin]; exact_mod_cast hs.ne'
  have hsin : ∀ x : ℂ, Complex.sin x = ((exp (x * I))⁻¹ - exp (x * I)) * I / 2 := by
    intro x; rw [Complex.sin, neg_mul, Complex.exp_neg]
  have hab' : exp (((a + b : ℝ) : ℂ) * I) = exp (a * I) * exp (b * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [hsin, hab'] at hsc
  have h : (exp (a * I) * exp (b * I))⁻¹ - exp (a * I) * exp (b * I) ≠ 0 := by
    intro h; apply hsc; rw [h]; simp
  unfold K
  rw [K_alg _ _ (exp_ne_zero _) (exp_ne_zero _) h, ofReal_div, ofReal_sin, ofReal_sin, hsin,
    hsin ((a + b : ℝ) : ℂ), hab']

lemma two_ray {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < π) (w : ℂ) :
    (arg w = a ∧ arg (1 - w) = -b) ↔ w = K (exp (a * I)) (exp (b * I)) := by
  have hs : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hab
  have hρ : 0 < Real.sin b / Real.sin (a + b) := div_pos (Real.sin_pos_of_pos_of_lt_pi hb (by linarith)) hs
  have hρ' : 0 < Real.sin a / Real.sin (a + b) := div_pos (Real.sin_pos_of_pos_of_lt_pi ha (by linarith)) hs
  rw [K_eq ha hb hab]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := norm_mul_exp_arg_mul_I w
    have e2 := norm_mul_exp_arg_mul_I (1 - w)
    rw [h1] at e1
    rw [h2] at e2
    set r := ‖w‖
    set s := ‖1 - w‖
    have c1 := congrArg Complex.re e1
    have d1 := congrArg Complex.im e1
    have c2 := congrArg Complex.re e2
    have d2 := congrArg Complex.im e2
    simp only [exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_neg, mul_re, mul_im, ofReal_re,
      ofReal_im, add_re, add_im, I_re, I_im, sub_re, sub_im, one_re, one_im, Real.cos_neg,
      Real.sin_neg, zero_mul, mul_zero, sub_zero, add_zero, mul_one, zero_add] at c1 d1 c2 d2
    have hr : r = Real.sin b / Real.sin (a + b) := by
      rw [eq_div_iff hs.ne', Real.sin_add]
      linear_combination Real.cos b * d1 + Real.sin b * c1 + Real.cos b * d2 + Real.sin b * c2
    rw [← e1, hr]
  · intro h
    have hw : w = ((Real.sin b / Real.sin (a + b) : ℝ) : ℂ) * (Complex.cos a + Complex.sin a * I) := by
      rw [h, exp_mul_I]
    have haI : a ∈ Set.Ioc (-π) π := ⟨by linarith [Real.pi_pos], by linarith⟩
    have hbI : -b ∈ Set.Ioc (-π) π := ⟨by linarith, by linarith [Real.pi_pos]⟩
    refine ⟨?_, ?_⟩
    · rw [hw]; exact arg_mul_cos_add_sin_mul_I hρ haI
    · have : 1 - w = ((Real.sin a / Real.sin (a + b) : ℝ) : ℂ) *
          (Complex.cos ((-b : ℝ) : ℂ) + Complex.sin ((-b : ℝ) : ℂ) * I) := by
        rw [hw]
        apply Complex.ext
        · simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, mul_im,
            add_im, zero_mul, sub_zero, mul_zero, add_zero, mul_one, ← ofReal_cos, ← ofReal_sin,
            ← ofReal_neg, Real.cos_neg, Real.sin_neg, zero_add]
          field_simp
          rw [Real.sin_add]; ring
        · simp only [sub_im, one_im, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, mul_im,
            add_im, zero_mul, sub_zero, mul_zero, add_zero, mul_one, ← ofReal_cos, ← ofReal_sin,
            ← ofReal_neg, Real.cos_neg, Real.sin_neg, zero_add]
          field_simp
          ring
      rw [this]; exact arg_mul_cos_add_sin_mul_I hρ' hbI

set_option maxRecDepth 100000 in
lemma alg (u v w : ℂ) (h : (u * v * w) ^ 2 - u * v * w + 1 = 0) (n1 : 1 - u ^ 2 * v ^ 2 ≠ 0)
    (n2 : 1 - v ^ 2 * w ^ 2 ≠ 0) (n3 : 1 - w ^ 2 * u ^ 2 ≠ 0)
    (n4 : 1 - (u ^ 3) ^ 2 * (v ^ 3) ^ 2 ≠ 0) :
    -1 + K u v - (K (u ^ 3) (v ^ 3) - 1) * K v w -
      (u * v * w) * ((K (u ^ 3) (v ^ 3) - 1) * (1 - K v w) - K (u ^ 3) (v ^ 3) * K w u) = 0 := by
  have e : (-1 + K u v - (K (u ^ 3) (v ^ 3) - 1) * K v w -
      (u * v * w) * ((K (u ^ 3) (v ^ 3) - 1) * (1 - K v w) - K (u ^ 3) (v ^ 3) * K w u)) *
      ((1 - u ^ 2 * v ^ 2) * (1 - v ^ 2 * w ^ 2) * (1 - w ^ 2 * u ^ 2) *
        (1 - (u ^ 3) ^ 2 * (v ^ 3) ^ 2)) =
      (u^9*v^9*w^3 - u^9*v^7*w - u^9*v^3*w^3 + u^9*v^3*w + u^8*v^8*w^2 - u^8*v^6*w^2 - u^8*v^6 + u^8*v^4 - u^7*v^9*w^3 - u^7*v^7*w^3 + u^7*v^7*w + u^7*v^3*w^3 + u^7*v*w^3 - u^7*v*w - u^6*v^8*w^2 + u^6*v^6 + u^6*v^2*w^2 - u^6*v^2 + u^5*v^7*w^3 - u^5*v*w^3 + u^4*v^6*w^2 - u^4*w^2 - u^3*v^3*w + u^3*v*w - u^2*v^4 - u^2*v^2*w^2 + u^2*w^2 + u^2 + v^2 - 1) * ((u * v * w) ^ 2 - u * v * w + 1) := by
    have m3 : 1 - u ^ 2 * w ^ 2 ≠ 0 := by rwa [mul_comm] at n3
    have m4 : 1 - u ^ 6 * v ^ 6 ≠ 0 := by
      have : (u ^ 3) ^ 2 * (v ^ 3) ^ 2 = u ^ 6 * v ^ 6 := by ring
      rwa [this] at n4
    unfold K
    rw [show (u ^ 3) ^ 2 = u ^ 6 by ring, show (v ^ 3) ^ 2 = v ^ 6 by ring]
    field_simp
    ring
  rw [h, mul_zero] at e
  have hD : (1 - u ^ 2 * v ^ 2) * (1 - v ^ 2 * w ^ 2) * (1 - w ^ 2 * u ^ 2) *
        (1 - (u ^ 3) ^ 2 * (v ^ 3) ^ 2) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n3) n4
  exact (mul_eq_zero.mp e).resolve_right hD

lemma one_sub_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < π) :
    1 - exp (a * I) ^ 2 * exp (b * I) ^ 2 ≠ 0 := by
  have hs : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hab
  have hsc : Complex.sin ((a + b : ℝ) : ℂ) ≠ 0 := by
    rw [← ofReal_sin]; exact_mod_cast hs.ne'
  have hsin : ∀ x : ℂ, Complex.sin x = ((exp (x * I))⁻¹ - exp (x * I)) * I / 2 := by
    intro x; rw [Complex.sin, neg_mul, Complex.exp_neg]
  have hab' : exp (((a + b : ℝ) : ℂ) * I) = exp (a * I) * exp (b * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [hsin, hab'] at hsc
  have hX := exp_ne_zero (a * I)
  have hY := exp_ne_zero (b * I)
  generalize exp (a * I) = X at *
  generalize exp (b * I) = Y at *
  intro h0; apply hsc
  have e : (X * Y)⁻¹ - X * Y = (1 - X ^ 2 * Y ^ 2) / (X * Y) := by field_simp
  rw [e, h0]; simp

lemma arg_pos_pi {z : ℂ} (h : 0 < z.im) : 0 < arg z ∧ arg z < π := by
  obtain ⟨h1, h2⟩ := abs_arg_pos h.ne'
  have : 0 ≤ arg z := arg_nonneg_iff.mpr h.le
  rw [abs_of_nonneg this] at h1 h2
  exact ⟨h1, h2⟩

lemma arg_inv_im {w : ℂ} (h : w.im ≠ 0) : arg w⁻¹ = -arg w := by
  have := (abs_arg_pos h).2
  have hne : arg w ≠ π := fun h' => by rw [h', abs_of_pos Real.pi_pos] at this; exact lt_irrefl _ this
  rw [arg_inv, if_neg hne]

lemma div_im_eq (a b : ℂ) : (a / b).im = cr a b / normSq b := by
  rw [div_im]; unfold cr; ring

lemma im_pos_of_cr {a b : ℂ} (h : 0 < cr a b) : 0 < (a / b).im := by
  have hb : b ≠ 0 := by rintro rfl; simp [cr] at h
  rw [div_im_eq]; exact div_pos h (normSq_pos.mpr hb)

lemma cr_pos_of_im {a b : ℂ} (h : 0 < (a / b).im) : 0 < cr a b := by
  have hb : b ≠ 0 := by rintro rfl; simp at h
  rw [div_im_eq] at h
  exact (div_pos_iff_of_pos_right (normSq_pos.mpr hb)).mp h

open TuriMath.MorleyTrisector.B in
lemma pair_iff {X0 X1 X2 T : ℂ} (h0 : ((X2 - X0) / (X1 - X0)).im ≠ 0)
    (h1 : ((X0 - X1) / (X2 - X1)).im ≠ 0) :
    (OnTrisector X0 X1 X2 T ∧ OnTrisector X1 X0 X2 T) ↔
      (arg ((T - X0) / (X1 - X0)) = arg ((X2 - X0) / (X1 - X0)) / 3 ∧
        arg (1 - (T - X0) / (X1 - X0)) = -(arg ((X0 - X1) / (X2 - X1)) / 3)) := by
  have h10 : X1 - X0 ≠ 0 := fun h => h0 (by simp [h])
  have h01 : X0 - X1 ≠ 0 := fun h => h10 (by linear_combination -h)
  have e1 : (T - X1) / (X0 - X1) = 1 - (T - X0) / (X1 - X0) := by
    field_simp; ring
  have e2 : (X2 - X1) / (X0 - X1) = ((X0 - X1) / (X2 - X1))⁻¹ := (inv_div _ _).symm
  unfold OnTrisector
  rw [e1, e2, arg_inv_im h1]
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, ?_⟩ <;> linarith

open TuriMath.MorleyTrisector.B in
lemma pair_K {X0 X1 X2 T : ℂ} {a b : ℝ} (h0 : ((X2 - X0) / (X1 - X0)).im ≠ 0)
    (h1 : ((X0 - X1) / (X2 - X1)).im ≠ 0) (hA : arg ((X2 - X0) / (X1 - X0)) / 3 = a)
    (hB : arg ((X0 - X1) / (X2 - X1)) / 3 = b) (ha : 0 < a) (hb : 0 < b) (hab : a + b < π) :
    (OnTrisector X0 X1 X2 T ∧ OnTrisector X1 X0 X2 T) ↔
      T = X0 + (X1 - X0) * K (exp (a * I)) (exp (b * I)) := by
  have h10 : X1 - X0 ≠ 0 := fun h => h0 (by simp [h])
  rw [pair_iff h0 h1, hA, hB, two_ray ha hb hab, div_eq_iff h10]
  constructor <;> intro h <;> linear_combination h

lemma zeta_rel : exp ((π / 3 : ℝ) * I) ^ 2 - exp ((π / 3 : ℝ) * I) + 1 = 0 := by
  have h : exp ((π / 3 : ℝ) * I) = ⟨1 / 2, √3 / 2⟩ := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  rw [h]
  have s3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [pow_two] <;> nlinarith [s3]

lemma norm_zeta : ‖exp ((π / 3 : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma angle_sum {A B C : ℂ} (hA : 0 < ((C - A) / (B - A)).im) (hB : 0 < ((A - B) / (C - B)).im)
    (hC : 0 < ((B - C) / (A - C)).im) :
    arg ((C - A) / (B - A)) + arg ((A - B) / (C - B)) + arg ((B - C) / (A - C)) = π := by
  have hBA : B - A ≠ 0 := fun h => by simp [h] at hA
  have hCB : C - B ≠ 0 := fun h => by simp [h] at hB
  have hAC : A - C ≠ 0 := fun h => by simp [h] at hC
  have hz1 : (C - A) / (B - A) ≠ 0 := fun h => by simp [h] at hA
  have hz2 : (A - B) / (C - B) ≠ 0 := fun h => by simp [h] at hB
  have hz3 : (B - C) / (A - C) ≠ 0 := fun h => by simp [h] at hC
  have hprod : (C - A) / (B - A) * ((A - B) / (C - B)) * ((B - C) / (A - C)) = -1 := by
    have h1 : C - A = -(A - C) := by ring
    have h2 : B - A = -(A - B) := by ring
    have h3 : C - B = -(B - C) := by ring
    have hAB : A - B ≠ 0 := fun h => hBA (by linear_combination -h)
    have hBC : B - C ≠ 0 := fun h => hCB (by linear_combination -h)
    field_simp
    ring
  have hd : (arg (-1 : ℂ) : Real.Angle) = ((arg ((C - A) / (B - A)) + arg ((A - B) / (C - B)) +
      arg ((B - C) / (A - C)) : ℝ) : Real.Angle) := by
    rw [← hprod, arg_mul_coe_angle (mul_ne_zero hz1 hz2) hz3, arg_mul_coe_angle hz1 hz2]
    rw [Real.Angle.coe_add, Real.Angle.coe_add]
  rw [arg_neg_one] at hd
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hd
  obtain ⟨a1, a2⟩ := arg_pos_pi hA
  obtain ⟨b1, b2⟩ := arg_pos_pi hB
  obtain ⟨c1, c2⟩ := arg_pos_pi hC
  have := int_zero _ k (by rw [abs_lt]; constructor <;> linarith [Real.pi_pos]) hk
  linarith

lemma exp_three (t : ℝ) : exp (((3 * t : ℝ) : ℂ) * I) = exp (t * I) ^ 3 := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

open TuriMath.MorleyTrisector.B in
lemma pos_case (A B C : ℂ) (hpos : 0 < ((C - A) / (B - A)).im) :
    (∃ P Q R : ℂ, IsMorley A B C P Q R) ∧
    ∀ P Q R : ℂ, IsMorley A B C P Q R → dist P Q = dist Q R ∧ dist Q R = dist R P := by
  have hcr : 0 < cr (C - A) (B - A) := cr_pos_of_im hpos
  have hB : 0 < ((A - B) / (C - B)).im :=
    im_pos_of_cr (by simp only [cr, sub_re, sub_im] at hcr ⊢; linarith)
  have hC : 0 < ((B - C) / (A - C)).im :=
    im_pos_of_cr (by simp only [cr, sub_re, sub_im] at hcr ⊢; linarith)
  have hsum := angle_sum hpos hB hC
  have hBA : B - A ≠ 0 := fun h => by simp [h] at hpos
  have hCB : C - B ≠ 0 := fun h => by simp [h] at hB
  have hAB : A - B ≠ 0 := fun h => hBA (by linear_combination -h)
  obtain ⟨α, hα⟩ : ∃ α, α = arg ((C - A) / (B - A)) / 3 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = arg ((A - B) / (C - B)) / 3 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = arg ((B - C) / (A - C)) / 3 := ⟨_, rfl⟩
  obtain ⟨a1, a2⟩ := arg_pos_pi hpos
  obtain ⟨b1, b2⟩ := arg_pos_pi hB
  obtain ⟨c1, c2⟩ := arg_pos_pi hC
  have hα0 : 0 < α := by rw [hα]; linarith
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hs3 : α + β + γ = π / 3 := by rw [hα, hβ, hγ]; linarith
  have hM : ∀ P Q R : ℂ, IsMorley A B C P Q R ↔
      (R = A + (B - A) * K (exp (α * I)) (exp (β * I)) ∧
       P = B + (C - B) * K (exp (β * I)) (exp (γ * I)) ∧
       Q = C + (A - C) * K (exp (γ * I)) (exp (α * I))) := by
    intro P Q R
    unfold IsMorley
    rw [pair_K (X0 := A) (X1 := B) (X2 := C) (T := R) hpos.ne' hB.ne' hα.symm hβ.symm hα0 hβ0
        (by linarith),
      pair_K (X0 := B) (X1 := C) (X2 := A) (T := P) hB.ne' hC.ne' hβ.symm hγ.symm hβ0 hγ0
        (by linarith),
      pair_K (X0 := C) (X1 := A) (X2 := B) (T := Q) hC.ne' hpos.ne' hγ.symm hα.symm hγ0 hα0
        (by linarith)]
  -- the vertex `C` in terms of `A`, `B` and the angles
  have hzA : (C - A) / (B - A) = K (exp (α * I) ^ 3) (exp (β * I) ^ 3) := by
    have e : 1 - (C - A) / (B - A) = ((A - B) / (C - B))⁻¹ := by
      field_simp; ring
    have h2 := (two_ray (a := arg ((C - A) / (B - A))) (b := arg ((A - B) / (C - B))) a1 b1
      (by linarith) ((C - A) / (B - A))).mp ⟨rfl, by rw [e, arg_inv_im hB.ne']⟩
    have h3a : arg ((C - A) / (B - A)) = 3 * α := by linarith
    have h3b : arg ((A - B) / (C - B)) = 3 * β := by linarith
    rw [h3a, h3b, exp_three, exp_three] at h2
    exact h2
  have hC' : C = A + (B - A) * K (exp (α * I) ^ 3) (exp (β * I) ^ 3) := by
    rw [← hzA]; field_simp; ring
  have huvw : exp (α * I) * exp (β * I) * exp (γ * I) = exp ((π / 3 : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← hs3]; congr 1; push_cast; ring
  have hz := zeta_rel
  rw [← huvw] at hz
  have n1 := one_sub_ne hα0 hβ0 (by linarith)
  have n2 := one_sub_ne hβ0 hγ0 (by linarith)
  have n3 := one_sub_ne hγ0 hα0 (by linarith)
  have n4 := one_sub_ne (a := 3 * α) (b := 3 * β) (by linarith) (by linarith) (by linarith)
  rw [exp_three, exp_three] at n4
  have hF := alg _ _ _ hz n1 n2 (by rwa [mul_comm] at n3 ⊢) n4
  set u := exp (α * I)
  set v := exp (β * I)
  set w := exp (γ * I)
  have hRP : (A + (B - A) * K u v) - (B + (C - B) * K v w) =
      (u * v * w) * ((C + (A - C) * K w u) - (B + (C - B) * K v w)) := by
    have : ((A + (B - A) * K u v) - (B + (C - B) * K v w)) -
        (u * v * w) * ((C + (A - C) * K w u) - (B + (C - B) * K v w)) =
        (B - A) * (-1 + K u v - (K (u ^ 3) (v ^ 3) - 1) * K v w -
          (u * v * w) * ((K (u ^ 3) (v ^ 3) - 1) * (1 - K v w) - K (u ^ 3) (v ^ 3) * K w u)) := by
      rw [hC']; ring
    rw [hF, mul_zero] at this
    linear_combination this
  have hn1 : ‖u * v * w‖ = 1 := by rw [huvw]; exact norm_zeta
  have hn2 : ‖1 - u * v * w‖ = 1 := by
    have h : (u * v * w) * (1 - u * v * w) = 1 := by linear_combination -hz
    have := congrArg norm h
    rw [norm_mul, hn1, one_mul, norm_one] at this
    exact this
  have equil : dist (B + (C - B) * K v w) (C + (A - C) * K w u) =
        dist (C + (A - C) * K w u) (A + (B - A) * K u v) ∧
      dist (C + (A - C) * K w u) (A + (B - A) * K u v) =
        dist (A + (B - A) * K u v) (B + (C - B) * K v w) := by
    set Ps := B + (C - B) * K v w
    set Qs := C + (A - C) * K w u
    set Rs := A + (B - A) * K u v
    have hQR : Qs - Rs = (1 - u * v * w) * (Qs - Ps) := by linear_combination -hRP
    have d1 : dist Ps Qs = ‖Qs - Ps‖ := by rw [Complex.dist_eq, norm_sub_rev]
    have d2 : dist Qs Rs = ‖Qs - Ps‖ := by rw [Complex.dist_eq, hQR, norm_mul, hn2, one_mul]
    have d3 : dist Rs Ps = ‖Qs - Ps‖ := by rw [Complex.dist_eq, hRP, norm_mul, hn1, one_mul]
    exact ⟨d1.trans d2.symm, d2.trans d3.symm⟩
  refine ⟨⟨_, _, _, (hM _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  intro P Q R h
  obtain ⟨rfl, rfl, rfl⟩ := (hM _ _ _).mp h
  exact equil

open TuriMath.MorleyTrisector.B in
/-- Morley's theorem in `ℂ` (statement B), by the counter-clockwise case or its mirror image. -/
theorem bstmt : TuriMath.MorleyTrisector.B.Statement := by
  intro A B C hnd
  have hnd' : cr (C - A) (B - A) ≠ 0 := (div_im_ne_iff _ _).mp hnd
  rcases lt_or_gt_of_ne hnd' with hneg | hposc
  · have h : 0 < ((C - B) / (A - B)).im :=
      im_pos_of_cr (by simp only [cr, sub_re, sub_im] at hneg ⊢; linarith)
    obtain ⟨⟨P', Q', R', hM⟩, hall⟩ := pos_case B A C h
    refine ⟨⟨Q', P', R', ?_⟩, ?_⟩
    · unfold IsMorley at hM ⊢; tauto
    · intro P Q R hM2
      have hM3 : IsMorley B A C Q P R := by unfold IsMorley at hM2 ⊢; tauto
      obtain ⟨d1, d2⟩ := hall Q P R hM3
      rw [dist_comm Q P, dist_comm P R] at d1
      rw [dist_comm P R, dist_comm R Q] at d2
      exact ⟨d1.trans d2, d2.symm⟩
  · exact pos_case A B C (im_pos_of_cr hposc)

end TuriMath.MorleyTrisector.Proof

namespace TuriMath.MorleyTrisector

/-- Morley's trisector theorem (statement A), from the proof of B and the locked equivalence. -/
theorem main : TuriMath.MorleyTrisector.A.Statement := equiv.mpr Proof.bstmt

end TuriMath.MorleyTrisector
