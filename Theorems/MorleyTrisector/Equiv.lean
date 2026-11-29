import Theorems.MorleyTrisector.A
import Theorems.MorleyTrisector.B

/-!
# Morley's trisector theorem: statements A and B are equivalent (Euler)

A lives in `EuclideanSpace ℝ (Fin 2)` with unoriented angles, B in `ℂ` with `Complex.arg`.
We transport along the linear isometry `e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` and show, for a
nondegenerate triangle, that A's trisector condition (unoriented angles) is B's (signed `arg`),
that nondegeneracy agrees, and that all three conclusions agree (with the distinctness of the
Morley points, which A's conclusion needs and B's does not state, proved from the trisector
angles themselves).  Neither statement is proved here: each direction of `equiv` takes the
other statement as a hypothesis and uses it.
-/

namespace TuriMath.MorleyTrisector.Equiv

open Complex EuclideanGeometry Real

abbrev PtA := TuriMath.MorleyTrisector.A.Pt

/-- The isometry from `ℂ` to the Euclidean plane. -/
noncomputable def e : ℂ ≃ₗᵢ[ℝ] PtA := Complex.orthonormalBasisOneI.repr

/-! ### Arguments -/

lemma abs_arg_pos {w : ℂ} (h : w.im ≠ 0) : 0 < |arg w| ∧ |arg w| < π := by
  have h0 : arg w ≠ 0 := fun h' => h ((arg_eq_zero_iff.mp h').2)
  have h1 : arg w ≠ π := fun h' => h ((arg_eq_pi_iff.mp h').2)
  refine ⟨abs_pos.mpr h0, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [neg_pi_lt_arg w]
  · exact lt_of_le_of_ne (arg_le_pi w) h1

lemma int_zero (y : ℝ) (k : ℤ) (hy : |y| < 2 * π) (h : y = 2 * π * k) : y = 0 := by
  rw [h, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos pi_pos] at hy
  have h1 : |(k:ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have h2 : |k| < 1 := by exact_mod_cast h1
  have : k = 0 := Int.abs_lt_one_iff.mp h2
  subst this; simp [h]

lemma noint (x c : ℝ) (k : ℤ) (hc : c ≠ 0) (hc2 : |c| ≤ 2) (hx : |x| < π) (hx0 : x ≠ 0)
    (h : c * x = 2 * π * k) : False := by
  have h1 : |c * x| < 2 * π := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg c, Real.pi_pos]
  have := int_zero _ k h1 h
  rcases mul_eq_zero.mp this with h | h <;> contradiction

lemma key (w z : ℂ) (hw : w.im ≠ 0) :
    (z ≠ 0 ∧ |arg z| = |arg w| / 3 ∧ |arg (z / w)| = 2 * (|arg w| / 3)) ↔
      arg z = arg w / 3 := by
  have hw0 : w ≠ 0 := fun h => hw (by simp [h])
  obtain ⟨hpos, hlt⟩ := abs_arg_pos hw
  have hβ0 : arg w ≠ 0 := fun h => by simp [h] at hpos
  constructor
  · rintro ⟨hz, h1, h2⟩
    have hd : (arg (z / w) : Real.Angle) = (arg z : Real.Angle) - arg w :=
      arg_div_coe_angle hz hw0
    by_contra hne
    have h1' : |arg z| = |arg w / 3| := by rw [abs_div]; rw [h1]; norm_num
    have hneg : arg z = -(arg w / 3) := by
      rcases abs_eq_abs.mp h1' with h | h
      · exact absurd h hne
      · exact h
    rw [hneg] at hd
    have hd2 : (arg (z / w) : Real.Angle) = ((-(arg w / 3) - arg w : ℝ) : Real.Angle) := by
      rw [hd]; push_cast; rfl
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hd2
    have h2' : arg (z / w) = 2 * (|arg w| / 3) ∨ arg (z / w) = -(2 * (|arg w| / 3)) :=
      abs_eq (by positivity) |>.mp h2
    rcases abs_cases (arg w) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha] at h2' <;>
      rcases h2' with h2' | h2' <;> rw [h2'] at hk
    · exact noint (arg w) 2 k (by norm_num) (by norm_num) (by rw [abs_of_nonneg hb] at hlt ⊢; exact hlt)
        hβ0 (by linarith)
    · exact noint (arg w) (2/3) k (by norm_num) (by norm_num) (by rw [abs_of_nonneg hb] at hlt ⊢; exact hlt)
        hβ0 (by linarith)
    · exact noint (arg w) (2/3) k (by norm_num) (by norm_num) (by rw [abs_of_neg hb] at hlt ⊢; exact hlt)
        hβ0 (by linarith)
    · exact noint (arg w) 2 k (by norm_num) (by norm_num) (by rw [abs_of_neg hb] at hlt ⊢; exact hlt)
        hβ0 (by linarith)
  · intro hα
    have hz : z ≠ 0 := by
      intro h; rw [h, arg_zero] at hα; apply hβ0; linarith
    refine ⟨hz, by rw [hα, abs_div]; norm_num, ?_⟩
    have hd : (arg (z / w) : Real.Angle) = (arg z : Real.Angle) - arg w :=
      arg_div_coe_angle hz hw0
    rw [hα] at hd
    have hd2 : (arg (z / w) : Real.Angle) = ((-(2 * arg w / 3) : ℝ) : Real.Angle) := by
      rw [hd]; push_cast
      rw [← Real.Angle.coe_sub]; congr 1; ring
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hd2
    have hbd : |arg (z / w)| ≤ π := abs_arg_le_pi _
    have h0 := int_zero _ k (by
      have : |arg (z / w) - -(2 * arg w / 3)| ≤ |arg (z / w)| + |2 * arg w / 3| := by
        simpa using abs_add_le (arg (z / w)) (2 * arg w / 3)
      have h3 : |2 * arg w / 3| = 2 * (|arg w| / 3) := by
        rw [abs_div, abs_mul]; norm_num; ring
      linarith [Real.pi_pos]) hk
    have : arg (z / w) = -(2 * arg w / 3) := by linarith
    rw [this, abs_neg, abs_div, abs_mul]; norm_num; ring

/-! ### Nondegeneracy -/

/-- cross product of two complex numbers read as plane vectors -/
def cr (a b : ℂ) : ℝ := a.im * b.re - a.re * b.im

lemma div_im_ne_iff (a b : ℂ) : (a / b).im ≠ 0 ↔ cr a b ≠ 0 := by
  by_cases hb : b = 0
  · simp [hb, cr]
  · have hn : normSq b ≠ 0 := (normSq_pos.mpr hb).ne'
    have : (a / b).im = cr a b / normSq b := by rw [div_im]; unfold cr; ring
    rw [this]; simp [hn]

lemma proj_eq {u v : ℂ} (hu : u ≠ 0) (h : cr v u = 0) :
    v = (((v * (starRingEnd ℂ) u).re / normSq u : ℝ) : ℂ) * u := by
  have hn : normSq u ≠ 0 := (normSq_pos.mpr hu).ne'
  rw [normSq_apply] at hn
  have hn : u.re ^ 2 + u.im ^ 2 ≠ 0 := fun h0 => hn (by linarith [sq u.re, sq u.im])
  unfold cr at h
  apply Complex.ext
  · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, conj_re, conj_im,
      normSq_apply]
    field_simp
    linear_combination (-u.im) * h
  · simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, conj_re, conj_im, mul_re,
      normSq_apply]
    field_simp
    linear_combination (u.re) * h

lemma collinear_iff_cr (a b c : ℂ) :
    Collinear ℝ ({a, b, c} : Set ℂ) ↔ cr (c - a) (b - a) = 0 := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨r1, h1⟩ := hv b (by simp)
    obtain ⟨r2, h2⟩ := hv c (by simp)
    rw [h1, h2]; simp [cr]; ring
  · intro h
    by_cases hb : b = a
    · refine ⟨c - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hb]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨b - a, ?_⟩
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      have hn : normSq (b - a) ≠ 0 := (normSq_pos.mpr (sub_ne_zero.mpr hb)).ne'
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · have := proj_eq (sub_ne_zero.mpr hb) h
        exact ⟨_, by rw [vadd_eq_add, real_smul, ← this]; ring⟩

lemma affInd_iff (a b c : ℂ) : AffineIndependent ℝ ![a, b, c] ↔ cr (c - a) (b - a) ≠ 0 := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_cr]

lemma affInd_e (a b c : ℂ) :
    AffineIndependent ℝ ![e a, e b, e c] ↔ AffineIndependent ℝ ![a, b, c] := by
  have : ![e a, e b, e c] = (e.toLinearEquiv.toAffineEquiv) ∘ ![a, b, c] := by
    ext i; fin_cases i <;> rfl
  rw [this, AffineEquiv.affineIndependent_iff]

/-! ### Trisectors -/

lemma angle_e (x v s : ℂ) :
    ∠ (e x) (e v) (e s) = InnerProductGeometry.angle (x - v) (s - v) := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← map_sub, ← map_sub]
  exact e.toLinearIsometry.angle_map _ _

lemma tri_iff {v s o x : ℂ} (h : ((o - v) / (s - v)).im ≠ 0) :
    e x ∈ TuriMath.MorleyTrisector.A.trisector (e v) (e s) (e o) ↔
      TuriMath.MorleyTrisector.B.OnTrisector v s o x := by
  have hs : s - v ≠ 0 := fun h' => h (by simp [h'])
  have ho : o - v ≠ 0 := fun h' => h (by simp [h'])
  have hw : ((o - v) / (s - v)).im ≠ 0 := h
  unfold TuriMath.MorleyTrisector.A.trisector TuriMath.MorleyTrisector.B.OnTrisector
  simp only [Set.mem_setOf_eq, angle_e, e.injective.ne_iff]
  by_cases hx : x = v
  · subst hx
    obtain ⟨hpos, -⟩ := abs_arg_pos hw
    have hβ0 : arg ((o - x) / (s - x)) ≠ 0 := fun h => by simp [h] at hpos
    simp only [ne_eq, not_true_eq_false, false_and, false_iff, sub_self, zero_div, arg_zero]
    intro h'; apply hβ0; linarith
  · have hxv : x - v ≠ 0 := sub_ne_zero.mpr hx
    have hz := key ((o - v) / (s - v)) ((x - v) / (s - v)) hw
    have e1 : InnerProductGeometry.angle (x - v) (s - v) = |arg ((x - v) / (s - v))| :=
      Complex.angle_eq_abs_arg hxv hs
    have e2 : InnerProductGeometry.angle (s - v) (o - v) = |arg ((o - v) / (s - v))| := by
      rw [InnerProductGeometry.angle_comm]; exact Complex.angle_eq_abs_arg ho hs
    have e3 : InnerProductGeometry.angle (x - v) (o - v) =
        |arg (((x - v) / (s - v)) / ((o - v) / (s - v)))| := by
      rw [div_div_div_cancel_right₀ hs]; exact Complex.angle_eq_abs_arg hxv ho
    rw [e1, e2, e3, ← hz]
    have : (x - v) / (s - v) ≠ 0 := div_ne_zero hxv hs
    simp [hx, this]


abbrev IsMA := TuriMath.MorleyTrisector.A.IsMorley
abbrev IsMB := TuriMath.MorleyTrisector.B.IsMorley

lemma nd_perm {a b c v s o : ℂ} (hnd : cr (c - a) (b - a) ≠ 0)
    (hv : cr (o - v) (s - v) = cr (c - a) (b - a) ∨ cr (o - v) (s - v) = -cr (c - a) (b - a)) :
    ((o - v) / (s - v)).im ≠ 0 := by
  rw [div_im_ne_iff]
  rcases hv with h | h <;> rw [h] <;> simpa using hnd

lemma morley_iff {a b c p q r : ℂ} (hnd : cr (c - a) (b - a) ≠ 0) :
    IsMA (e a) (e b) (e c) (e p) (e q) (e r) ↔ IsMB a b c p q r := by
  have n1 := nd_perm (v := a) (s := b) (o := c) hnd (Or.inl rfl)
  have n2 := nd_perm (v := b) (s := a) (o := c) hnd
    (Or.inr (by simp only [cr, sub_re, sub_im]; ring))
  have n3 := nd_perm (v := b) (s := c) (o := a) hnd
    (Or.inl (by simp only [cr, sub_re, sub_im]; ring))
  have n4 := nd_perm (v := c) (s := b) (o := a) hnd
    (Or.inr (by simp only [cr, sub_re, sub_im]; ring))
  have n5 := nd_perm (v := c) (s := a) (o := b) hnd
    (Or.inl (by simp only [cr, sub_re, sub_im]; ring))
  have n6 := nd_perm (v := a) (s := c) (o := b) hnd
    (Or.inr (by simp only [cr, sub_re, sub_im]; ring))
  unfold IsMA IsMB TuriMath.MorleyTrisector.A.IsMorley TuriMath.MorleyTrisector.B.IsMorley
  rw [tri_iff n1, tri_iff n2, tri_iff n3, tri_iff n4, tri_iff n5, tri_iff n6]
  tauto

lemma real_aux (a1 a2 b1 b2 : ℝ) (hb : b1 ^ 2 + b2 ^ 2 = a1 ^ 2 + a2 ^ 2)
    (hd : (a1 - b1) ^ 2 + (a2 - b2) ^ 2 = a1 ^ 2 + a2 ^ 2) (hc : b2 * a1 - b1 * a2 = 0) :
    a1 = 0 ∧ a2 = 0 := by
  have hd' : a1 * b1 + a2 * b2 = (a1 ^ 2 + a2 ^ 2) / 2 := by nlinarith
  have h3 : (a1 * b1 + a2 * b2) ^ 2 + (a2 * b1 - a1 * b2) ^ 2 =
      (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by ring
  have hc' : a2 * b1 - a1 * b2 = 0 := by linarith
  rw [hb, hc', hd'] at h3
  have h4 : (a1 ^ 2 + a2 ^ 2) * (a1 ^ 2 + a2 ^ 2) = 0 := by nlinarith
  have h5 := mul_self_eq_zero.mp h4
  constructor <;> nlinarith [sq_nonneg a1, sq_nonneg a2]

lemma equi_cr {p q r : ℂ} (hpq : p ≠ q) (d1 : dist p q = dist q r) (d2 : dist q r = dist r p) :
    cr (r - p) (q - p) ≠ 0 := by
  intro hc
  have e1 : ‖p - q‖ ^ 2 = ‖q - r‖ ^ 2 := by rw [← Complex.dist_eq, ← Complex.dist_eq, d1]
  have e2 : ‖q - r‖ ^ 2 = ‖r - p‖ ^ 2 := by rw [← Complex.dist_eq, ← Complex.dist_eq, d2]
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im] at e1 e2
  simp only [cr, sub_re, sub_im] at hc
  obtain ⟨h1, h2⟩ := real_aux (q.re - p.re) (q.im - p.im) (r.re - p.re) (r.im - p.im)
    (by nlinarith) (by nlinarith) (by linarith)
  exact hpq (Complex.ext (by linarith) (by linarith))

lemma ne_PQ {A B C P Q R : PtA} (hind : AffineIndependent ℝ ![A, B, C])
    (h : IsMA A B C P Q R) : P ≠ Q := by
  obtain ⟨⟨-, hP2⟩, ⟨hQ1, -⟩, -⟩ := h
  have h1 := hP2.2.2
  have h2 := hQ1.2.1
  have hx : ∠ B C A ≠ 0 := by
    intro h0
    have hc := collinear_of_angle_eq_zero h0
    rw [affineIndependent_iff_not_collinear_set] at hind
    apply hind
    have : ({B, C, A} : Set PtA) = {A, B, C} := by ext; simp; tauto
    rwa [this] at hc
  rintro rfl
  rw [angle_comm A C B] at h2
  apply hx; linarith

end TuriMath.MorleyTrisector.Equiv

namespace TuriMath.MorleyTrisector

open Equiv in
theorem equiv : TuriMath.MorleyTrisector.A.Statement ↔ TuriMath.MorleyTrisector.B.Statement := by
  constructor
  · intro hA a b c hnd
    have hnd' : cr (c - a) (b - a) ≠ 0 := (div_im_ne_iff _ _).mp hnd
    have hind : AffineIndependent ℝ ![e a, e b, e c] :=
      (affInd_e _ _ _).mpr ((affInd_iff _ _ _).mpr hnd')
    obtain ⟨⟨P, Q, R, hM⟩, hall⟩ := hA _ _ _ hind
    refine ⟨⟨e.symm P, e.symm Q, e.symm R, ?_⟩, ?_⟩
    · have hM2 : IsMA (e a) (e b) (e c) (e (e.symm P)) (e (e.symm Q)) (e (e.symm R)) := by
        simpa using hM
      exact (morley_iff hnd').mp hM2
    · intro p q r hM'
      obtain ⟨-, d1, d2⟩ := hall _ _ _ ((morley_iff hnd').mpr hM')
      simp only [e.dist_map] at d1 d2
      exact ⟨d1, d2⟩
  · intro hB A B C hind
    obtain ⟨a, rfl⟩ := e.surjective A
    obtain ⟨b, rfl⟩ := e.surjective B
    obtain ⟨c, rfl⟩ := e.surjective C
    have hnd' : cr (c - a) (b - a) ≠ 0 := (affInd_iff _ _ _).mp ((affInd_e _ _ _).mp hind)
    obtain ⟨⟨p, q, r, hM⟩, hall⟩ := hB a b c ((div_im_ne_iff _ _).mpr hnd')
    refine ⟨⟨e p, e q, e r, (morley_iff hnd').mpr hM⟩, ?_⟩
    intro P Q R hM'
    obtain ⟨p, rfl⟩ := e.surjective P
    obtain ⟨q, rfl⟩ := e.surjective Q
    obtain ⟨r, rfl⟩ := e.surjective R
    obtain ⟨d1, d2⟩ := hall p q r ((morley_iff hnd').mp hM')
    have hpq : p ≠ q := fun h => ne_PQ hind hM' (by rw [h])
    refine ⟨(affInd_e _ _ _).mpr ((affInd_iff _ _ _).mpr (equi_cr hpq d1 d2)), ?_, ?_⟩
    · rw [e.dist_map, e.dist_map]; exact d1
    · rw [e.dist_map, e.dist_map]; exact d2

end TuriMath.MorleyTrisector
