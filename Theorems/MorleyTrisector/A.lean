import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Morley's trisector theorem: statement A (Noether)

Source (Wikipedia, "Morley's trisector theorem", lead, copied 2026-11-29;
Freek Wiedijk, *Formalizing 100 Theorems*, item 84):
> In plane geometry, Morley's trisector theorem states that in any triangle, the three points of
> intersection of the adjacent angle trisectors form an equilateral triangle, called the first
> Morley triangle or simply the Morley triangle.
-/

namespace TuriMath.MorleyTrisector.A

open EuclideanGeometry

/-- The Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- `trisector V S O` is the angle trisector at vertex `V` of the angle `∠ S V O` that lies
**nearer the side `V S`**, as an open ray from `V` (the vertex itself left out):
the points `X ≠ V` with `∠ X V S = ∠ S V O / 3` and `∠ X V O = 2 · (∠ S V O / 3)`.

Why this is exactly one ray when `0 < ∠ S V O < π`: in the plane, the points `X ≠ V` with
`∠ X V S = θ/3` form two rays, mirror images in the line `V S`. The one inside the angle makes
`2θ/3` with `V O`; the mirror ray makes `min (4θ/3) (2π - 4θ/3)` with `V O`, which equals `2θ/3`
only if `θ = 0` or `θ = π`. Leaving out `V` changes no intersection point below, since no vertex
lies on a trisector from another vertex. -/
def trisector (V S O : Pt) : Set Pt :=
  {X | X ≠ V ∧ ∠ X V S = ∠ S V O / 3 ∧ ∠ X V O = 2 * (∠ S V O / 3)}

/-- `P Q R` are the points where adjacent trisectors of triangle `A B C` meet:
`P` is on the trisectors at `B` and at `C` nearest the side `B C`; `Q` is on those at `C` and `A`
nearest `C A`; `R` is on those at `A` and `B` nearest `A B`. -/
def IsMorley (A B C P Q R : Pt) : Prop :=
  (P ∈ trisector B C A ∧ P ∈ trisector C B A) ∧
  (Q ∈ trisector C A B ∧ Q ∈ trisector A C B) ∧
  (R ∈ trisector A B C ∧ R ∈ trisector B A C)

/-- Morley's trisector theorem.

Mapping from the source quote to Lean, one line each:
* "plane geometry"            → points of `Pt = EuclideanSpace ℝ (Fin 2)`, the Euclidean plane,
                                with Mathlib's `dist` and unoriented angle `∠` (`EuclideanGeometry.angle`).
* "in any triangle"           → `∀ A B C`, with `AffineIndependent ℝ ![A, B, C]` (a nondegenerate
                                triangle; so each angle lies strictly between 0 and π).
* "angle trisectors"          → `trisector V S O`: a ray from vertex `V` that splits `∠ S V O`
                                into `1/3` (towards `S`) and `2/3` (towards `O`), using Mathlib's `∠`.
* "adjacent"                  → for each side, the two trisectors (one from each end) nearest that
                                side, as in the issue's note: see `IsMorley`.
* "the three points of intersection" → `IsMorley A B C P Q R`. The definite article says the
                                points exist, so the statement asserts existence (`∃ P Q R, …`)
                                rather than assuming it. Two rays from different points meet in at
                                most one point, so "the" needs no separate uniqueness claim; the
                                second conjunct is about every such `P Q R`.
* "form ... triangle"          → `AffineIndependent ℝ ![P, Q, R]` (a genuine, nondegenerate triangle).
* "equilateral"               → `dist P Q = dist Q R ∧ dist Q R = dist R P`.
* "called the first Morley triangle" → a name only; nothing to formalize.
-/
def Statement : Prop :=
  ∀ A B C : Pt, AffineIndependent ℝ ![A, B, C] →
    (∃ P Q R : Pt, IsMorley A B C P Q R) ∧
    ∀ P Q R : Pt, IsMorley A B C P Q R →
      AffineIndependent ℝ ![P, Q, R] ∧ dist P Q = dist Q R ∧ dist Q R = dist R P

/-! ## Sanity section

The only hypothesis is that `A B C` is a nondegenerate triangle; we show one exists.
The `IsMorley` hypothesis of the second conjunct cannot be vacuous for a proof of `Statement`,
because the first conjunct demands that Morley points exist. -/

/-- A nondegenerate triangle in the plane: (0,0), (1,0), (0,1). -/
example : AffineIndependent ℝ ![(!₂[0, 0] : Pt), !₂[1, 0], !₂[0, 1]] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg i
  have hu : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    decide
  have h0 := congrFun (congrArg (⇑) hg) 0
  have h1 := congrFun (congrArg (⇑) hg) 1
  simp [hu] at h0 h1
  obtain ⟨i, hi⟩ := i
  fin_cases i
  · exact absurd rfl hi
  · simpa using h0
  · simpa using h1

end TuriMath.MorleyTrisector.A
