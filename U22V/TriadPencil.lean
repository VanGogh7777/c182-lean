module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! Anchor: DRE16/TRIAD.md. Scope: Exact determinant of the shifted three-tag Gram matrix over any characteristic-zero field, with conjugate reciprocal phases. No asymptotic assumption. -/
noncomputable section
namespace U22V
open scoped BigOperators
def triadPencil {K : Type*} [Field K] (t z w : K) : Matrix (Fin 3) (Fin 3) K :=
  !![t, 1/2, w/2; 1/2, t, 1/2; z/2, 1/2, t]
theorem triad_det {K : Type*} [Field K] [CharZero K] (t z w : K) (h : z*w=1) :
    (triadPencil t z w).det = t^3-3*t/4+(z+w)/8 := by
  rw [Matrix.det_fin_three];simp [triadPencil]
  linear_combination -(t/4)*h
end U22V
