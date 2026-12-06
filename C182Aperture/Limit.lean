module
public import C182Aperture.FiniteDual
public import C182Aperture.Minors

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function Module
open scoped Topology
namespace C182Aperture

open U22V C182TriadOp

def sectionHoleDeterminant {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R θ : ℝ) (m : ℕ) : ℝ :=
  ((1 - sectionOutput S Ω hΩ A hA R θ m).det).re

/-- Exactly each finite determinant, not merely its leading moments.
Every tagged subset uses the same aperture projection and basis. -/
theorem projectedHoleSeries_eq_outputDet {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (m : ℕ) :
    projectedHoleSeries S Ω A hA R θ m = sectionHoleDeterminant S Ω hΩ A hA R θ m := by
  unfold projectedHoleSeries
  simp_rw [projectedCoefficient_eq_finite_tuple_sum S Ω hΩ A hA R hR θ m]
  exact alternating_minor_sum_eval _

/-- At fixed scale, finite determinants of the genuine physical aperture
compressions converge to the original hole mass **conditional on the exact
BandCountLaw**. This does not construct that law or assert a general
infinite-dimensional Fredholm determinant or a large-radius estimate. -/
theorem physical_sectionDet_tendsto_hole {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ)
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (hρ : BandCountLaw S Ω A R θ ρ) :
    Tendsto (sectionHoleDeterminant S Ω hΩ A hA R θ) atTop (𝓝 (ρ.real {0})) := by
  have h : projectedHoleSeries S Ω A hA R θ = sectionHoleDeterminant S Ω hΩ A hA R θ :=
    funext (projectedHoleSeries_eq_outputDet S Ω hΩ A hA R hR θ)
  rw [← h]
  exact projectedHoleSeries_tendsto S Ω hΩ A hA R hR θ ρ hρ

end C182Aperture
