module
public import U22V.ProperPhaseVoid
public import U22V.BandCoefficientBound

@[expose] public section

/-! Finite-radius series support for bounded-window count laws. -/
noncomputable section
open MeasureTheory
namespace U22V

/-- The Fourier determinant's Fredholm series equals the zero-count event of the
observed process on any selected pocket set. The uniform summability bound is derived
from the constant diagonal of the actual positive Fourier-spin Gram matrix. -/
theorem boundedBand_hole_series {d : ℕ} (S : Finset (Fin 3))
    {Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))} (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : volume A ≠ ⊤) {R θ : ℝ} (hR : 0 ≤ R)
    {ρ : Measure ℕ} [IsProbabilityMeasure ρ] (hρ : BandCountLaw S Ω A R θ ρ) :
    HasSum (fun k => (-1 : ℝ)^k * bandBinomialCoefficient S Ω A R θ k) (ρ.real {0}) := by
  let _ := finite_probeMeasure_of_bounded S Ω hΩ
  exact bandCountLaw_hasSum hρ (fun n => (bandBinomialCoefficient_bounds S Ω A hA R hR θ n).2)

end U22V
