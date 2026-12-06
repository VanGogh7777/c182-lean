module
public import C182TriadOp.DRE16
public import U22V.FiniteRadiusProperHole

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Function
open scoped InnerProductSpace ComplexConjugate InnerProduct
namespace C182TriadOp
open U22V

/-- At every order the actual continuum mode Gram gives the exact
determinant-series coefficient of the original local-probe count model. -/
theorem original_mode_coefficient {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (n : ℕ) :
    bandBinomialCoefficient S Ω A R θ n =
      (∫ p : Fin n → ProbePoint d S,
        (sampleDet ((taggedKernel S R θ).modeKernel (spinApertureMeasure A)) p).re
        ∂Measure.pi (fun _ : Fin n => probeMeasure S Ω)) / n.factorial := by
  dsimp only [bandBinomialCoefficient]
  apply congrArg (fun t : ℝ => t / n.factorial)
  apply integral_congr_ae
  filter_upwards with p
  congr 1
  unfold taggedCorrelation sampleDet
  congr 1
  ext i j
  exact (spinAmplitude_modeGram A R hR θ (p i) (p j)).symm

/-- The count-to-operator-kernel bridge is at the level of its absolutely
convergent determinant series. It needs the genuine factorial-moment
hypothesis for the count; it does not call that assumption a point-process
construction or a trace-class operator Fredholm formula. -/
theorem original_mode_hole_series {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (hA : volume A ≠ ⊤) (R : ℝ) (hR : 0 ≤ R) (θ : ℝ)
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (hρ : BandCountLaw S Ω A R θ ρ) :
    HasSum (fun n => (-1:ℝ)^n *
      ((∫ p : Fin n → ProbePoint d S,
        (sampleDet ((taggedKernel S R θ).modeKernel (spinApertureMeasure A)) p).re
        ∂Measure.pi (fun _ : Fin n => probeMeasure S Ω)) / n.factorial)) (ρ.real {0}) := by
  have h := boundedBand_hole_series S hΩ hA hR hρ
  simp_rw [original_mode_coefficient S Ω A R hR θ] at h
  exact h

end C182TriadOp
