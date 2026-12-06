module
public import C182Aperture.GramBound
public import C182TriadOp.FixedRadiusCount
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexOrder
namespace C182Aperture

open C182TriadOp U22V

def physicalTrace {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) : ℝ :=
  physicalDiagonal d A R * (probeMeasure S Ω).real Set.univ

theorem physicalTrace_eq_integral {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) :
    let _ := finite_spinApertureMeasure hA
    physicalTrace S Ω A R =
      ∫ p, ‖(taggedKernel S R θ).column (spinApertureMeasure A) p‖ ^ 2 ∂probeMeasure S Ω := by
  let : IsFiniteMeasure (spinApertureMeasure A) := finite_spinApertureMeasure hA
  simp_rw [physicalColumn_energy A hA R hR θ]
  simp [physicalTrace, mul_comm]

def projectedCoefficient {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R θ : ℝ) (m k : ℕ) : ℝ :=
  (∫ p : Fin k → ProbePoint d S, (sampleDet (physicalSection S A hA R θ m) p).re
      ∂Measure.pi (fun _ : Fin k => probeMeasure S Ω)) / k.factorial

/-- The projected factorial coefficients are dominated by T^k/k!,
where T is the integrated physical (unprojected) diagonal. -/
theorem projectedCoefficient_bounds {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (m k : ℕ) :
    0 ≤ projectedCoefficient S Ω A hA R θ m k ∧
    projectedCoefficient S Ω A hA R θ m k ≤ (physicalTrace S Ω A R) ^ k / k.factorial := by
  let : IsFiniteMeasure (probeMeasure S Ω) := finite_probeMeasure_of_bounded S Ω hΩ
  let μ := probeMeasure S Ω
  let μk := Measure.pi (fun _ : Fin k => μ)
  let f : (Fin k → ProbePoint d S) → ℂ := sampleDet (physicalSection S A hA R θ m)
  have bound (p : Fin k → ProbePoint d S) :
      0 ≤ f p ∧ ‖f p‖ ≤ physicalDiagonal d A R ^ k := section_det_bound S A hA R hR θ m p
  have mass : μk.real Set.univ = μ.real Set.univ ^ k := by
    simp [μk, Measure.real, Measure.pi_univ, ENNReal.toReal_pow, μ]
  constructor
  · exact div_nonneg (integral_nonneg fun p => (Complex.nonneg_iff.mp (bound p).1).1)
      (Nat.cast_nonneg _)
  · unfold projectedCoefficient physicalTrace
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := norm_integral_le_of_norm_le_const (μ := μk) (f := fun p => (f p).re)
      (C := physicalDiagonal d A R ^ k)
      (Eventually.of_forall fun p => (Complex.abs_re_le_norm (f p)).trans (bound p).2)
    rw [mass, ← mul_pow] at h
    exact (Real.le_norm_self _).trans h

theorem projectedCoefficient_summable {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (m : ℕ) :
    Summable (fun k => ‖(-1 : ℝ)^k * projectedCoefficient S Ω A hA R θ m k‖) := by
  apply (Real.summable_pow_div_factorial (physicalTrace S Ω A R)).of_nonneg_of_le
    (fun k => norm_nonneg _)
  intro k
  have h := projectedCoefficient_bounds S Ω hΩ A hA R hR θ m k
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg h.1] using h.2

theorem section_det_tendsto {d k : ℕ} (S : Finset (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R θ : ℝ) (p : Fin k → ProbePoint d S) :
    Tendsto (fun m => sampleDet (physicalSection S A hA R θ m) p) atTop
      (𝓝 (sampleDet ((taggedKernel S R θ).modeKernel (spinApertureMeasure A)) p)) := by
  have h : Tendsto (fun m => Matrix.of fun i j =>
        physicalSection S A hA R θ m (p i) (p j)) atTop
      (𝓝 (Matrix.of fun i j => (taggedKernel S R θ).modeKernel (spinApertureMeasure A) (p i) (p j))) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      physicalSection_tendsto S A hA R θ (p i) (p j)
  exact (continuous_id.matrix_det.continuousAt.tendsto.comp h)

/-- Dominated convergence on the actual k-tuple measure. -/
theorem projectedCoefficient_tendsto {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (k : ℕ) :
    Tendsto (fun m => projectedCoefficient S Ω A hA R θ m k) atTop
      (𝓝 (bandBinomialCoefficient S Ω A R θ k)) := by
  let : IsFiniteMeasure (probeMeasure S Ω) := finite_probeMeasure_of_bounded S Ω hΩ
  rw [original_mode_coefficient S Ω A R hR θ k]
  apply Tendsto.div_const
  apply tendsto_integral_of_dominated_convergence (fun _ => physicalDiagonal d A R ^ k)
  · intro m
    exact (Complex.continuous_re.comp (continuous_section_det S A hA R θ m)).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    exact Eventually.of_forall fun p => (Complex.abs_re_le_norm _).trans
      (section_det_bound S A hA R hR θ m p).2
  · exact Eventually.of_forall fun p =>
      Complex.continuous_re.continuousAt.tendsto.comp (section_det_tendsto S A hA R θ p)

def projectedHoleSeries {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d)))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R θ : ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, (-1:ℝ)^k * projectedCoefficient S Ω A hA R θ m k

/-- Interchange the full alternating series and the aperture limit, against
the original conditional BandCountLaw, not an assumed Fredholm identity. -/
theorem projectedHoleSeries_tendsto {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ)
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (hρ : BandCountLaw S Ω A R θ ρ) :
    Tendsto (projectedHoleSeries S Ω A hA R θ) atTop (𝓝 (ρ.real {0})) := by
  have hh := boundedBand_hole_series S hΩ hA hR hρ
  rw [← hh.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence
    (Real.summable_pow_div_factorial (physicalTrace S Ω A R))
  · intro k
    exact tendsto_const_nhds.mul (projectedCoefficient_tendsto S Ω hΩ A hA R hR θ k)
  · exact Eventually.of_forall fun m k => by
      have h := projectedCoefficient_bounds S Ω hΩ A hA R hR θ m k
      simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg h.1] using h.2

end C182Aperture
