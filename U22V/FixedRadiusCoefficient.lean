module
public import U22V.BandCoefficientBound

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexOrder ComplexConjugate
namespace U22V

/-- Integrated determinant divided by n!, the binomial moment of the local count under the
usual determinantal correlation-density hypothesis. -/
def bandBinomialCoefficient {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (A : Set (EuclideanSpace ℝ (Fin d)))
    (R θ : ℝ) (n : ℕ) : ℝ :=
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  (∫ p : Fin n → ProbePoint d S,
    (taggedCorrelation z (fun t : ProbePoint d S => t.1.val)
      (fun t u => apertureBandKernel A R t.2 u.2) p).re
    ∂(Measure.pi fun _ : Fin n => probeMeasure S Ω)) / n.factorial

/-- Quantitative uniform majorant for the integrated DRE16 coefficient. -/
theorem bandBinomialCoefficient_bounds {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure (probeMeasure S Ω)]
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (n : ℕ) :
    0 ≤ bandBinomialCoefficient S Ω A R θ n ∧
    bandBinomialCoefficient S Ω A R θ n ≤
      ((R / (2 * Real.pi)) ^ d * volume.real A * (probeMeasure S Ω).real Set.univ) ^ n /
        n.factorial := by
  let b := (R / (2 * Real.pi)) ^ d * volume.real A
  let ν := probeMeasure S Ω
  let νn := Measure.pi fun _ : Fin n ↦ ν
  let f (p : Fin n → ProbePoint d S) :=
    taggedCorrelation (Complex.exp ((θ : ℂ) * Complex.I)) (fun t ↦ t.1.val)
      (fun t u ↦ apertureBandKernel A R t.2 u.2) p
  have bound (p : Fin n → ProbePoint d S) : 0 ≤ f p ∧ ‖f p‖ ≤ b ^ n :=
    apertureCorrelation_bounds A hA R hR θ p
  have mass : νn.real Set.univ = ν.real Set.univ ^ n := by
    simp [νn, Measure.real, Measure.pi_univ, ENNReal.toReal_pow, ν]
  change 0 ≤ (∫ p, (f p).re ∂νn) / n.factorial ∧
    (∫ p, (f p).re ∂νn) / n.factorial ≤ (b * ν.real Set.univ) ^ n / n.factorial
  constructor
  · exact div_nonneg (integral_nonneg fun p ↦ (Complex.nonneg_iff.mp (bound p).1).1)
      (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := norm_integral_le_of_norm_le_const (μ := νn) (f := fun p ↦ (f p).re) (C := b ^ n)
      (Filter.Eventually.of_forall fun p ↦ (Complex.abs_re_le_norm (f p)).trans (bound p).2)
    rw [mass, ← mul_pow] at h
    exact (le_abs_self _).trans h

theorem bandBinomialCoefficient_summable {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure (probeMeasure S Ω)]
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) : Summable (bandBinomialCoefficient S Ω A R θ) :=
  Summable.of_nonneg_of_le (fun n ↦ (bandBinomialCoefficient_bounds S Ω A hA R hR θ n).1)
    (fun n ↦ (bandBinomialCoefficient_bounds S Ω A hA R hR θ n).2)
    (Real.summable_pow_div_factorial _)


end U22V
