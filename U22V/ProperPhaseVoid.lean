module
public import U22V.FixedRadiusCoefficient
public import U22V.CountVoidInversion

@[expose] public section

/-! Count-law inversion support. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace U22V

/-- The factorial moment property of a DPP restricted to the selected analyzers. Dividing
by n! changes the ordered factorial moment into the expected binomial coefficient. -/
structure BandCountLaw {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (A : Set (EuclideanSpace ℝ (Fin d)))
    (R θ : ℝ) (ρ : Measure ℕ) : Prop where
  integrable_choose : ∀ k, Integrable (fun n : ℕ => (n.choose k : ℝ)) ρ
  determinant_moment : ∀ k, countMoment ρ k = bandBinomialCoefficient S Ω A R θ k

/-- A single subfactorial bound at one phase implies that the integrated Fredholm series
is absolutely convergent. The right side can be the usual (integrated diagonal)^n / n!. -/
theorem bandCountLaw_hasSum {d : ℕ} {S : Finset (Fin 3)}
    {Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))} {A : Set (EuclideanSpace ℝ (Fin d))}
    {R θ C : ℝ} {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ : BandCountLaw S Ω A R θ ρ)
    (bound : ∀ k, bandBinomialCoefficient S Ω A R θ k ≤ C^k / k.factorial) :
    HasSum (fun k => (-1 : ℝ)^k * bandBinomialCoefficient S Ω A R θ k) (ρ.real {0}) := by
  have hsum : Summable (countMoment ρ) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg (fun n => Nat.cast_nonneg _))
      (fun k => (hρ.determinant_moment k).le.trans (bound k)) (Real.summable_pow_div_factorial C)
  simpa only [← hρ.determinant_moment] using countVoid_hasSum ρ hρ.integrable_choose hsum

end U22V
