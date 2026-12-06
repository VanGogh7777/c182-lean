module
public import C182Aperture.Common
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexOrder ComplexConjugate
namespace C182Aperture

open C182TriadOp U22V

/-- Complex Hilbert Gram Hadamard bound. Normalize each nonzero vector first,
then reuse the proven unit-diagonal eigenvalue AM–GM inequality. -/
theorem norm_det_gram_le_product {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (v : Fin n → H) :
    ‖(Matrix.gram ℂ v).det‖ ≤ ∏ j, ‖v j‖ ^ 2 := by
  classical
  by_cases h : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := h
    rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp [Matrix.gram,hi]),norm_zero]
    exact Finset.prod_nonneg fun j _ => sq_nonneg ‖v j‖
  push Not at h
  let u : Fin n → H := fun i => (((‖v i‖)⁻¹ : ℝ) : ℂ) • v i
  let c : Fin n → ℂ := fun i => (‖v i‖ : ℂ)
  have hu (i : Fin n) : ‖u i‖ = 1 := by
    simp [u, norm_smul, Complex.norm_real,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h i))]
  have scale (i : Fin n) : c i • u i = v i := by
    change ((‖v i‖ : ℝ) : ℂ) • (((‖v i‖)⁻¹ : ℝ) : ℂ) • v i = v i
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (h i)),
      Complex.ofReal_one, one_smul]
  have hd (i : Fin n) : Matrix.gram ℂ u i i = (1 : ℂ) := by
    simp [Matrix.gram, inner_self_eq_norm_sq_to_K, hu i]
  have hdet := norm_det_le_const_diag_pow (Matrix.posSemidef_gram ℂ u) 1 (by simpa using hd)
  rw [one_pow] at hdet
  have eqn : Matrix.gram ℂ v = Matrix.diagonal c * Matrix.gram ℂ u * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    conv_lhs => rw [Matrix.gram_apply, ← scale i, ← scale j]
    simp only [inner_smul_left, inner_smul_right, c, Complex.conj_ofReal, Matrix.gram_apply]
    ring
  rw [eqn, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_mul]
  have hn (i : Fin n) : ‖c i‖ = ‖v i‖ := by simp [c]
  simp_rw [norm_prod, hn, pow_two, Finset.prod_mul_distrib]
  have ha : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc
    (∏ i, ‖v i‖) * ‖(Matrix.gram ℂ u).det‖ * (∏ i, ‖v i‖) ≤
        (∏ i, ‖v i‖) * 1 * (∏ i, ‖v i‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdet ha) ha
    _ = _ := by rw [mul_one]

def physicalDiagonal (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) : ℝ :=
  (R / (2 * Real.pi)) ^ d * volume.real A

theorem physicalDiagonal_nonneg (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (R : ℝ) (hR : 0 ≤ R) : 0 ≤ physicalDiagonal d A R := by
  unfold physicalDiagonal
  exact mul_nonneg (pow_nonneg (div_nonneg hR (by positivity)) _) ENNReal.toReal_nonneg

theorem physicalColumn_energy {d : ℕ} {S : Finset (Fin 3)}
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (p : ProbePoint d S) :
    let _ := finite_spinApertureMeasure hA
    ‖(taggedKernel S R θ).column (spinApertureMeasure A) p‖ ^ 2 = physicalDiagonal d A R := by
  let : IsFiniteMeasure (spinApertureMeasure A) := finite_spinApertureMeasure hA
  have hr (i : Fin 3) : phaseGram (Complex.exp ((θ : ℂ)*Complex.I)) i i = 1 := by
    fin_cases i <;> rfl
  dsimp only
  rw [@norm_sq_eq_re_inner ℂ, (taggedKernel S R θ).column_inner,
    show (taggedKernel S R θ).modeKernel (spinApertureMeasure A) p p =
      phaseGram (Complex.exp ((θ : ℂ)*Complex.I)) p.1.val p.1.val *
        apertureBandKernel A R p.2 p.2 from spinAmplitude_modeGram A R hR θ p p,
    hr,one_mul]
  simp only [physicalDiagonal, apertureBandKernel, sub_self, inner_zero_right, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, integral_const, Measure.real,
    Measure.restrict_apply_univ, Complex.real_smul, mul_one, ← Complex.ofReal_mul]
  rfl


theorem projectedColumn_energy {d : ℕ} {S : Finset (Fin 3)}
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (m : ℕ) (p : ProbePoint d S) :
    let _ := finite_spinApertureMeasure hA
    ‖(commonSpace A hA R θ m).starProjection
      ((taggedKernel S R θ).column (spinApertureMeasure A) p)‖ ^ 2 ≤
      physicalDiagonal d A R := by
  let : IsFiniteMeasure (spinApertureMeasure A) := finite_spinApertureMeasure hA
  let V := commonSpace A hA R θ m
  let u := (taggedKernel S R θ).column (spinApertureMeasure A) p
  change ‖V.starProjection u‖^2 ≤ physicalDiagonal d A R
  rw [← physicalColumn_energy A hA R hR θ p]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (V.starProjection.le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right V.starProjection_norm_le (norm_nonneg _)).trans_eq (one_mul _))

/-- Pointwise domination by the product of the exact physical diagonal
entries, including empty configurations or absent pockets. -/
theorem section_det_bound {d k : ℕ} (S : Finset (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (m : ℕ) (p : Fin k → ProbePoint d S) :
    0 ≤ sampleDet (physicalSection S A hA R θ m) p ∧
    ‖sampleDet (physicalSection S A hA R θ m) p‖ ≤ physicalDiagonal d A R ^ k := by
  let : IsFiniteMeasure (spinApertureMeasure A) := finite_spinApertureMeasure hA
  let v := fun i => (commonSpace A hA R θ m).starProjection
    ((taggedKernel S R θ).column (spinApertureMeasure A) (p i))
  change 0 ≤ (Matrix.gram ℂ v).det ∧ ‖(Matrix.gram ℂ v).det‖ ≤ _
  refine ⟨(Matrix.posSemidef_gram ℂ v).det_nonneg, (norm_det_gram_le_product v).trans ?_⟩
  calc
    _ ≤ ∏ i : Fin k, physicalDiagonal d A R :=
      Finset.prod_le_prod₀ (fun i _ => sq_nonneg ‖v i‖)
        (fun i _ => projectedColumn_energy A hA R hR θ m (p i))
    _ = _ := by simp

theorem continuous_physicalSection {d : ℕ} (S : Finset (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R θ : ℝ) (m : ℕ) :
    Continuous (fun x : ProbePoint d S × ProbePoint d S =>
      physicalSection S A hA R θ m x.1 x.2) := by
  let : IsFiniteMeasure (spinApertureMeasure A) := finite_spinApertureMeasure hA
  have hcol : Continuous ((taggedKernel S R θ).column (spinApertureMeasure A)) :=
    (taggedKernel S R θ).continuous_column
  have h := (commonSpace A hA R θ m).starProjection.continuous.comp hcol
  simpa only [physicalSection, Kernel.projectedModeKernel, Function.comp_def] using
    ((h.comp (continuous_fst : Continuous (Prod.fst : ProbePoint d S × ProbePoint d S → _))).inner
    (h.comp continuous_snd))

/-- Continuity of ordered correlation determinants follows entrywise,
without unfolding the physical point type in the determinant proof. -/
theorem continuous_sampleDet {X : Type*} [TopologicalSpace X]
    {K : X → X → ℂ} (hK : Continuous (Function.uncurry K)) (k : ℕ) :
    Continuous (sampleDet K (n := k)) := by
  let M (p : Fin k → X) : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.of fun i j => K (p i) (p j)
  have hM : Continuous M := by
    apply continuous_matrix
    intro i j
    have hpair : Continuous (fun p : Fin k → X => (p i,p j)) :=
      (continuous_apply i).prodMk (continuous_apply j)
    exact (hK.comp hpair : Continuous (fun p : Fin k → X => K (p i) (p j)))
  exact hM.matrix_det

theorem continuous_section_det {d k : ℕ} (S : Finset (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R θ : ℝ) (m : ℕ) :
    Continuous (fun p : Fin k → ProbePoint d S =>
      sampleDet (physicalSection S A hA R θ m) p) :=
  continuous_sampleDet (continuous_physicalSection S A hA R θ m) k

end C182Aperture
