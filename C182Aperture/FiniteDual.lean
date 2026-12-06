module
public import C182Aperture.Series
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Function Module
open scoped Topology InnerProductSpace ComplexConjugate
namespace C182TriadOp

open U22V

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Coordinates of each actual Fourier-spin wave in the finite aperture subspace. -/
def Kernel.finiteCoordinate (K : Kernel X Y) (ν : Measure Y) [IsFiniteMeasure ν]
    (V : Submodule ℂ (H2 ν)) [FiniteDimensional ℂ V]
    (p : X) (i : Fin (finrank ℂ V)) : ℂ :=
  ⟪(stdOrthonormalBasis ℂ V i : H2 ν), K.column ν p⟫_ℂ

omit [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.measurable_finiteCoordinate [FirstCountableTopology X] (K : Kernel X Y)
    (V : Submodule ℂ (H2 ν)) [FiniteDimensional ℂ V] :
    Measurable (uncurry (K.finiteCoordinate ν V)) := by
  apply Continuous.measurable
  apply continuous_prod_of_discrete_right.mpr
  intro i
  let u : H2 ν := (stdOrthonormalBasis ℂ V i : H2 ν)
  change Continuous (fun p : X => ⟪u, K.column ν p⟫_ℂ)
  exact (continuous_const : Continuous (fun _ : X => u)).inner
    (𝕜 := ℂ) (K.continuous_column (ν := ν))

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.modeGram_finiteCoordinate (K : Kernel X Y)
    (V : Submodule ℂ (H2 ν)) [FiniteDimensional ℂ V] (p q : X) :
    modeGram Measure.count (K.finiteCoordinate ν V) p q =
      K.projectedModeKernel ν V p q := by
  let b := stdOrthonormalBasis ℂ V
  unfold modeGram Kernel.finiteCoordinate Kernel.projectedModeKernel
  rw [integral_count]
  change (∑ i, conj ⟪(b i : H2 ν), K.column ν p⟫_ℂ * ⟪(b i : H2 ν), K.column ν q⟫_ℂ) =
    ⟪(V.orthogonalProjectionOnto (K.column ν p) : H2 ν),
      (V.orthogonalProjectionOnto (K.column ν q) : H2 ν)⟫_ℂ
  calc
    _ = ∑ i, ⟪V.orthogonalProjectionOnto (K.column ν p), b i⟫_ℂ *
        ⟪b i, V.orthogonalProjectionOnto (K.column ν q)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← inner_conj_symm (V.orthogonalProjectionOnto (K.column ν p)) (b i),
        V.inner_orthogonalProjectionOnto_eq_of_mem_left,
        V.inner_orthogonalProjectionOnto_eq_of_mem_left]
    _ = _ := b.sum_inner_mul_inner _ _

/-- Matrix of the actual aperture compression, not a new integration model. -/
def Kernel.finiteOutput (K : Kernel X Y) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] (V : Submodule ℂ (H2 ν))
    [FiniteDimensional ℂ V] : Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ :=
  Matrix.gram ℂ fun i => (K.operator μ ν).adjoint (stdOrthonormalBasis ℂ V i : H2 ν)

theorem Kernel.observationGram_finiteCoordinate (K : Kernel X Y)
    (V : Submodule ℂ (H2 ν)) [FiniteDimensional ℂ V] (i j : Fin (finrank ℂ V)) :
    observationGram μ (K.finiteCoordinate ν V) i j = K.finiteOutput μ ν V i j := by
  let b := stdOrthonormalBasis ℂ V
  rw [Kernel.finiteOutput, Matrix.gram_apply, K.operator_adjoint, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [K.flip.operator_rep (b i : H2 ν), K.flip.operator_rep (b j : H2 ν)]
    with p hi hj
  rw [RCLike.inner_apply']
  change K.finiteCoordinate ν V p i * conj (K.finiteCoordinate ν V p j) =
    conj (((K.flip.operator ν μ) (b i : H2 ν)) p) * ((K.flip.operator ν μ) (b j : H2 ν)) p
  rw [hi,hj,← K.column_inner_form,← K.column_inner_form]
  simp only [Kernel.finiteCoordinate,inner_conj_symm,b]

private theorem pi_count_eq_count {I : Type*} [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] (k : ℕ) :
    (Measure.pi (fun _ : Fin k => (Measure.count : Measure I))) = .count := by
  apply Measure.ext_of_singleton
  intro p
  simp [Measure.pi_singleton]

/-- Integrated Gram duality here is finite on the output side. The continuum
tuple integral becomes the exact sum over ordered tuples of indices in the
actual finite compression Q_m XX† Q_m. No sampling mesh is introduced. -/
theorem Kernel.projectedDet_integral_eq_sum (K : Kernel X Y) [FirstCountableTopology X]
    (V : Submodule ℂ (H2 ν)) [FiniteDimensional ℂ V]
    {C : ℝ} (hC : ∀ p, ‖K.column ν p‖ ≤ C) (k : ℕ) :
    (∫ p : Fin k → X, (sampleDet (K.projectedModeKernel ν V) p).re
        ∂Measure.pi (fun _ : Fin k => μ)) =
      ∑ i : Fin k → Fin (finrank ℂ V), (sampleDet (fun a b => K.finiteOutput μ ν V a b) i).re := by
  let I := Fin (finrank ℂ V)
  have hbound (p : X) (i : I) : ‖K.finiteCoordinate ν V p i‖ ≤ C := by
    let b := stdOrthonormalBasis ℂ V
    have hnorm : ‖(b i : H2 ν)‖ = 1 := b.orthonormal.norm_eq_one i
    exact ((norm_inner_le_norm (𝕜 := ℂ) (b i : H2 ν) (K.column ν p)).trans_eq
      (by rw [hnorm,one_mul])).trans (hC p)
  obtain ⟨hL,hH,eqn⟩ := integrated_sampleDet_duality μ (Measure.count : Measure I)
    (K.finiteCoordinate ν V) (K.measurable_finiteCoordinate V) hbound k
  have hmode : modeGram Measure.count (K.finiteCoordinate ν V) = K.projectedModeKernel ν V :=
    funext fun p => funext (K.modeGram_finiteCoordinate V p)
  have hout : observationGram μ (K.finiteCoordinate ν V) =
      fun i j => K.finiteOutput μ ν V i j :=
    funext fun i => funext (K.observationGram_finiteCoordinate V i)
  rw [hmode] at hL eqn
  rw [hout, pi_count_eq_count] at hH eqn
  calc
    _ = (∫ p : Fin k → X, sampleDet (K.projectedModeKernel ν V) p
         ∂Measure.pi (fun _ : Fin k => μ)).re := integral_re hL
    _ = (∫ i : Fin k → I, sampleDet (fun a b => K.finiteOutput μ ν V a b) i
         ∂Measure.count).re := congrArg Complex.re eqn
    _ = ∫ i : Fin k → I, (sampleDet (fun a b => K.finiteOutput μ ν V a b) i).re
         ∂Measure.count := (integral_re hH).symm
    _ = _ := integral_count _

end C182TriadOp

namespace C182Aperture

open U22V C182TriadOp

/-- The actual finite-rank output Gram, sharing aperture basis across every
tag subset, is the matrix of Q_m XX†Q_m on its finite aperture subspace. -/
def sectionOutput {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R θ : ℝ) (m : ℕ) :
    Matrix (Fin (finrank ℂ (commonSpace A hA R θ m)))
      (Fin (finrank ℂ (commonSpace A hA R θ m))) ℂ :=
  let _ := finite_probeMeasure_of_bounded S Ω hΩ
  let _ := finite_spinApertureMeasure hA
  (taggedKernel S R θ).finiteOutput (probeMeasure S Ω) (spinApertureMeasure A)
    (commonSpace A hA R θ m)

theorem projectedCoefficient_eq_finite_tuple_sum {d : ℕ} (S : Finset (Fin 3))
    (Ω : Fin 3 → Set (EuclideanSpace ℝ (Fin d))) (hΩ : ∀ i, Bornology.IsBounded (Ω i))
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : volume A ≠ ⊤)
    (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) (m k : ℕ) :
    projectedCoefficient S Ω A hA R θ m k =
      (∑ i : Fin k → Fin (finrank ℂ (commonSpace A hA R θ m)),
        (sampleDet (fun a b => sectionOutput S Ω hΩ A hA R θ m a b) i).re) / k.factorial := by
  let : IsFiniteMeasure (probeMeasure S Ω) := finite_probeMeasure_of_bounded S Ω hΩ
  let : IsFiniteMeasure (spinApertureMeasure A) := finite_spinApertureMeasure hA
  have bound (p : ProbePoint d S) :
      ‖(taggedKernel S R θ).column (spinApertureMeasure A) p‖ ≤
        Real.sqrt (physicalDiagonal d A R) := by
    rw [← physicalColumn_energy A hA R hR θ p, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  apply congrArg (fun z : ℝ => z / k.factorial)
  exact (taggedKernel S R θ).projectedDet_integral_eq_sum (commonSpace A hA R θ m) bound k

end C182Aperture
