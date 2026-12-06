module
public import C182Law.FeatureModes
public import C182Full.ScalarFourier
public import C182Rank.HilbertSchmidtCompact

@[expose] public section
/-! Spectral construction of the finite-window scalar Fourier count law. The
measure is obtained by normalized odds weights; no count or Janossy law is
a premise. This construction is a marginal, not a point process. -/
noncomputable section
open MeasureTheory Filter C182Full C182Rank U22P C182Fredholm ContinuousLinearMap U22V
open scoped Topology InnerProductSpace ComplexConjugate
namespace C182Law
set_option maxHeartbeats 1400000
theorem physical_count_construction {d : ℕ} {Ω A : Set (Site d)}
    (ho : MeasurableSet Ω) (fo : capMeasure d Ω < ⊤) (fa : capMeasure d A < ⊤)
    (gap : ‖exteriorRestriction d Ω A‖ < 1) :
    ∃ (I : Type) (b : HilbertBasis I ℂ (pocketSector d Ω)) (x : I → ℝ) (U : Set I),
      U.Countable ∧ (∀ i, gram (exteriorRestriction d Ω A) (b i) = (x i:ℂ) • b i) ∧
      (∀ i, 0≤x i ∧ x i ≤ ‖exteriorRestriction d Ω A‖^2) ∧ Summable x ∧
      (∀ i ∉ U, x i=0) ∧
      let q := odds (fun j : U => x j.val)
      IsProbabilityMeasure (countLaw q) ∧ FactorialLaw ((capMeasure d).restrict A) (scalarK Ω) (countLaw q) ∧
      ∀ z : ℝ, HasProd (fun i => 1+(z-1)*x i) (∫ n : ℕ, z^n ∂countLaw q) := by
  classical
  let μ := (capMeasure d).restrict A
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr fa.ne
  let V := exteriorRestriction d Ω A
  let G := gram V
  have trace {J : Type} (u : HilbertBasis J ℂ (pocketSector d Ω)) :
      Summable (fun j => ‖V (u j)‖^2) := by
    apply summable_of_sum_le (fun _ => sq_nonneg _) (c := (capMeasure d).real Ω * (capMeasure d).real A)
    intro s;rw [← Finset.sum_coe_sort s (fun i => ‖V (u i)‖^2)]
    exact sector_finite_trace ho fo fa (fun i : s => u i.val) (u.orthonormal.comp Subtype.val Subtype.val_injective)
  obtain ⟨J,u,_⟩ := exists_hilbertBasis ℂ (pocketSector d Ω)
  have co : IsCompactOperator V := isCompactOperator_of_hilbertBasis_sq_summable V u (trace u)
  obtain ⟨I,b,x,eig⟩ := compact_real_eigenbasis G (co.clm_comp V.adjoint) (gram_symmetric V)
  have val (i) : ‖V (b i)‖^2 = x i := by
    have h := gram_energy V (b i)
    change (⟪b i,G (b i)⟫_ℂ).re = _ at h
    rw [eig,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.1] at h
    simpa using h.symm
  have band (i) : 0 ≤ x i ∧ x i ≤ ‖V‖^2 := by
    rw [←val];exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [b.orthonormal.norm_eq_one] using V.le_opNorm (b i)) 2⟩
  have sx : Summable x := (trace b).congr val
  let e := scalarE ho fo
  have ent (i j : I) : (∫ p, frameCoefficient b e i p * conj (frameCoefficient b e j p) ∂μ)
      = if i=j then (x i:ℂ) else 0 := by
    change (∫ p, ⟪b i,scalarE ho fo p⟫_ℂ * conj ⟪b j,scalarE ho fo p⟫_ℂ ∂(capMeasure d).restrict A) = _
    rw [scalar_gram_entry]
    change ⟪b i,G (b j)⟫_ℂ = _
    rw [eig,inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    split_ifs with hh <;> simp_all
  obtain ⟨U,hu,out,lim⟩ := active_coefficients μ e b (scalarE_cont ho fo)
    (fun y=>(sectorEvaluation_norm_sq ho fo _).le) x ent
  let _ := hu.to_subtype
  have zero (i) (h : i ∉ U) : x i=0 := by
    have hh := ent i i
    simp only [out i h,Pi.zero_apply,zero_mul,integral_zero,ite_true] at hh
    exact_mod_cast hh.symm
  let x' := fun j : U => x j.val
  let q := odds x'
  have hd : 0 < 1-‖V‖^2 := by
    have hp : 0 < 1+‖V‖ := by positivity
    nlinarith [mul_pos (sub_pos.mpr gap) hp]
  have hf (j : U) : 1-‖V‖^2 ≤ 1-x' j := sub_le_sub_left (band j.val).2 _
  have hn (j : U) : 0 ≤ q j := div_nonneg (band j.val).1 (hd.le.trans (hf j))
  have hs := odds_summable x' hd (fun j=>(band j.val).1) hf (sx.subtype (fun i => i ∈ U))
  have hx (j : U) : (1+q j)*x' j = q j := by
    have h := hd.trans_le (hf j);dsimp only [q,odds];field_simp;ring
  refine ⟨I,b,x,U,hu,eig,band,sx,zero,countLaw_prob q hn hs,⟨countLaw_choose q hn hs,?_⟩,?_⟩
  · intro k
    have eq : featureKernel e = scalarK Ω := funext fun a => funext fun c => sectorEvaluation_inner ho fo _ _
    rw [←eq];exact tendsto_nhds_unique (law_moment_limit q x' hn hs hx k) (lim k)
  · intro z
    apply (hasProd_subtype_iff_of_mulSupport_subset (s:=U) (f:=fun i => 1+(z-1)*x i) ?_).mp (law_pgf q x' hn hs hx z)
    intro i hi
    by_contra h
    exact hi (by simp [zero i h])
end C182Law
