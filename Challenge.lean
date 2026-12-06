module
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology Pointwise
namespace C182TriadOp
abbrev Site (d : ℕ) := EuclideanSpace ℝ (Fin d)
end C182TriadOp

namespace C182Joint
abbrev Config (X : Type*) := Σ n : ℕ, Fin n → X
end C182Joint

namespace U22V
def sampleDet {X : Type*} (K : X → X → ℂ) {n : ℕ} (v : Fin n → X) : ℂ :=
  (Matrix.of fun i j => K (v i) (v j)).det

def C182PortInternal_U22V_BandCoefficientBound_rawPhaseTag (z : ℂ) (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (![![1, 0, z], ![1, 1, 0], ![0, 1, 1]] i)

/-- Every angle is realized by three analyzer rays in the same spin space ℂ³. -/
def unitPhaseTag (z : ℂ) (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) • C182PortInternal_U22V_BandCoefficientBound_rawPhaseTag z i
end U22V

namespace C182FiniteTag
open C182TriadOp
open C182Joint (Config)
open U22V (sampleDet)
variable {d m k : ℕ}

abbrev ProbePoint (d : ℕ) {m : ℕ} (S : Finset (Fin m)) := S × Site d
abbrev Tags (m k : ℕ) := Fin m → EuclideanSpace ℂ (Fin k)

def taggedSet (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) : Set (ProbePoint d S) :=
  {p | p.2 ∈ Ω p.1.val}


/-- Actual count × Lebesgue measure restricted to the individually tagged pockets. -/
def probeMeasure (S : Finset (Fin m)) (Ω : Fin m → Set (Site d)) :
    Measure (ProbePoint d S) :=
  ((Measure.count : Measure S).prod volume).restrict (taggedSet S Ω)

def occupiedBandKernel (A : Set (Site d)) (R : ℝ) (p q : Site d) : ℂ :=
  ∫ ξ in (-(R/(2*Real.pi))) • A,
    Complex.exp (((2*Real.pi*⟪ξ,p-q⟫_ℝ : ℝ) : ℂ)*Complex.I)

def modeCoefficient (u : Tags m k) (S : Finset (Fin m))
    (Ω : Fin m → Set (Site d)) (A : Set (Site d)) (R : ℝ) (n : ℕ) : ℝ :=
  (∫ p : Fin n → ProbePoint d S,
    (sampleDet (fun x y : ProbePoint d S =>
        ⟪u x.1.val,u y.1.val⟫_ℂ * occupiedBandKernel A R x.2 y.2) p).re
      ∂Measure.pi (fun _i : Fin n => probeMeasure S Ω)) / n.factorial

def commonMaskedHole {S : Finset (Fin m)} (P : Measure (Config (ProbePoint d S)))
    (J : Finset (Fin m)) : ℝ :=
  P.real {p | ∀ j, (p.2 j).1.val ∉ J}

/-- Printed excess for the actual full law, relative to the product of
singleton voids computed from that very same witness P. -/
def commonMaskedExcess {S : Finset (Fin m)} (P : Measure (Config (ProbePoint d S))) : ℝ :=
  Real.log ((∏ i ∈ S, commonMaskedHole P {i}) / commonMaskedHole P S)

def actualLineVisible (S : Finset (Fin m)) (Ω : Fin m → Set (Site d))
    (x v : Site d) : Finset S := by
  classical
  exact Finset.univ.filter fun i => ∃ r : ℝ, x+r • v ∈ Ω i.val

/-- This real-valued form has the printed extended-log value at zero. -/
def nativePhaseEnvelope (R lam : ℝ) : ℝ :=
  1 - Real.log (max (Real.exp (-R)) lam)

/-- Subset excess computed on the same full-triad probability measure. -/
def nativePhaseExcessOn {d : ℕ}
    (P : Measure (Config (ProbePoint d (Finset.univ : Finset (Fin 3)))))
    (U : Finset (Fin 3)) : ℝ :=
  Real.log ((∏ i ∈ U, commonMaskedHole P {i}) / commonMaskedHole P U)

/-- Manuscript J3; this definition does not assert that J3 is nonnegative. -/
def nativePhaseJ3 {d : ℕ}
    (P : Measure (Config (ProbePoint d (Finset.univ : Finset (Fin 3))))) : ℝ :=
  commonMaskedExcess P - nativePhaseExcessOn P {0, 1} -
    nativePhaseExcessOn P {1, 2} - nativePhaseExcessOn P {2, 0}
end C182FiniteTag

namespace C182DirectionalRankRegistry
open C182TriadOp C182FiniteTag
open C182Joint (Config)

theorem dependent_measured_matching_rate
    {D m k : ℕ} (a : ℝ) (ha : 0<a) (u : Tags m k) (unit : ∀ i, ‖u i‖=1)
    (Ω : Fin m → Set (Site (D+2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (nonempty : ∀ i, (Ω i).Nonempty)
    (null_boundary : ∀ i, volume (frontier (Ω i)) = 0)
    (separation : Pairwise fun i j => ∃ δ : ℝ, 0<δ ∧
      ∀ x ∈ Ω i, ∀ y ∈ Ω j, δ ≤ dist x y)
    (dep : ∃ x ν : Site (D+2), ‖ν‖=1 ∧
      ¬ LinearIndependent ℂ
        (fun i : actualLineVisible (Finset.univ : Finset (Fin m)) Ω x ν => u i.val.val)) :
    let S : Finset (Fin m) := Finset.univ
    let A : Set (Site (D+2)) := Metric.ball 0 a
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
        (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1:ℝ)^n * modeCoefficient u U Ω A R n) ∧
        c*R^(D+3) ≤ commonMaskedExcess P ∧ commonMaskedExcess P ≤ C*R^(D+3) := by
  sorry

theorem visible_independent_measured_ceiling
    {D m k : ℕ} (a : ℝ) (ha : 0<a) (u : Tags m k) (unit : ∀ i, ‖u i‖=1)
    (Ω : Fin m → Set (Site (D+2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i)) (_nonempty : ∀ i, (Ω i).Nonempty)
    (_null_boundary : ∀ i, volume (frontier (Ω i)) = 0)
    (separation : Pairwise fun i j => ∃ δ : ℝ, 0<δ ∧
      ∀ x ∈ Ω i, ∀ y ∈ Ω j, δ ≤ dist x y)
    (ind : ∀ x v : Site (D+2), ‖v‖=1 →
      LinearIndependent ℂ
        (fun i : actualLineVisible (Finset.univ : Finset (Fin m)) Ω x v => u i.val.val)) :
    let S : Finset (Fin m) := Finset.univ
    let A : Set (Site (D+2)) := Metric.ball 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
        (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1:ℝ)^n * modeCoefficient u U Ω A R n) ∧
        0 ≤ commonMaskedExcess P ∧
        commonMaskedExcess P ≤ C * R^(D+2) * Real.log R := by
  sorry

open U22V (unitPhaseTag)
open scoped ENNReal

theorem actual_proper_phase_masks_at_positive_radius
    {d : ℕ} (hd : 0 < d) (z z' : ℂ) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (Ω : Fin 3 → Set (Site d)) (A : Set (Site d))
    (meas : ∀ i, MeasurableSet (Ω i)) (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (hA : volume A ≠ ⊤) (ma : MeasurableSet A) (ab : Bornology.IsBounded A)
    (R : ℝ) (hR : 0 < R) :
    let S : Finset (Fin 3) := Finset.univ
    ∃ P Q : Measure (Config (ProbePoint d S)),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      (∀ U ⊆ S, 0 < commonMaskedHole P U ∧ commonMaskedHole P U =
        ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
      (∀ U ⊆ S, 0 < commonMaskedHole Q U ∧ commonMaskedHole Q U =
        ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z') U Ω A R n) ∧
      (∀ U : Finset (Fin 3), U ≠ S → commonMaskedHole P U = commonMaskedHole Q U) := by
  sorry

theorem actual_round_phase_uniform_crossover
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D+2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (x nu : Site (D+2)) (hnu : ‖nu‖ = 1)
    (hit : ∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (z : ℂ), ‖z‖ = 1 → ∃ q : ℂ, ‖q‖ = 1 ∧ (1/2 : ℝ) ≤ q.re ∧ z = -(q^3) ∧
        ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
          (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
            commonMaskedHole P U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
          c * R^(D+2) * nativePhaseEnvelope R (1-q.re) ≤ commonMaskedExcess P ∧
          commonMaskedExcess P ≤ C * R^(D+2) * nativePhaseEnvelope R (1-q.re) := by
  sorry

theorem actual_round_signed_endpoint_contrast
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D+2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (x nu : Site (D+2)) (hnu : ‖nu‖ = 1)
    (hit : ∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ P Q : Measure (Config (ProbePoint (D+2) S)),
        IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
        (∀ U : Finset (Fin 3), 0 < commonMaskedHole P U ∧
          commonMaskedHole P U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag (-1)) U Ω A R n) ∧
        (∀ U : Finset (Fin 3), 0 < commonMaskedHole Q U ∧
          commonMaskedHole Q U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag 1) U Ω A R n) ∧
        (∀ U : Finset (Fin 3), U ≠ S → commonMaskedHole P U = commonMaskedHole Q U) ∧
        nativePhaseJ3 P - nativePhaseJ3 Q = Real.log (commonMaskedHole Q S / commonMaskedHole P S) ∧
        c * R^(D+3) ≤ Real.log (commonMaskedHole Q S / commonMaskedHole P S) ∧
        Real.log (commonMaskedHole Q S / commonMaskedHole P S) ≤ C * R^(D+3) ∧
        c * R^(D+3) ≤ nativePhaseJ3 P ∧ nativePhaseJ3 P ≤ C * R^(D+3) ∧
        |nativePhaseJ3 Q| ≤ C * R^(D+2) := by
  sorry

theorem actual_round_no_transversal_phase_ceiling
    {D : ℕ} (a : ℝ) (ha : 0 < a)
    (Ω : Fin 3 → Set (Site (D+2))) (op : ∀ i, IsOpen (Ω i))
    (bound : ∀ i, Bornology.IsBounded (Ω i))
    (sep : Pairwise fun i j => Disjoint (Ω i) (Ω j))
    (noHit : ∀ x nu : Site (D+2), ‖nu‖ = 1 → ¬ (∀ i, ∃ r : ℝ, x + r • nu ∈ Ω i)) :
    let A : Set (Site (D+2)) := Metric.ball 0 a
    let S : Finset (Fin 3) := Finset.univ
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      ∀ z : ℂ, ‖z‖ = 1 →
        ∃ P : Measure (Config (ProbePoint (D+2) S)), IsProbabilityMeasure P ∧
          (∀ U ⊆ S, 0 < commonMaskedHole P U ∧
            commonMaskedHole P U = ∑' n, (-1 : ℝ)^n * modeCoefficient (unitPhaseTag z) U Ω A R n) ∧
          0 ≤ commonMaskedExcess P ∧ commonMaskedExcess P ≤ C * R^(D+2) * Real.log R := by
  sorry

end C182DirectionalRankRegistry
