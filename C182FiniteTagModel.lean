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

end C182FiniteTag
