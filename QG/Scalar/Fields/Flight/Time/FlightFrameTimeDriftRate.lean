import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDrift

/-! A finite sum of smooth coordinate multiples preserves the packet time rate. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Measurements.Stations QG.Scalar.Geometry Set MeasureTheory
open scoped ContDiff Matrix

set_option autoImplicit false

local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Slots" => Component → FourierLp
local notation "Symbol" => Space3 → Space3 → ℂ
variable {E R Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {q : Ξ → E} {l : Ξ → ℝ} {b : ℝ} {n : ℕ}

theorem FlightFrameTimeRate.drift (hq : ∀ x, q x ∈ K) (hb : 0 < b)
    (J : E × ℝ → R × Phase)
    {v : E × ℝ → ℝ × Space3} (hv : ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ v t)
    (Z : Ξ → ℝ → (Slots) →L[ℂ] ℂ)
    (h : ∀ (P : Poly) (a : Component), FlightFrameTimeRate K q l b n (fun x s =>
      Z x s (Pi.single a (flightFrameTimeCarrier (l x) (J (q x,s)).2.1 (J (q x,s)).2.2 P))))
    (P : Poly) (a : Component) :
    FlightFrameTimeRate K q l b n (fun x s =>
      let t := J (q x,s)
      Z x s (flightFrameTimeDrift (l x) t.2.1 t.2.2 P a (v (q x,s)).2)) := by
  let derivative (i : Axis) : Poly := pilotGrazingD (Complex.I • (1 : Matrix Axis Axis ℂ)) i P
  let coeff (i : Axis) (t : E × ℝ) : ℂ := -Complex.I * ((v t).2 i : ℂ)
  let read (i : Axis) (x : Ξ) (s : ℝ) : ℂ :=
    Z x s (Pi.single a (flightFrameTimeCarrier (l x) (J (q x,s)).2.1 (J (q x,s)).2.2
      (derivative i)))
  have hCoeff (i : Axis) (t : E × ℝ) (ht : t ∈ K ×ˢ Icc 0 b) :
      ContDiffAt ℝ ∞ (coeff i) t := by
    let coord : Space3 →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
    exact contDiffAt_const.mul (coord.contDiff.contDiffAt.comp t (hv t ht).snd)
  have hTerm (i : Axis) :
      FlightFrameTimeRate K q l b n (fun x s => coeff i (q x,s) * read i x s) :=
    (h (derivative i) a).mul hq (hCoeff i)
  simpa only [flightFrameTimeDrift, map_sum, map_smul, smul_eq_mul, coeff, read, derivative] using
    FlightFrameTimeRate.sum Finset.univ (fun i x s => coeff i (q x,s) * read i x s)
      (fun i _ => hTerm i) hq hb

end QG.Scalar.Fields
