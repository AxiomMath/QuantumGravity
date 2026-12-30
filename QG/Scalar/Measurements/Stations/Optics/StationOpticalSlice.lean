import QG.Scalar.Measurements.Stations.Optics.StationOpticalTime
import QG.Scalar.Measurements.Stations.Optics.StationOpticalInverse

/-! An optical square and its signed Bondi neighborhood, at one mark. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Symmetric interval used both for the raw physical points and for
the two signed conformal coordinates. -/
abbrev stationOpticalInterval (ε : ℝ) := Ioo (-ε) ε

abbrev stationOpticalSquare (ε : ℝ) :=
  stationOpticalInterval ε ×ˢ stationOpticalInterval ε

/-- K is the clock on the equator. The same coordinate map H, sliced
at the signed parameter y, gives the inverse at every nearby cut. -/
structure StationOpticalSlice (τ ε : ℝ) (ψ α v : QuotientPoint → ℝ)
    (F : QuotientPoint → QuotientPoint) where
  y : Param
  H : OpenPartialHomeomorph (Param × QuotientPoint) (Param × QuotientPoint)
  K : ℝ → ℝ
  C : QuotientPoint → ℝ
  δ : ℝ
  large : 0 < δ
  width : 0 < ε
  inverse : ContDiffOn ℝ ∞ H.symm H.target
  first : ∀ p ∈ H.source, (H p).1 = p.1
  chart : ∀ a : QuotientPoint, (y,a) ∈ H.source → H (y,a) = (y,C a,ψ a^2*a.2)
  date : ∀ a : QuotientPoint, (y,a) ∈ H.source → a.1 ∈ Ioo (-τ) τ
  pos : ∀ a : QuotientPoint, (y,a) ∈ H.source → 0 < ψ a ∧ 0 < α a ∧ 0 < v a
  axis : ∀ t, (y,t,0) ∈ H.source → HasDerivAt (fun s => C (s,0)) (-α (t,0)) t
  slope : ∀ a : QuotientPoint, (y,a) ∈ H.source →
    DifferentiableAt ℝ C a ∧ DifferentiableAt ℝ ψ a ∧
    fderiv ℝ C a (1,-v a) = 0 ∧ fderiv ℝ (fun p => ψ p^2*p.2) a (1,-v a) < 0
  original : ∀ a ∈ stationOpticalSquare ε, (y,a) ∈ H.source
  target : ∀ d ∈ stationOpticalInterval ε, ∀ a ∈ stationOpticalSquare δ,
    (y,a.1+K d,a.2) ∈ H.target
  smooth : ContDiffOn ℝ ∞ F (stationOpticalSquare ε)
  equator : ∀ x ∈ stationOpticalInterval ε, F (0,x) = (0,x)
  reflect : ∀ p ∈ stationOpticalSquare ε, F (p.1,-p.2) = ((F p).1,-(F p).2)
  radius : ∀ p ∈ stationOpticalSquare ε, 0 < p.2 → 0 < (F p).2
  jets : ∀ p ∈ stationOpticalSquare ε,
    let A := fderiv ℝ F p (1,1)
    let B := fderiv ℝ F p (1,-1)
    0 < A.1 ∧ 0 < B.1 ∧ A.2 = v ((F p).1,-(F p).2)*A.1 ∧ B.2 = -v (F p)*B.1
  image : ∀ p ∈ stationOpticalSquare ε, (y,F p) ∈ H.source
  clock : ∀ p ∈ stationOpticalSquare ε, C (F p) = K (p.1+p.2)
  speed : ∀ p ∈ stationOpticalSquare ε,
    ContDiffAt ℝ ∞ K (p.1+p.2) ∧ deriv K (p.1+p.2) < 0
  inside : ∀ d ∈ stationOpticalInterval ε, ∀ p ∈ stationOpticalSquare ε,
    (K (p.1+p.2)-K d,ψ (F p)^2*(F p).2) ∈ stationOpticalSquare δ

namespace StationOpticalSlice

variable {τ ε : ℝ} {ψ α v : QuotientPoint → ℝ} {F : QuotientPoint → QuotientPoint}
  (A : StationOpticalSlice τ ε ψ α v F)

/-- The raw chart translated to the incoming cut with equatorial radius d. -/
def raw (d : ℝ) (a : QuotientPoint) : QuotientPoint :=
  (A.H.symm (A.y,a.1+A.K d,a.2)).2

theorem recover {p : QuotientPoint} (hp : (A.y,p) ∈ A.H.source) (d : ℝ) :
    A.raw d (A.C p-A.K d,ψ p^2*p.2) = p := by
  have he := A.H.left_inv hp
  rw [A.chart _ hp] at he
  simpa only [raw,sub_add_cancel] using congrArg Prod.snd he

theorem initial {d : ℝ} (hd : d ∈ stationOpticalInterval ε) : A.C (0,d) = A.K d := by
  have h := A.clock (0,d) ⟨⟨neg_lt_zero.mpr A.width,A.width⟩,hd⟩
  simpa only [A.equator d hd,zero_add] using h

end StationOpticalSlice

end QG.Scalar.Measurements.Stations
