import QG.ScalarModel.BlackHoles.RegularCalibration

/-! Volume V · One reference epoch, flat annular exhaustion, Gaussian law and energy
normalization. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

namespace Composite
structure Prior where
  date : ℝ
  positive : 0 < date
  e : ℕ → Amp
  modes : RealFrame e ∧ ∀ i, Annular (e i)
  count : ℕ → ℕ
  grows : StrictMono count

variable (p : Prior)

def part (n : ℕ) (f : Amp) : Amp :=
  ∑ i ∈ Finset.range (p.count n), pairAmp (p.e i) f • p.e i

def complete :=
  ∀ f, Amplitude f → L2Limit atTop (fun n => part p n f) f ∧
    ∀ n, part p n (signAmp f) =ᵐ[volume] signAmp (part p n f) ∧
      part p n (realMate f) =ᵐ[volume] realMate (part p n f) ∧
      ∀ a : Lorentz, a.L (1,0) = (1,0) →
        part p n (transformAmp a f) =ᵐ[volume] transformAmp a (part p n f)

/-- The tangent transports displacements. On return, use the inverse
on the complementary labels before evaluating the incoming vacuum. -/
def gaussian (n : ℕ) (S : Tangent) (f : Amp) :=
  let q := S.direct f - part p n (S.direct f)
  normAmp (part p n (S.direct f))^2 + normAmp (S.inverse q)^2

variable {P : Shape} {δ : ℝ} {g : Geometry P δ}
variable (w : Field x) (A : Continuation g J) (a : ℝ) (n : ℕ)

def moments (ρ : State x.H) (V : Spectrum x.H) :=
  Measure.sum fun i => V.law (ρ.vec i)

def linear (R t : ℝ) (f : Amp) (ρ : State x.H) :=
  let U := x.wait (length c R*(t-a))
  let O := w.Φ (dilate (length c R) f)
  Measure.sum fun i => O.law (U (ρ.vec i))

def scaleGen (f : Amp) (v : Amp) :=
  L2Limit (𝓝[≠] (0:ℝ))
    (fun h => h⁻¹ • ((1+h) • dilate (1+h) f-f)) v

def preparation (R : ℝ) (ρ : State x.H) :=
  let y := A.y a
  let B := w.W (R • dilate (length c R) (toAmp units y))
  let S := A.tangent a p.date
  let U := B.symm.trans x.J.symm
  ∃ z : Amp, Amplitude z ∧ ∀ f, Annular f →
    let T := pullOp U (unitaryOp (x.F.D (dilate (length c R) f)))
    ρ.read T = Complex.exp (Complex.I * (2*(pairAmp z f).im:ℝ) - (gaussian p n S f/2:ℝ))

/-- Recentring uses only the scaling direction. The vanishing entrance
energy difference determines its coefficient to first quantum order
including the contribution of the covariance. -/
def calibrated (ρ : ℝ → State x.H) :=
  (∀ᶠ R in atTop, preparation p w A a n R (ρ R) ∧
    Integrable id (moments (ρ R) x.D.energy) ∧ fresh w R (A.y a) ∈ x.D.energy.root.domain) ∧
  Tendsto (fun R => R*(rawMean x.D.energy (fresh w R (A.y a)) -
    firstMoment (moments (ρ R) x.D.energy) id)) atTop (𝓝 0) ∧
  ∃ v k, scaleGen (toAmp units (A.y a)) v ∧
    ∀ f, Annular f → Tendsto (fun R => R*(firstMoment (linear w a R a f (ρ R)) id -
      R*ell units f (A.y a))) atTop (𝓝 (k*2*(pairAmp v f).im))

end Composite

end BH

end QG.ScalarModel
