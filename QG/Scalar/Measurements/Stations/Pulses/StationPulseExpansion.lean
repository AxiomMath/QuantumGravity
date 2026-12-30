import QG.Scalar.Measurements.Stations.Pulses.StationPulseParts
import QG.Scalar.Measurements.Stations.Pulses.StationPulseApply
import QG.Scalar.Measurements.Stations.Pulses.StationPulseEndpoint
import QG.Scalar.Measurements.Stations.Pulses.StationPulseResidual
import QG.Scalar.Measurements.Stations.Pulses.StationPulseTruncate

/-! Compare the actual cut evolution with the second variation on an occupied column. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Shares
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {σ r : ℝ} {h : ℝ → ℝ}

/-- Actions of the moving cut on the eight specified columns. The two lower
orders are weighted by the corresponding powers of the pulse width. -/
def StationPulseVariation (F : Unitary H H) (B : Op H) (v x y z : H.E)
    (σ t r : ℝ) : Prop :=
  let E := (-Complex.I) • (B - unitaryOp F)
  ‖E v - ((2*(t:ℂ)) • F x + (2*(t:ℂ)^2) • F y +
    (2*Complex.I*(t:ℂ)^2) • F z)‖ ≤ r ∧
  ‖E (F v) - ((-(2*(t:ℂ))) • x - (2*(t:ℂ)^2) • y +
    (2*Complex.I*(t:ℂ)^2) • z)‖ ≤ r ∧
  σ * ‖E x - (2*(t:ℂ)) • F z‖ ≤ r ∧
  σ * ‖E (F x) - (-(2*(t:ℂ))) • z‖ ≤ r ∧
  σ^2 * ‖E y‖ ≤ r ∧ σ^2 * ‖E (F y)‖ ≤ r ∧
  σ^2 * ‖E z‖ ≤ r ∧ σ^2 * ‖E (F z)‖ ≤ r

def stationPulseTurn (h : ℝ → ℝ) (σ t : ℝ) := cis (2 * ∫ u in -σ..t, h u)

private theorem residual (F : Unitary H H) (B : Op H) (u w : H.E)
    {a R : ℝ} (ha : 0 ≤ a)
    (hw : ‖((-Complex.I) • (B - unitaryOp F)) u - w‖ ≤ R) :
    ‖(-Complex.I*(a:ℂ)) • (u + F u) + (a:ℂ) • w -
      (-Complex.I*(a:ℂ)) • (u + B u)‖ ≤ R*a := by
  have he : (-Complex.I*(a:ℂ)) • (u + F u) + (a:ℂ) • w -
      (-Complex.I*(a:ℂ)) • (u + B u) =
      (a:ℂ) • (w - ((-Complex.I) • (B - unitaryOp F)) u) := by
    change _ = (a:ℂ) • (w - (-Complex.I) • (B u - F u))
    module
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha,
    norm_sub_rev, mul_comm R]
  exact mul_le_mul_of_nonneg_left hw ha

/-- The second-order formula, with the identity drive and the true
unitary suffix included. No estimate is needed on the image of an
error under an unbounded quadratic. -/
theorem stationPulseExpansion (hp : pulse h σ)
    (F : Unitary H H) (hF : ∀ w, F (F w) = w) (B : ℝ → Op H)
    (U : ℝ → Unitary H H) (h₀ : ∀ w, U (-σ) w = w)
    (hU : ∀ t ∈ Icc (-σ) σ, ∀ w, HasDerivAt (fun s => U s w)
      ((-Complex.I*(h t:ℂ)) • (U t w + B t (U t w))) t)
    (v x y z : H.E) (hr : 0 ≤ r)
    (he : ∀ t ∈ Icc (-σ) σ, StationPulseVariation F (B t) v x y z σ t r) :
    let P := stationPulsePlus F
    let Q := stationPulseMinus F
    ∀ t ∈ Icc (-σ) σ, ‖U t v - stationPulsePrefix (H := H)
      (P v) (Q v) (P x) (Q x) (P y) (Q y) (P z) (Q z)
      (stationPulseTurn h σ t) (stationPulseLinear h σ t)
      (stationPulseQuadratic h σ t) (stationPulseOrdered h σ t)‖ ≤ 15*(2122*r) := by
  intro P Q
  let f := stationPulseTurn h σ
  let a := stationPulseLinear h σ
  let b := stationPulseQuadratic h σ
  let d := stationPulseOrdered h σ
  let u (t : ℝ) := stationPulsePrefix (H := H)
    (P v) (Q v) (P x) (Q x) (P y) (Q y) (P z) (Q z) (f t) (a t) (b t) (d t)
  let w (t : ℝ) :=
    let l := 2*(t:ℂ)*f t
    let m := 2*(t:ℂ)^2*f t
    let n := 2*Complex.I*(t:ℂ)^2 - l*conj (a t)
    conj (f t) • (l • P x + m • P y + n • P z) +
      (-(conj l • Q x) - conj m • Q y + conj n • Q z)
  let du (t : ℝ) := (-Complex.I*(h t:ℂ)) • (u t + F (u t)) + (h t:ℂ) • w t
  let G (t : ℝ) := (-Complex.I*(h t:ℂ)) • ((1 : Op H) + B t)
  obtain ⟨hf,hl,_⟩ := stationPulseMoments hp
  obtain ⟨hDeriv,hSize⟩ := stationPulseIntegral h σ hp
  have hP (k : H.E) : F (P k) = P k := by
    simp only [P, stationPulsePlus, map_smul, map_add, hF, add_comm (F k)]
  have hQ (k : H.E) : F (Q k) = -Q k := by
    simp only [Q, stationPulseMinus, map_smul, map_sub, hF, ← smul_neg, neg_sub]
  have hu (t : ℝ) (_ : t ∈ Icc (-σ) σ) : HasDerivAt u (du t) t := by
    obtain ⟨ha,hb,hd⟩ := hDeriv t
    exact stationPulsePrefixDeriv F (P v) (Q v) (P x) (Q x) (P y) (Q y) (P z) (Q z)
      (hP v) (hQ v) (hP x) (hQ x) (hP y) (hQ y) (hP z) (hQ z) t (h t) f a b d
      (hf t) ha hb hd
  have hres (t : ℝ) (ht : t ∈ Icc (-σ) σ) : ‖du t - G t (u t)‖ ≤ 2122*r*h t := by
    let E := (-Complex.I) • (B t - unitaryOp F)
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := he t ht
    obtain ⟨p,q,xp,xm,yp,ym,zp,zm⟩ :=
      stationPulseParts F E v x y z t hp.1.le h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    obtain ⟨ha,hb,hd⟩ := hSize t ht
    have hn : ‖f t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    exact residual F (B t) (u t) (w t) (hp.2.2.2.2.1 t)
      (stationPulseApply E (P v) (Q v) (P x) (Q x) (P y) (Q y) (P z) (Q z)
        t (f t) (a t) (b t) (d t) hr hn ha hb hd p q xp xm yp ym zp zm)
  have hstart : u (-σ) = v := by
    change f (-σ) = 1 at hl
    simp only [u, hl, a, b, d, stationPulseLinear, stationPulseQuadratic, stationPulseOrdered,
      intervalIntegral.integral_same, mul_zero]
    exact (stationPulseFinish F v x y z 0 rfl).1
  have h := stationPulseResidual hp U G u du hU (h₀ _) hu
    (mul_nonneg (by norm_num) hr : 0 ≤ 2122*r) hres
  rw [hstart] at h
  exact h

end QG.Scalar.Measurements.Stations
