import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLowChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopolePotentialBase

/-! Signed smooth remainder for the curved monopole potential. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedSlice_mixed from QG.Scalar.Measurements.NullFaces.Charts.SeedArealTemporalEinstein
open private monopoleD monopoleG monopoleK from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedMaster_lowBasePotential seedMaster_lowBasePotential_smooth seedMaster_lowBasePotential_eq
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMonopolePotentialBase

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The monopole potential plus `2k/r²` extends jointly smoothly through
every vertex of the signed low-mode chart. -/
theorem SeedMasterLowChart.seedMaster_monopolePotentialRemainder
    {P : SeedDiamondRawInputs e z τ b} (L : SeedMasterLowChart P)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    ∃ R : QuotientPoint → ℝ, ContDiffOn ℝ ∞ R (L.U ×ˢ L.I) ∧
      ∀ p ∈ L.positive, seedMonopolePotential P p + 2 * P.fields.k p / p.2^2 = R p := by
  obtain ⟨k₂,d₂,f₁,hk₂,hd₂,hf₁,hFactors⟩ := P.seedMaster_speedJets hχ hz
  let A := angularSliceDeriv P.fields.φ
  let F := radialSliceDeriv P.fields.φ
  let logSlope (p : QuotientPoint) := radialSliceDeriv A p / A p
  let correction (p : QuotientPoint) := c.gamma / 2 * F p * A p -
    2 * p.2 * angularSliceDeriv k₂ p / P.fields.k p -
    2 * angularSliceDeriv f₁ p / A p - p.2 * d₂ p * logSlope p
  let R (p : QuotientPoint) := -seedMaster_lowBasePotential P k₂ d₂ p + 2 * (k₂ p - d₂ p) -
    2 * p.2 * d₂ p * logSlope p + 2 * (logSlope p)^2 +
    2 * (1 + p.2 * logSlope p) * correction p
  have hOpen := P.open_u.prod P.open_s
  have hφ := P.fields.smooth.2.2
  have hA : ContDiffOn ℝ ∞ A (P.U ×ˢ P.S) := (seedUpper_sliceSmooth hOpen hφ).1
  have hF : ContDiffOn ℝ ∞ F (P.U ×ˢ P.S) := (seedUpper_sliceSmooth hOpen hφ).2
  have hAr := (seedUpper_sliceSmooth hOpen hA).2
  have hk₂u := (seedUpper_sliceSmooth hOpen hk₂).1
  have hf₁u := (seedUpper_sliceSmooth hOpen hf₁).1
  have hAne (p : QuotientPoint) (hp : p ∈ L.U ×ˢ L.I) : A p ≠ 0 := (L.point p hp).2.2.1
  have hkne (p : QuotientPoint) (hp : p ∈ L.U ×ˢ L.I) : P.fields.k p ≠ 0 :=
    (P.fields.k_pos p (L.sub hp)).ne'
  have hTwo : ContDiffOn ℝ ∞ (fun _ : QuotientPoint => (2 : ℝ)) (L.U ×ˢ L.I) := contDiffOn_const
  have hRadius := hTwo.mul contDiffOn_snd
  have hSlope : ContDiffOn ℝ ∞ logSlope (L.U ×ˢ L.I) := (hAr.mono L.sub).div (hA.mono L.sub) hAne
  have hCorrection : ContDiffOn ℝ ∞ correction (L.U ×ˢ L.I) := by
    have hScalar := ((contDiffOn_const (c := c.gamma / 2)).mul (hF.mono L.sub)).mul (hA.mono L.sub)
    have hSpeed := (hRadius.mul (hk₂u.mono L.sub)).div (P.fields.smooth.1.mono L.sub) hkne
    have hMixed := (hTwo.mul (hf₁u.mono L.sub)).div (hA.mono L.sub) hAne
    exact ((hScalar.sub hSpeed).sub hMixed).sub ((contDiffOn_snd.mul (hd₂.mono L.sub)).mul hSlope)
  refine ⟨R,?_,?_⟩
  · have hBase := (seedMaster_lowBasePotential_smooth P hk₂ hd₂).mono L.sub
    have hSpeed := hTwo.mul ((hk₂.sub hd₂).mono L.sub)
    have hCross := (hRadius.mul (hd₂.mono L.sub)).mul hSlope
    have hSlopeSq := hTwo.mul (hSlope.pow 2)
    have hFactor := hTwo.mul ((contDiffOn_const (c := (1 : ℝ))).add (contDiffOn_snd.mul hSlope))
    exact (((hBase.neg.add hSpeed).sub hCross).add hSlopeSq).add (hFactor.mul hCorrection)
  intro p hp
  have hpL : p ∈ L.U ×ˢ L.I := ⟨hp.1,hp.2.1⟩
  have hpP := L.sub hpL
  have hr : 0 < p.2 := hp.2.2
  have hAt := hOpen.mem_nhds hpP
  obtain ⟨hk,hV,_⟩ := hFactors p hpP
  obtain ⟨hD,hK⟩ := seedMaster_lowBasePotential_eq P hχ hz hpP hr hk hV
  have hNear : ∀ᶠ u in 𝓝 p.1, (u,p.2) ∈ P.U ×ˢ P.S :=
    (P.open_u.eventually_mem hpP.1).mono fun u hu => ⟨hu,hpP.2⟩
  have hku : angularSliceDeriv P.fields.k p = p.2^2 * angularSliceDeriv k₂ p := by
    have hEq : (fun u => P.fields.k (u,p.2)) =ᶠ[𝓝 p.1] fun u => 1 + p.2^2 * k₂ (u,p.2) :=
      hNear.mono fun u hu => (hFactors (u,p.2) hu).1
    have hDeriv := seedUpper_sliceU ((hk₂.contDiffAt hAt).differentiableAt (by simp))
    change deriv (fun u => P.fields.k (u,p.2)) p.1 = _
    rw [hEq.deriv_eq]
    exact ((hDeriv.const_mul (p.2^2)).const_add 1).deriv
  have hMixed : angularSliceDeriv A p = radialSliceDeriv A p - p.2 * angularSliceDeriv f₁ p := by
    have hEq : (fun u => F (u,p.2) - A (u,p.2)) =ᶠ[𝓝 p.1] fun u => p.2 * f₁ (u,p.2) :=
      hNear.mono fun u hu => (hFactors (u,p.2) hu).2.2
    have hFu := seedUpper_sliceU ((hF.contDiffAt hAt).differentiableAt (by simp))
    have hAu := seedUpper_sliceU ((hA.contDiffAt hAt).differentiableAt (by simp))
    have hf := seedUpper_sliceU ((hf₁.contDiffAt hAt).differentiableAt (by simp))
    have h := (hFu.sub hAu).deriv.symm.trans (hEq.deriv_eq.trans (hf.const_mul p.2).deriv)
    have hComm : radialSliceDeriv A p = angularSliceDeriv F p :=
      seedSlice_mixed ((hφ.contDiffAt hAt).of_le (by simp))
    linarith only [h,hComm]
  have hGr : radialSliceDeriv (monopoleG P) p = A p + p.2 * radialSliceDeriv A p := by
    have h := (hasDerivAt_id' p.2).fun_mul
      (seedUpper_sliceR ((hA.contDiffAt hAt).differentiableAt (by simp)))
    change deriv (fun r => r * A (p.1,r)) p.2 = _
    simpa only [one_mul] using h.deriv
  have hGu : angularSliceDeriv (monopoleG P) p = p.2 * angularSliceDeriv A p :=
    ((seedUpper_sliceU ((hA.contDiffAt hAt).differentiableAt (by simp))).const_mul p.2).deriv
  have hPole : 2 * P.fields.k p / p.2^2 =
      2 * (1 + p.2^2 * d₂ p) / p.2^2 + 2 * (k₂ p - d₂ p) := by
    rw [hk]
    field_simp [hr.ne']
    ring
  change -monopoleK P p + 2 * radialSliceDeriv (monopoleG P) p *
    (c.gamma / 2 * F p - 2 * angularSliceDeriv P.fields.k p / (P.fields.k p * monopoleG P p) +
      2 * angularSliceDeriv (monopoleG P) p / (monopoleG P p)^2 -
      monopoleD P p * radialSliceDeriv (monopoleG P) p / (monopoleG P p)^2) +
    2 * P.fields.k p / p.2^2 = R p
  rw [hPole,hK,hD,hku,hGr,hGu,hMixed]
  dsimp only [R,correction,logSlope,monopoleG,A]
  have hAP : angularSliceDeriv P.fields.φ p ≠ 0 := hAne p hpL
  field_simp [hr.ne',hkne p hpL,hAP]
  ring

end QG.Scalar.Laboratory
