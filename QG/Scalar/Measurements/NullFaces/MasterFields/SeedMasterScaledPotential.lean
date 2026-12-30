import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPhysical
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledSmooth
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledRotation
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterSpeedJets

/-! Uniform angular coefficients, including the signed radial and inverse-angular endpoints. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private seedMaster_scaled_numerator_smooth
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledSmooth
open private seedMasterScaledPhysical SeedDiamondRawInputs.seedMaster_scaledPhysical_eq
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPhysical

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem SeedDiamondRawInputs.seedMaster_scaledPhysical_smooth
    (P : SeedDiamondRawInputs e z τ b) {D f : QuotientPoint → ℝ}
    (hD : ContDiffOn ℝ ∞ D (P.U ×ˢ P.S)) (hf : ContDiffOn ℝ ∞ f (P.U ×ˢ P.S)) :
    ContDiffOn ℝ ∞ (seedMasterScaledPhysical P D f) (Iio (1/2 : ℝ) ×ˢ (P.U ×ˢ P.S)) := by
  let Ω := Iio (1/2 : ℝ) ×ˢ (P.U ×ˢ P.S)
  have hProj : MapsTo Prod.snd Ω (P.U ×ˢ P.S) := fun _ h => h.2
  have hOpen := P.open_u.prod P.open_s
  have hβ := (P.seedMaster_scaledCoefficients_contDiffOn D hD).1
  have hq : ContDiffOn ℝ ∞ (fun a : ℝ × QuotientPoint => a.1) Ω := contDiffOn_fst
  have hr : ContDiffOn ℝ ∞ (fun a : ℝ × QuotientPoint => a.2.2) Ω := contDiffOn_snd.snd
  have hk := P.fields.smooth.1.comp contDiffOn_snd hProj
  have hd := hD.comp contDiffOn_snd hProj
  have hg := hf.comp contDiffOn_snd hProj
  have hku := ((seedUpper_sliceSmooth hOpen P.fields.smooth.1).1.comp contDiffOn_snd hProj).div
    hk (fun a ha => (P.fields.k_pos a.2 ha.2).ne')
  obtain ⟨hG,hF⟩ := seedUpper_sliceSmooth hOpen P.fields.smooth.2.2
  obtain ⟨hFu,hFr⟩ := seedUpper_sliceSmooth hOpen hF
  obtain ⟨hGu,hGr⟩ := seedUpper_sliceSmooth hOpen hG
  have hF' := hF.comp contDiffOn_snd hProj
  have hG' := hG.comp contDiffOn_snd hProj
  have hFu' := hFu.comp contDiffOn_snd hProj
  have hGu' := hGu.comp contDiffOn_snd hProj
  have hFr' := hFr.comp contDiffOn_snd hProj
  have hGr' := hGr.comp contDiffOn_snd hProj
  have ht := (hβ.mul hF').div_const 2
  have hu := hβ.mul hG'
  have hL := (hβ.mul hFr').div_const 2
  have hN := hβ.mul hGr'
  have hden : ContDiffOn ℝ ∞ (fun a : ℝ × QuotientPoint => 1-2*a.1) Ω :=
    contDiffOn_const.sub (contDiffOn_const.mul hq)
  have hh := (((contDiffOn_const (c := (3:ℝ))).mul hg).add
    ((((contDiffOn_const (c := c.gamma)).mul hd).mul (hF'.pow 2)).div_const 4)).div
      hden (fun a ha => by have : a.1 < 1/2 := ha.1; linarith)
  have two := contDiffOn_const (s := Ω) (𝕜 := ℝ) (n := ∞) (c := (2:ℝ))
  have γ := contDiffOn_const (s := Ω) (𝕜 := ℝ) (n := ∞) (c := c.gamma)
  have hθ := hr.mul ht
  have hZ := (hq.mul hr).mul hu
  have hw := (((((hden.mul hh).sub (two.mul hg)).mul hθ).sub (hβ.mul hFu')).add
    (hd.mul hL)).sub ((((γ.mul (hF'.pow 2)).div_const 4).mul hr).mul hu)
  have hm := ((((((hden.mul hθ).mul hZ).mul hu).sub
    (((two.mul hq).mul hr).mul (hβ.mul hGu'))).add
    (hd.mul (((hk.mul ht).add (hq.mul hu)).add ((hq.mul hr).mul hN)))).sub
    (((two.mul hk).mul hd).mul ht)).add
    (((hk.sub ((((hq.mul γ).mul (hr.pow 2)).mul hG').mul hF')).add
      (((two.mul hq).mul hr).mul hku)).mul hu)
  have hv := hg.neg.add (((γ.mul ((two.mul hG').sub (hd.mul hF'))).mul
    ((hr.mul hFr').add hF')).div_const 2)
  exact seedMaster_scaled_numerator_smooth hq hr hk hd ht hu hh hg hL hN hw hm hv

/-- `sp:III:char-uniwave`. The original connection is of order 1/a. After subtracting the
centrifugal part the potential is smooth jointly up to a⁻¹ = 0 and r = 0, on a common open
neighborhood of the entire chart. -/
theorem SeedDiamondRawInputs.seedMaster_highPotentials
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    ∃ Ω : Set (ℝ × QuotientPoint), IsOpen Ω ∧
      Icc 0 (1/6 : ℝ) ×ˢ (P.U ×ˢ (P.S ∩ Ici 0)) ⊆ Ω ∧
      ∃ A Z : (ℝ × QuotientPoint) → Block2, ContDiffOn ℝ ∞ A Ω ∧
        ContDiffOn ℝ ∞ Z Ω ∧ ∀ a ≥ (6 : ℝ), ∀ p ∈ (P.realize hχ hz).patch,
          seedMasterPolarConnection P a p = a⁻¹ • A (a⁻¹,p) ∧
          seedMasterPolarPotential P a p + (a*P.fields.k p/p.2^2) • (1:Block2) = Z (a⁻¹,p) := by
  obtain ⟨U,hU,hSub,O₁,A,hO₁,hA,hRot⟩ := P.seedMaster_scaledRotation hχ hz
  obtain ⟨D,hD,hV,_,hDpos⟩ := P.seedMaster_scaledSpeed hχ hz
  obtain ⟨k₂,d₂,_,hk₂,hd₂,_,hJets⟩ := P.seedMaster_speedJets hχ hz
  let f := fun p => k₂ p - d₂ p
  let W := Iio (1/2 : ℝ) ×ˢ (P.U ×ˢ P.S)
  let Ω := U ∩ (W ∩ {a | seedMasterScaledDet P D a ≠ 0})
  let Z (a : ℝ × QuotientPoint) := (seedMasterScaledDet P D a)⁻¹ •
    ((1 + a.1 • O₁ a)ᵀ * seedMasterScaledPhysical P D f a)
  have hDet : ContDiffOn ℝ ∞ (seedMasterScaledDet P D) W :=
    (P.seedMaster_scaledCoefficients_contDiffOn D hD).2.2.2.2.2.2
  have hW : IsOpen W := isOpen_Iio.prod (P.open_u.prod P.open_s)
  have hΩ : IsOpen Ω := hU.inter (isOpen_iff_mem_nhds.mpr (by
    intro x hx
    have hNear := hW.mem_nhds hx.1
    exact inter_mem hNear ((hDet.continuousOn.continuousAt hNear).tendsto
      (isClosed_singleton.isOpen_compl.mem_nhds hx.2))))
  have hCore : Icc 0 (1/6 : ℝ) ×ˢ (P.U ×ˢ (P.S ∩ Ici 0)) ⊆ Ω := by
    intro a ha
    have hp : a.2 ∈ P.U ×ˢ P.S := ⟨ha.2.1,ha.2.2.1⟩
    have hq : a.1 < 1/2 := ha.1.2.trans_lt (by norm_num)
    obtain ⟨hd,hk⟩ := hDpos a.2 hp ha.2.2.2
    exact ⟨hSub ha,⟨hq,hp⟩,(P.seedMaster_scaledDet_pos D hp ha.1.1 hq hd.le hk).ne'⟩
  have hZ : ContDiffOn ℝ ∞ Z Ω := by
    have hSubW : Ω ⊆ W := fun _ h => h.2.1
    have hInv := (hDet.mono hSubW).inv (fun a ha => ha.2.2)
    let tr : Block2 ≃L[ℝ] Block2 :=
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
    have hO : ContDiffOn ℝ ∞ (fun a : ℝ × QuotientPoint => 1+a.1 • O₁ a) Ω :=
      contDiffOn_const.add (contDiffOn_fst.smul (hO₁.mono inter_subset_left))
    have hTr := tr.contDiff.comp_contDiffOn hO
    exact hInv.smul (hTr.mul ((P.seedMaster_scaledPhysical_smooth hD (hk₂.sub hd₂)).mono hSubW))
  refine ⟨Ω,hΩ,hCore,A,Z,hA.mono inter_subset_left,hZ,?_⟩
  intro a ha p hp
  have ha₀ : 0 < a := by linarith
  have hq : a⁻¹ ∈ Icc 0 (1/6 : ℝ) := by
    refine ⟨inv_nonneg.mpr ha₀.le,?_⟩
    simpa only [one_div] using (inv_le_inv₀ ha₀ (show (0 : ℝ) < 6 by norm_num)).mpr ha
  have hr : 0 < p.2 := hp.2.2
  have hIn : (a⁻¹,p) ∈ Ω := hCore ⟨hq,hp.1,hp.2.1,hr.le⟩
  have hSigned : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  obtain ⟨hk,hVjet,_⟩ := hJets p hSigned
  have hd : D p = 1+p.2^2*d₂ p := by
    apply mul_left_cancel₀ hr.ne'
    rw [← hV p hSigned,hVjet]
    ring
  have hf : P.fields.k p - D p = p.2^2*f p := by
    rw [hk,hd]
    dsimp only [f]
    ring
  obtain ⟨hO,hCon⟩ := hRot a ha p hp
  refine ⟨hCon,?_⟩
  rw [SeedDiamondRawInputs.seedMaster_scaledPhysical_eq P hχ hz D f (a := a) (by linarith)
    hp (hV p hSigned) hf hIn.2.2,hO]

end QG.Scalar.Laboratory
