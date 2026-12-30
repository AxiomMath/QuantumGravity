import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledRotationNormalize

/-! The polar rotation and connection extend smoothly after removal of
one inverse angular factor. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The scaled connection differentiates the scaled rotation in the
two chart directions at fixed inverse angular parameter. -/
def seedMasterScaledA₁ (E : SeedDiamondRawInputs e z τ b) (D : QuotientPoint → ℝ)
    (a : ℝ × QuotientPoint) : Block2 :=
  let O₁ := seedMasterScaledO₁ E D
  (1 + a.1 • O₁ a)ᵀ *
    (fderiv ℝ O₁ a (0,(1,0)) - (D a.2/2) • fderiv ℝ O₁ a (0,(0,1)))

private theorem seedMaster_scaledO₁_contDiffOn (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) {Ω : Set (ℝ × QuotientPoint)}
    (hζ : ContDiffOn ℝ ∞ (seedMasterScaledZFactor E) Ω)
    (hd : ContDiffOn ℝ ∞ (seedMasterScaledPivot E D) Ω)
    (hDet : ContDiffOn ℝ ∞ (seedMasterScaledDet E D) Ω)
    (hNZ : ∀ a ∈ Ω, seedMasterScaledDet E D a ≠ 0) :
    ContDiffOn ℝ ∞ (seedMasterScaledO₁ E D) Ω := by
  let L : (Fin 2 → Fin 2 → ℝ) ≃L[ℝ] Block2 :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  have hEntries : ∀ i j, ContDiffOn ℝ ∞ (fun a => seedMasterScaledO₁ E D a i j) Ω := by
    intro i j
    have hInv := hDet.inv hNZ
    have hDiag : ContDiffOn ℝ ∞
        (fun a => (seedMasterScaledDet E D a)⁻¹ * (-2*a.1*(seedMasterScaledZFactor E a)^2)) Ω :=
      hInv.mul ((contDiffOn_const.mul contDiffOn_fst).mul (hζ.pow 2))
    have hOff (s : ℝ) : ContDiffOn ℝ ∞
        (fun a => (seedMasterScaledDet E D a)⁻¹ *
          (s*seedMasterScaledZFactor E a*seedMasterScaledPivot E D a)) Ω :=
      hInv.mul ((contDiffOn_const.mul hζ).mul hd)
    fin_cases i <;> fin_cases j
    · exact hDiag
    · exact hOff (-2)
    · exact hOff 2
    · exact hDiag
  exact L.contDiff.contDiffOn.comp (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hEntries i))
    (fun _ _ => mem_univ _)

private theorem seedMaster_scaledA₁_contDiffOn (E : SeedDiamondRawInputs e z τ b)
    (D : QuotientPoint → ℝ) {Ω : Set (ℝ × QuotientPoint)} (hΩ : IsOpen Ω)
    (hO₁ : ContDiffOn ℝ ∞ (seedMasterScaledO₁ E D) Ω)
    (hD : ContDiffOn ℝ ∞ (fun a : ℝ × QuotientPoint => D a.2) Ω) :
    ContDiffOn ℝ ∞ (seedMasterScaledA₁ E D) Ω := by
  let tr : Block2 ≃L[ℝ] Block2 :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have hO : ContDiffOn ℝ ∞ (fun a : ℝ × QuotientPoint => 1 + a.1 • seedMasterScaledO₁ E D a) Ω :=
    contDiffOn_const.add (contDiffOn_fst.smul hO₁)
  have hOt : ContDiffOn ℝ ∞
      (fun a : ℝ × QuotientPoint => (1 + a.1 • seedMasterScaledO₁ E D a)ᵀ) Ω :=
    tr.contDiff.contDiffOn.comp hO (fun _ _ => mem_univ _)
  have hD₁ := hO₁.fderiv_of_isOpen hΩ (m := ∞) (by simp)
  exact hOt.mul ((hD₁.clm_apply contDiffOn_const).sub
    ((hD.div_const 2).smul (hD₁.clm_apply contDiffOn_const)))

/-- The scaled coefficients are jointly smooth through q = 0 and r = 0,
and reconstruct the original coefficients throughout the positive patch. -/
theorem SeedDiamondRawInputs.seedMaster_scaledRotation
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    ∃ Ω : Set (ℝ × QuotientPoint), IsOpen Ω ∧
      Icc 0 (1/6 : ℝ) ×ˢ (E.U ×ˢ (E.S ∩ Ici 0)) ⊆ Ω ∧
      ∃ O₁ A₁ : (ℝ × QuotientPoint) → Block2, ContDiffOn ℝ ∞ O₁ Ω ∧
        ContDiffOn ℝ ∞ A₁ Ω ∧ ∀ a ≥ (6 : ℝ), ∀ p ∈ (E.realize hχ hz).patch,
          seedMasterO E a p = 1 + a⁻¹ • O₁ (a⁻¹,p) ∧
            seedMasterPolarConnection E a p = a⁻¹ • A₁ (a⁻¹,p) := by
  obtain ⟨D,hD,hV,_,hDBounds⟩ := E.seedMaster_scaledSpeed hχ hz
  let P := Iio (1/2 : ℝ) ×ˢ (E.U ×ˢ E.S)
  let Ω := P ∩ {a | seedMasterScaledDet E D a ≠ 0}
  let O₁ := seedMasterScaledO₁ E D
  have hP : IsOpen P := isOpen_Iio.prod (E.open_u.prod E.open_s)
  obtain ⟨_,_,hζ,_,_,hd,hDet⟩ := E.seedMaster_scaledCoefficients_contDiffOn D hD
  have hΩ : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    have hNear := hP.mem_nhds ha.1
    exact inter_mem hNear ((hDet.continuousOn.continuousAt hNear).tendsto
      (isClosed_singleton.isOpen_compl.mem_nhds ha.2))
  have hCore : Icc 0 (1/6 : ℝ) ×ˢ (E.U ×ˢ (E.S ∩ Ici 0)) ⊆ Ω := by
    intro a ha
    have hq : a.1 < 1/2 := ha.1.2.trans_lt (by norm_num)
    have hp : a.2 ∈ E.U ×ˢ E.S := ⟨ha.2.1,ha.2.2.1⟩
    obtain ⟨hD₀,hDk⟩ := hDBounds a.2 hp ha.2.2.2
    exact ⟨⟨hq,hp⟩,(E.seedMaster_scaledDet_pos D hp ha.1.1 hq hD₀.le hDk).ne'⟩
  have hSub : Ω ⊆ P := inter_subset_left
  have hO₁ : ContDiffOn ℝ ∞ O₁ Ω :=
    seedMaster_scaledO₁_contDiffOn E D (hζ.mono hSub) (hd.mono hSub) (hDet.mono hSub) inter_subset_right
  have hD' := hD.comp contDiffOn_snd (show MapsTo Prod.snd Ω (E.U ×ˢ E.S) from fun _ h => h.1.2)
  have hA₁ := seedMaster_scaledA₁_contDiffOn E D hΩ hO₁ hD'
  refine ⟨Ω,hΩ,hCore,O₁,seedMasterScaledA₁ E D,hO₁,hA₁,?_⟩
  intro a ha p hp
  let q := a⁻¹
  have ha₀ : 0 < a := by linarith
  have ha₂ : 2 < a := by linarith
  have hq : q ∈ Icc 0 (1/6 : ℝ) := by
    refine ⟨inv_nonneg.mpr ha₀.le,?_⟩
    simpa only [one_div] using (inv_le_inv₀ ha₀ (show (0 : ℝ) < 6 by norm_num)).mpr ha
  have hFactor (p' : QuotientPoint) (hp' : p' ∈ (E.realize hχ hz).patch) :
      seedMasterO E a p' = 1 + q • O₁ (q,p') :=
    E.seedMaster_scaledO_eq D ha₂ (hV p' ⟨hp'.1,hp'.2.1⟩)
      (E.seedMaster_det_pos hχ hz ha₂ hp').ne'.isUnit
  refine ⟨hFactor p hp,?_⟩
  have hRadius : 0 < p.2 := hp.2.2
  have hIn : (q,p) ∈ Ω := hCore ⟨hq,hp.1,hp.2.1,show p.2 ∈ Ici 0 from hRadius.le⟩
  have hF : DifferentiableAt ℝ O₁ (q,p) :=
    (hO₁.contDiffAt (hΩ.mem_nhds hIn)).differentiableAt (by simp)
  have hEq : seedMasterO E a =ᶠ[𝓝 p] fun p' => 1 + q • O₁ (q,p') :=
    ((E.realize hχ hz).chart.1.eventually_mem hp).mono hFactor
  have hu : HasDerivAt (fun u : ℝ => (q,(u,p.2))) (0,(1,0)) p.1 :=
    (hasDerivAt_const p.1 q).prodMk ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have hr : HasDerivAt (fun r : ℝ => (q,(p.1,r))) (0,(0,1)) p.2 :=
    (hasDerivAt_const p.2 q).prodMk ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have hPathU : Tendsto (fun u : ℝ => (u,p.2)) (𝓝 p.1) (𝓝 p) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hPathR : Tendsto (fun r : ℝ => (p.1,r)) (𝓝 p.2) (𝓝 p) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hu' := (hF.hasFDerivAt.comp_hasDerivAt _ hu).const_smul q |>.const_add (1 : Block2)
  have hr' := (hF.hasFDerivAt.comp_hasDerivAt _ hr).const_smul q |>.const_add (1 : Block2)
  have hDu : angularSliceDeriv (seedMasterO E a) p = q • fderiv ℝ O₁ (q,p) (0,(1,0)) :=
    (hu'.congr_of_eventuallyEq (hEq.comp_tendsto hPathU)).deriv
  have hDr : radialSliceDeriv (seedMasterO E a) p = q • fderiv ℝ O₁ (q,p) (0,(0,1)) :=
    (hr'.congr_of_eventuallyEq (hEq.comp_tendsto hPathR)).deriv
  have hSpeed : monopoleD E p = D p := by
    rw [monopoleD,hV p ⟨hp.1,hp.2.1⟩,mul_div_cancel_left₀ _ hRadius.ne']
  change (seedMasterO E a p)ᵀ *
    (angularSliceDeriv (seedMasterO E a) p -
      (monopoleD E p/2) • radialSliceDeriv (seedMasterO E a) p) = _
  rw [hFactor p hp,hDu,hDr,hSpeed]
  change (1 + q • O₁ (q,p))ᵀ *
      (q • fderiv ℝ O₁ (q,p) (0,(1,0)) - (D p/2) • (q • fderiv ℝ O₁ (q,p) (0,(0,1)))) =
    q • ((1 + q • O₁ (q,p))ᵀ *
      (fderiv ℝ O₁ (q,p) (0,(1,0)) - (D p/2) • fderiv ℝ O₁ (q,p) (0,(0,1))))
  rw [smul_comm (D p/2) q,← smul_sub,mul_smul_comm]

end QG.Scalar.Laboratory
