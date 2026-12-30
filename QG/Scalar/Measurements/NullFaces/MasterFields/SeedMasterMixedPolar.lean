import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterScaledPotential

/-! Physical high-polar coefficients as smooth endomorphisms on the positive patch. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def seedMasterPolarEndomorphism : Block2 →L[ℝ] (Duo →L[ℝ] Duo) :=
  ((Module.End.toContinuousLinearMap Duo).toLinearMap.comp
    (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

private theorem seedMasterPolarEndomorphism_apply (A : Block2) (w : Duo) :
    seedMasterPolarEndomorphism A w = A *ᵥ w := rfl

/-- The literal positive-radius speed, rotation, and potential give smooth
endomorphisms for the mixed Cauchy system at every angular parameter `a ≥ 6`. -/
theorem seedMasterMixedPolar (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 6 ≤ a) :
    let D := E.realize hχ hz
    ContDiffOn ℝ ∞ (monopoleD E) D.patch ∧
      ∃ M P Z : QuotientPoint → Duo →L[ℝ] Duo,
        ContDiffOn ℝ ∞ M D.patch ∧ ContDiffOn ℝ ∞ P D.patch ∧ ContDiffOn ℝ ∞ Z D.patch ∧
        ∀ p ∈ D.patch, ∀ w : Duo,
          P p (M p w) = w ∧ M p (P p w) = w ∧
          M p w = seedMasterO E a p *ᵥ w ∧ P p w = (seedMasterO E a p)ᵀ *ᵥ w ∧
          ((P p).comp
            (angularSliceDeriv M p - (monopoleD E p/2) • radialSliceDeriv M p)) w =
                seedMasterPolarConnection E a p *ᵥ w ∧
          Z p w = seedMasterPolarPotential E a p *ᵥ w := by
  intro D
  have hPatch : IsOpen D.patch := E.open_u.prod (E.open_s.inter isOpen_Ioi)
  have hSigned : D.patch ⊆ E.U ×ˢ E.S := fun _ hp => ⟨hp.1,hp.2.1⟩
  have hSpeed : ContDiffOn ℝ ∞ (monopoleD E) D.patch :=
    (E.fields.smooth.2.1.mono hSigned).div contDiffOn_snd (fun p hp => hp.2.2.ne')
  have ha₂ : 2 < a := by linarith
  have hDet (p : QuotientPoint) (hp : p ∈ D.patch) : IsUnit (seedHighPolarM E a p).det :=
    (E.seedMaster_det_pos hχ hz ha₂ hp).ne'.isUnit
  let O := seedMasterO E a
  have hO : ContDiffOn ℝ ∞ O D.patch := by
    rw [contDiffOn_infty]
    intro n p hp
    exact (E.seedMaster_inverse_contDiffAt a (hSigned hp) (hDet p hp) n).2.2.contDiffWithinAt
  let tr : Block2 ≃L[ℝ] Block2 :=
    (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have hTr : ContDiffOn ℝ ∞ (fun p => (O p)ᵀ) D.patch := tr.contDiff.comp_contDiffOn hO
  obtain ⟨Ω,_,hCore,_,K,_,hK,hPotential⟩ := E.seedMaster_highPotentials hχ hz
  let j (p : QuotientPoint) := (a⁻¹,p)
  have hj : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  have haInv : a⁻¹ ∈ Icc 0 (1/6 : ℝ) := by
    have ha₀ : 0 < a := by linarith
    exact ⟨inv_nonneg.mpr ha₀.le,by
      simpa only [one_div] using (inv_le_inv₀ ha₀ (show (0 : ℝ) < 6 by norm_num)).mpr ha⟩
  have hjΩ : MapsTo j D.patch Ω := by
    intro p hp
    have hr : 0 < p.2 := hp.2.2
    exact hCore ⟨haInv,hp.1,hp.2.1,hr.le⟩
  have hCentrifugal : ContDiffOn ℝ ∞ (fun p : QuotientPoint => a*E.fields.k p/p.2^2) D.patch :=
    (contDiffOn_const.mul (E.fields.smooth.1.mono hSigned)).div (contDiffOn_snd.pow 2)
      (fun p hp => pow_ne_zero _ hp.2.2.ne')
  have hZ₀ : ContDiffOn ℝ ∞ (seedMasterPolarPotential E a) D.patch := by
    apply ((hK.comp hj.contDiffOn hjΩ).sub
      (hCentrifugal.smul (contDiffOn_const (c := (1 : Block2))))).congr
    intro p hp
    change seedMasterPolarPotential E a p = K (a⁻¹,p) - (a*E.fields.k p/p.2^2) • (1 : Block2)
    rw [← (hPotential a ha p hp).2,add_sub_cancel_right]
  let L := seedMasterPolarEndomorphism
  let M := L ∘ O
  let P (p : QuotientPoint) := L ((O p)ᵀ)
  let Z := L ∘ seedMasterPolarPotential E a
  have hM : ContDiffOn ℝ ∞ M D.patch := L.contDiff.comp_contDiffOn hO
  have hP : ContDiffOn ℝ ∞ P D.patch := L.contDiff.comp_contDiffOn hTr
  have hZ : ContDiffOn ℝ ∞ Z D.patch := L.contDiff.comp_contDiffOn hZ₀
  refine ⟨hSpeed,M,P,Z,hM,hP,hZ,fun p hp w => ?_⟩
  have hOrth : (O p)ᵀ * O p = 1 := (E.seedMaster_O_data a p (hDet p hp)).2.2
  have hOrth' : O p * (O p)ᵀ = 1 := mul_eq_one_comm.mp hOrth
  have hOd := (hO.contDiffAt (hPatch.mem_nhds hp)).differentiableAt (by simp)
  have hMd : DifferentiableAt ℝ M p := L.differentiableAt.comp p hOd
  have hJet : fderiv ℝ M p = L.comp (fderiv ℝ O p) :=
    (L.hasFDerivAt.comp p hOd.hasFDerivAt).fderiv
  have hU : angularSliceDeriv M p = L (angularSliceDeriv O p) := by
    rw [angularSliceDeriv_eq hMd,angularSliceDeriv_eq hOd,hJet]
    rfl
  have hR : radialSliceDeriv M p = L (radialSliceDeriv O p) := by
    rw [radialSliceDeriv_eq hMd,radialSliceDeriv_eq hOd,hJet]
    rfl
  refine ⟨?_,?_,seedMasterPolarEndomorphism_apply _ _,seedMasterPolarEndomorphism_apply _ _,
    ?_,seedMasterPolarEndomorphism_apply _ _⟩
  · change (O p)ᵀ *ᵥ (O p *ᵥ w) = w
    rw [Matrix.mulVec_mulVec,hOrth,Matrix.one_mulVec]
  · change O p *ᵥ ((O p)ᵀ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec,hOrth',Matrix.one_mulVec]
  · rw [hU,hR,← map_smul,← map_sub,ContinuousLinearMap.comp_apply]
    change (O p)ᵀ *ᵥ ((angularSliceDeriv O p - (monopoleD E p/2) •
      radialSliceDeriv O p) *ᵥ w) = _
    rw [Matrix.mulVec_mulVec,seedMasterPolarConnection]

end QG.Scalar.Laboratory
