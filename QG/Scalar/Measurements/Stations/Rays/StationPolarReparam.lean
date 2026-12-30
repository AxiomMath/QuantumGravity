import QG.Scalar.Measurements.NullFaces.Flux.StationProbeReparam
import QG.Scalar.Measurements.NullFaces.Flux.FaceEquatorialMasterGreen

/-! The polar master pair in the conformal station coordinates. -/

noncomputable section

open Filter
open QG.Scalar.Laboratory (facePolarWaveAt)
open QG.ScalarModel.Null (Block2 Duo)
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  radialSliceDeriv_contDiffAt from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

theorem stationPolarReparam {p : ℝ × ℝ} {Q : ℝ × ℝ → ℝ × ℝ}
    {T : ℝ × ℝ → Duo} {d ρ : ℝ × ℝ → ℝ} {κ : ℝ} {A Z : Block2}
    (hQ : ContDiffAt ℝ 2 Q p) (hT : ContDiffAt ℝ 2 T (Q p))
    (hd : DifferentiableAt ℝ d (Q p)) (hρ : DifferentiableAt ℝ ρ p)
    (hConst : fderiv ℝ ρ p (1,-1) = 0)
    (hOutgoing : ∀ᶠ q in 𝓝 p, fderiv ℝ Q q (1,1) = (-2*ρ q, ρ q * d (Q q)))
    (hIncoming : fderiv ℝ Q p (1,-1) = (0,-κ))
    (hEq : (2:ℝ) • (radialSliceDeriv (angularSliceDeriv T) (Q p) + A *ᵥ radialSliceDeriv T (Q p)) =
      radialSliceDeriv (fun q => d q • radialSliceDeriv T q) (Q p) + Z *ᵥ T (Q p)) :
    let Y := T ∘ Q
    let dt := fun (f : ℝ × ℝ → Duo) (z : ℝ × ℝ) => fderiv ℝ f z (1,0)
    let dx := fun (f : ℝ × ℝ → Duo) (z : ℝ × ℝ) => fderiv ℝ f z (0,1)
    facePolarWaveAt (ρ p • A) ((-(ρ p * κ)) • Z) (Y p) (dt Y p) (dx Y p)
      (dt (dt Y) p) (dx (dx Y) p) = 0 := by
  intro Y dt dx
  let F (q : ℝ × ℝ) := (2 : ℝ) • angularSliceDeriv T q - d q • radialSliceDeriv T q
  have hQ' := hQ.differentiableAt (by norm_num)
  have hT' := hT.differentiableAt (by norm_num)
  have hY : ContDiffAt ℝ 2 Y p := hT.comp p hQ
  have hTD : ContDiffAt ℝ 1 (fderiv ℝ T) (Q p) := hT.fderiv_right (by norm_num)
  have hTu : DifferentiableAt ℝ (angularSliceDeriv T) (Q p) := by
    have hf := (hTD.clm_apply (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))).differentiableAt_one
    apply hf.congr_of_eventuallyEq
    filter_upwards [hT.eventually (by norm_num)] with q hq
    exact angularSliceDeriv_eq (hq.differentiableAt (by norm_num))
  have hTr := (radialSliceDeriv_contDiffAt (m := 1) hT).differentiableAt_one
  have hProd : DifferentiableAt ℝ (fun q => d q • radialSliceDeriv T q) (Q p) := hd.smul hTr
  have hF : DifferentiableAt ℝ F (Q p) := (hTu.const_smul (2 : ℝ)).sub hProd
  have hPlus : ((1,1) : ℝ × ℝ) = (1,0) + (0,1) := by ext <;> norm_num
  have hMinus : ((1,-1) : ℝ × ℝ) = (1,0) - (0,1) := by ext <;> norm_num
  have hIn {G : ℝ × ℝ → Duo} (hG : DifferentiableAt ℝ G (Q p)) :
      fderiv ℝ (G ∘ Q) p (1,-1) = (-κ) • radialSliceDeriv G (Q p) := by
    have hDirection : ((0,-κ) : ℝ × ℝ) = (-κ) • ((0,1) : ℝ × ℝ) := by
      ext <;> simp [smul_eq_mul]
    rw [fderiv_comp p hG hQ', ContinuousLinearMap.comp_apply, hIncoming, hDirection,
      map_smul, ← radialSliceDeriv_eq hG]
  have hFirst : dx Y p - dt Y p = κ • radialSliceDeriv T (Q p) := by
    calc
      _ = -(fderiv ℝ Y p (1,-1)) := by
        rw [hMinus, map_sub, neg_sub]
      _ = _ := by
        change -(fderiv ℝ (T ∘ Q) p (1,-1)) = _
        rw [hIn hT', neg_smul, neg_neg]
  have hOut : (fun q => fderiv ℝ Y q (1,1)) =ᶠ[𝓝 p]
      (fun q => (-ρ q) • F (Q q)) := by
    filter_upwards [hQ.eventually (by norm_num),
      hQ.continuousAt.tendsto.eventually (hT.eventually (by norm_num)), hOutgoing]
      with q hQq hTq hq
    have hQq' := hQq.differentiableAt (by norm_num)
    have hTq' := hTq.differentiableAt (by norm_num)
    have hDirection : ((-2*ρ q, ρ q * d (Q q)) : ℝ × ℝ) =
        (-2*ρ q) • ((1,0) : ℝ × ℝ) + (ρ q * d (Q q)) • ((0,1) : ℝ × ℝ) := by
      ext <;> simp [smul_eq_mul]
    change fderiv ℝ (T ∘ Q) q (1,1) = _
    rw [fderiv_comp q hTq' hQq', ContinuousLinearMap.comp_apply, hq, hDirection, map_add,
      map_smul, map_smul, ← angularSliceDeriv_eq hTq', ← radialSliceDeriv_eq hTq']
    ext i
    simp only [F, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
    ring
  have hFR : radialSliceDeriv F (Q p) =
      Z *ᵥ T (Q p) - (2:ℝ) • (A *ᵥ radialSliceDeriv T (Q p)) := by
    rw [radialSliceDeriv_eq hF]
    change fderiv ℝ (fun q => ((2 : ℝ) • angularSliceDeriv T) q - d q • radialSliceDeriv T q)
      (Q p) (0,1) = _
    rw [fderiv_fun_sub (hTu.const_smul (2 : ℝ)) hProd, sub_apply, fderiv_const_smul hTu,
      smul_apply, ← radialSliceDeriv_eq hTu, ← radialSliceDeriv_eq hProd]
    calc
      _ = (2:ℝ) • (radialSliceDeriv (angularSliceDeriv T) (Q p) +
          A *ᵥ radialSliceDeriv T (Q p)) - (2:ℝ) • (A *ᵥ radialSliceDeriv T (Q p)) -
          radialSliceDeriv (fun q => d q • radialSliceDeriv T q) (Q p) := by
        rw [smul_add]
        abel
      _ = _ := by rw [hEq]; abel
  have hYD : ContDiffAt ℝ 1 (fderiv ℝ Y) p := hY.fderiv_right (by norm_num)
  have hDiff (v : ℝ × ℝ) : DifferentiableAt ℝ (fun q => fderiv ℝ Y q v) p :=
    (hYD.clm_apply contDiffAt_const).differentiableAt_one
  have hMixed : fderiv ℝ (dt Y) p (0,1) = fderiv ℝ (dx Y) p (1,0) := by
    simpa [dt, dx, fderiv_clm_apply hYD.differentiableAt_one (differentiableAt_const _)]
      using hY.isSymmSndFDerivAt (by norm_num) (0,1) (1,0)
  have hSum : (fun q => fderiv ℝ Y q (1,1)) = fun q => dt Y q + dx Y q := by
    funext q
    rw [hPlus, map_add]
  have hWave : fderiv ℝ (fun q => fderiv ℝ Y q (1,1)) p (1,-1) =
      dt (dt Y) p - dx (dx Y) p := by
    rw [hSum, fderiv_fun_add (show DifferentiableAt ℝ (dt Y) p from hDiff (1,0))
      (show DifferentiableAt ℝ (dx Y) p from hDiff (0,1)), add_apply, hMinus,
      map_sub, map_sub, hMixed]
    change _ = fderiv ℝ (dt Y) p (1,0) - fderiv ℝ (dx Y) p (0,1)
    abel
  have hSecond : dt (dt Y) p - dx (dx Y) p =
      (ρ p * κ) • (Z *ᵥ T (Q p) - (2:ℝ) • (A *ᵥ radialSliceDeriv T (Q p))) := by
    rw [← hWave, hOut.fderiv_eq]
    change fderiv ℝ (fun q => (-ρ) q • (F ∘ Q) q) p (1,-1) = _
    rw [fderiv_fun_smul hρ.neg (hF.comp p hQ')]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.neg_apply, fderiv_neg, neg_apply,
      hConst, neg_zero, zero_smul, add_zero, hIn hF, hFR, smul_smul, neg_mul_neg]
  rw [facePolarWaveAt, hFirst, hSecond]
  change _ + _ + _ *ᵥ T (Q p) = 0
  ext i
  simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
    Pi.zero_apply]
  ring

end QG.Scalar.Measurements.Stations
