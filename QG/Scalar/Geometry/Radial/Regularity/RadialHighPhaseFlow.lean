import QG.Scalar.Geometry.Radial.Regularity.RadialHighFrequency
import QG.Scalar.Fields.Reconstruction.StrongSourceODE
import QG.Scalar.Geometry.Flow.CutFlow

/-! Signed Fourier-regularized solutions for a screened one-loss generator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped NNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow
open private boundedODE linearRadialCut linearRadialCut_norm linearRadialCut_lipschitz
  from QG.Scalar.Fields.Reconstruction.StrongSourceODE
open private radial_energyCutoff_smooth from QG.Scalar.Geometry.Radial.Regularity.RadialHighFrequency

private theorem bounded_phase_ode_signed (B : ℝ → Phase →L[ℝ] Phase)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-T) T))
    (hB : ∀ s ∈ Icc (-T) T, ‖B s‖ ≤ C) (x : Phase) :
    ∃ f : ℝ → Phase, f 0 = x ∧
      ∀ s ∈ Icc (-T) T, HasDerivAt f (B s (f s)) s := by
  let cap (s : ℝ) := max (-T) (min T s)
  have hcap (s : ℝ) : cap s ∈ Icc (-T) T :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcapEq (s : ℝ) (hs : s ∈ Icc (-T) T) : cap s = s :=
    by rw [show cap s = max (-T) (min T s) from rfl,min_eq_right hs.2,max_eq_right hs.1]
  have hcapC : Continuous cap := continuous_const.max (continuous_const.min continuous_id)
  let R := ‖x‖ * Real.exp (C * T) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let g (s : ℝ) (v : Phase) := B (cap s) (linearRadialCut R v)
  have hgC (v : Phase) : Continuous (fun s => g s v) :=
    continuousOn_univ.mp ((hBc (linearRadialCut R v)).comp hcapC.continuousOn
      (fun s _ => hcap s))
  have hgB (s : ℝ) (v : Phase) : ‖g s v‖ ≤ C * R :=
    ((B (cap s)).le_opNorm _).trans
      (mul_le_mul (hB _ (hcap s)) ((linearRadialCut_norm hR v).trans (min_le_left _ _))
        (norm_nonneg _) hC)
  have hgV (s : ℝ) (v : Phase) : ‖g s v‖ ≤ C * ‖v‖ :=
    ((B (cap s)).le_opNorm _).trans
      (mul_le_mul (hB _ (hcap s)) ((linearRadialCut_norm hR v).trans (min_le_right _ _))
        (norm_nonneg _) hC)
  let C' : ℝ≥0 := ⟨C,hC⟩
  have hgL (s : ℝ) : LipschitzWith (C' * 2) (g s) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (B (cap s) (linearRadialCut R u)) (B (cap s) (linearRadialCut R v)) ≤ _
    rw [dist_eq_norm, ← map_sub]
    have hu : ‖linearRadialCut R u - linearRadialCut R v‖ ≤ 2 * ‖u-v‖ := by
      simpa only [dist_eq_norm,NNReal.coe_ofNat] using (linearRadialCut_lipschitz hR).dist_le_mul u v
    calc
      _ ≤ ‖B (cap s)‖ * ‖linearRadialCut R u - linearRadialCut R v‖ := (B (cap s)).le_opNorm _
      _ ≤ C * (2 * ‖u-v‖) := mul_le_mul (hB _ (hcap s)) hu (norm_nonneg _) hC
      _ = _ := by rw [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc,dist_eq_norm]; rfl
  obtain ⟨v,hv,hv'⟩ := boundedODE g 0 x hgC
    (fun _ _ => ⟨C' * ⟨R,hR.le⟩,C' * 2, fun s _ => ⟨hgB s,hgL s⟩⟩)
  refine ⟨v,hv,fun s hs => (hv' s).congr_deriv ?_⟩
  let σ : ℝ := if 0 ≤ s then 1 else -1
  have hσ : |σ| = 1 := by dsimp [σ]; split <;> norm_num
  have hσs : σ * |s| = s := by
    dsimp [σ]
    split
    next h => simp [abs_of_nonneg h]
    next h => simp [abs_of_nonpos (le_of_not_ge h)]
  let w (r : ℝ) := v (σ * r)
  let dw (r : ℝ) := σ • g (σ * r) (v (σ * r))
  have hw (r : ℝ) : HasDerivAt w (dw r) r := by
    simpa only [w,dw,Function.comp_def,mul_one] using!
      (hv' (σ*r)).scomp r ((hasDerivAt_id' r).const_mul σ)
  have hSpeed (r : ℝ) : ‖dw r‖ ≤ (C' : ℝ) * ‖w r‖ + 0 := by
    simp only [dw,norm_smul,Real.norm_eq_abs,hσ,one_mul,add_zero]
    exact hgV _ _
  have h0 : ‖w 0‖ ≤ ‖x‖ := by simp [w,hv]
  have htime : |s| ∈ Icc (0 : ℝ) |s| := ⟨abs_nonneg _,le_rfl⟩
  have hGr := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun r _ => (hw r).continuousAt.continuousWithinAt)
    (fun r _ => (hw r).hasDerivWithinAt) h0 (fun r _ => hSpeed r) |s| htime
  have hSmall : ‖v s‖ ≤ R := by
    rw [gronwallBound_ε0] at hGr
    change ‖v (σ*|s|)‖ ≤ _ at hGr
    rw [hσs,sub_zero] at hGr
    apply hGr.trans
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hC)) (norm_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)
  simp [g,hcapEq s hs,linearRadialCut,max_eq_right hSmall,hR.ne']

private def screenedHighCut (n : ℕ) : Phase →L[ℝ] Phase :=
  cutP n ∘L freeProjection

private theorem screenedHighCut_apply (n : ℕ) {y : Amp} (hy : X 0 y) :
    screenedHighCut n (coordinates 0 y) = coordinates 0 (energyCutoff n y) := by
  change cutP n (freeProjection (coordinates 0 y)) = _
  rw [freeProjection_eq_of_mem (coordinates_mem_freeSpace_of_order hy),cutP_apply n hy]

private theorem screenedHighCut_idem (n : ℕ) (p : Phase) :
    screenedHighCut n (screenedHighCut n p) = screenedHighCut n p := by
  obtain ⟨z,hz,hEq⟩ := freeSpace_realize_order 0 (freeProjection_mem p)
  change screenedHighCut n (cutP n (freeProjection p)) = _
  rw [← hEq,cutP_apply n hz,
    screenedHighCut_apply n (radial_energyCutoff_smooth hz n 0),energyCutoff_idem]
  exact (cutP_apply n hz).symm.trans (congrArg (cutP n) hEq)

end QG.Scalar.Geometry.Dirichlet
