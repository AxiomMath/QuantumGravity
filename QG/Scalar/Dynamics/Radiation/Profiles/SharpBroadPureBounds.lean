import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadPureCap
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadPower

/-! Comoving graph bounds for the pure cubic shell at every radius. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges)
open private cubic_cap_widen from QG.Scalar.Fields.Newton.Cubic.NewtonCubicPureCap
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- Every pure shell acts on the joint fluctuation core with a uniform graph price. -/
theorem broad_pure_bounds (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧ ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ),
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      let ℓ := wickVertexDyadicStageLength (w.J i)
      ∃ T : Module.End ℂ (movingEnergyCore J),
        (∀ v, (T v).val = (S.scaling L).symm (newtonCubicShell C w i
          (newtonCubicScaled c hL (newtonJointToFree S c v)))) ∧
        ∀ m, movingCoreBound ((L:ℂ) • T) m (m+6) (K m * ℓ^(m+123)) := by
  obtain ⟨K,hK,hCap⟩ := broad_pure_cap C w
  obtain ⟨D,hD,hLift⟩ := broad_comoving c 4
  have hK₀ := zero_le_one.trans hK
  refine ⟨fun m => D m * K^(m+1), fun m => mul_nonneg (hD m) (pow_nonneg hK₀ _), ?_⟩
  intro L hL i S J ℓ
  have hL₀ := zero_lt_one.trans_le hL
  have hℓ : 1 ≤ ℓ := (idealColourCut_stage w i).1
  have hℓ₀ := zero_le_one.trans hℓ
  have hPrice : 0 ≤ K*ℓ^123/L := div_nonneg (mul_nonneg hK₀ (pow_nonneg hℓ₀ _)) hL₀.le
  obtain ⟨hSym,hBand⟩ := hCap hL i
  obtain ⟨T,hT,hBounds⟩ := hLift (K*ℓ) (one_le_mul_of_one_le_of_one_le hK hℓ)
    hL (newtonCubicShell C w i) hPrice hSym hBand
  refine ⟨T,hT,fun m => ?_⟩
  have hBound := movingCoreBound_smul (L:ℂ) (hBounds m)
  have hCoeff : ‖(L:ℂ)‖ * (D m * (K*ℓ)^m * (K*ℓ^123/L)) =
      (D m * K^(m+1)) * ℓ^(m+123) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hL₀.le, mul_pow, pow_succ K m, pow_add ℓ m 123]
    calc
      _ = (D m * (K^m*ℓ^m)) * (L * (K*ℓ^123/L)) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hL₀.ne']; ring
  rwa [hCoeff] at hBound

/-- At radii at least the dilation, the pure shell retains the ratio of
the dilation to the radius and loses five powers of the graph norm. -/
theorem broad_pure_large (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧ ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ),
      L ≤ idealColourCutRadius w i →
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      let ℓ := wickVertexDyadicStageLength (w.J i)
      ∃ T : Module.End ℂ (movingEnergyCore J),
        (∀ v, (T v).val = (S.scaling L).symm (newtonCubicShell C w i
          (newtonCubicScaled c hL (newtonJointToFree S c v)))) ∧
        ∀ m, movingCoreBound ((L:ℂ) • T) m (m+5)
          (K m * ℓ^122 * (L / idealColourCutRadius w i)) := by
  obtain ⟨V,hV,hLimit⟩ := newton_cubic_reference C w
  obtain ⟨K,hK,hNumber⟩ := newton_cubic_number C w
  obtain ⟨D,hD,hLift⟩ := newton_cubic_comoving c 3 (pulseShellWidth w+2)
    (by linarith [pulseShellWidth_one w])
  refine ⟨fun m => D m * K, fun m => mul_nonneg (hD m) hK, ?_⟩
  intro L hL i hLarge S J ℓ
  let s := idealColourCutRadius w i
  let E := S.jointEnergy (L*c.hbar) 1
  let Q := newtonCubicShell C w i
  let A := K*ℓ^122*s⁻¹
  have hL₀ := zero_lt_one.trans_le hL
  have hs := hL₀.trans_le hLarge
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (idealColourCut_stage w i).1
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hK (pow_nonneg hℓ _)) (inv_nonneg.mpr hs.le)
  have hC₁ : 0 ≤ 2*w.C₁ := by linarith [w.energy, c.quantum]
  obtain ⟨hSym,hTransfer⟩ := pulse_contact_transfer C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w S V hV i Q (hLimit i)
  have hCount (t : ℝ) (m : ℕ) (v : (idealColourEnergyPower S c).domain)
      (_ : (S.fock c.hbar).energy.P (Iic t) v.val = v.val)
      (hm : (S.fock c.hbar).number.P (Iic (m:ℝ)) v.val = v.val) :
      (S.fock c.hbar).number.P (Iic ((m+2:ℕ):ℝ)) (Q v) = Q v := by
    refine cubic_cap_widen _ (show ((m+1:ℕ):ℝ) ≤ ((m+2:ℕ):ℝ) from ?_) ?_
    · exact_mod_cast (show m+1 ≤ m+2 by omega)
    · exact newton_cubic_reference_count C (ramp c) (profile c) w S V hV
        (newtonCubicShell C w) hLimit i m v hm
  have hWidth : L*(2*w.C₁/s) ≤ pulseShellWidth w := calc
    _ = (L/s)*(2*w.C₁) := by ring
    _ ≤ 1*(2*w.C₁) := mul_le_mul_of_nonneg_right ((div_le_one hs).mpr hLarge) hC₁
    _ ≤ _ := by unfold pulseShellWidth; linarith [c.quantum]
  have hCap (t : ℝ) (ht : 0 ≤ t) (v : (idealColourEnergyPower S c).domain)
      (hv : E.P (Iic t) v.val = v.val) :
      E.P (Iic (t+(pulseShellWidth w+2))) (Q v) = Q v ∧
        ‖Q v‖ ≤ A*(1+t)^3*‖v.val‖ := by
    constructor
    · exact cubic_cap_widen E (by linarith only [hWidth])
        (newton_cubic_joint_transfer S c hL₀ (div_nonneg hC₁ hs.le) Q hTransfer hCount v hv)
    · let F := (S.fock c.hbar).number
      obtain ⟨u,hu,huNorm⟩ := reached_wait_capped_power F (wickVertexDyadic_number_nonnegative S c.hbar)
        ht (by norm_num : (0:ℝ) ≤ 3) (newton_cubic_joint_number_cap S c hL₀.le hv)
      rw [Real.rpow_ofNat] at huNorm
      calc
        ‖Q v‖ ≤ A*‖u‖ := hNumber i v hu
        _ ≤ A*((1+t)^3*‖v.val‖) := mul_le_mul_of_nonneg_left huNorm hA
        _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨T,hT,hBounds⟩ := hLift hL Q hA hSym hCap
  refine ⟨T,hT,fun m => ?_⟩
  have hBound := movingCoreBound_smul (L:ℂ) (hBounds m)
  have hCoeff : ‖(L:ℂ)‖ * (D m * A) = (D m * K) * ℓ^122 * (L/s) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hL₀.le, div_eq_mul_inv]
    dsimp only [A]
    ring
  rwa [hCoeff] at hBound

end QG.Scalar.Dynamics.Radiation
