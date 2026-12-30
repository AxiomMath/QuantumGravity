import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadJointRestore

/-! The normalized reference shell admits joint approximations in the opening frame. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → Amp}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

/-- The scaled reference output has arbitrary Hilbert accuracy by joint
columns in fluctuation coordinates. -/
theorem opening_reference_column {A : ℕ → EndJ}
    (hA : BroadJointCubic C w i L y A) (hy : BroadLabels c L y)
    (hL : Tendsto L atTop atTop) {k : ℕ} (hk : 1 ≤ k)
    (hi : ∀ᶠ n in atTop, r (w.d + i n) ≤ (L n^k)^32)
    {T : ℕ → Op completedHilbert}
    (hT : ∀ᶠ n in atTop, ∃ hD : 0 ≤ 2 * L n^(201/200 : ℝ),
      T n = broadReference C w hD (i n))
    (v : ℕ → CoreJ) (hv : JointColumn Jc L (fun n => (v n).1)) :
    let U (n : ℕ) : Unitary completedHilbert completedHilbert :=
      pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
    BroadApproxColumn Jc L (fun n => (L n : ℂ)⁻¹^2 • (U n).symm (T n (U n (v n).1))) := by
  intro U p hp
  let s (n : ℕ) := (L n : ℂ)⁻¹^2
  let z (n : ℕ) := A n (v n)
  let q (n : ℕ) := U n (z n).1
  have hCol : JointColumn Jc L (fun n => (s n • z n : CoreJ).1) := hA.controlled v hv
  refine ⟨_, hCol, ?_⟩
  obtain ⟨d, hd⟩ := exists_nat_ge (p + ((k*100 : ℕ) : ℝ) + 4)
  have hd₁ : 0 < (d : ℝ) + 1 := by positivity
  have hInputCut := (broad_joint_inputs c hL hv).cut completedSectors rfl hL hy.centre _ hd₁
  have hOutputCut := (broad_joint_inputs c hL hCol).cut completedSectors rfl hL hy.centre _ hd₁
  have hWide : Tendsto (fun n => L n^k) atTop atTop :=
    (tendsto_pow_atTop (by omega : k ≠ 0)).comp hL
  filter_upwards [hL.eventually_ge_atTop 8, hi, hT, hA.translates, hInputCut, hOutputCut,
    hWide.eventually (broad_reference_wide C w), hL.eventually (broad_reference_band C w)]
    with n hLarge hRadius hReference hTranslate hInputCut hOutputCut hCost hBand
  have hl : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 8).trans hLarge
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨hD, hTn⟩ := hReference
  obtain ⟨b, hbNear, _, _, hb⟩ := hInputCut
  obtain ⟨a, haNear, _, _, ha⟩ := hOutputCut
  have hCutRate : L n^(-((d : ℝ)+1)) * L n = L n^(-(d : ℝ)) := by
    rw [← Real.rpow_add_one hl₀.ne', show -((d : ℝ)+1)+1 = -(d : ℝ) by ring]
  rw [hCutRate] at hbNear haNear
  let E := (completedSectors.fock c.hbar).energy
  let J : Op completedHilbert := E.P (Iic ((3/2) * L n^(201/200 : ℝ)))
  let I : Op completedHilbert := 1
  have hJ (x : completedHilbert.E) : ‖J x‖ ≤ ‖x‖ :=
    (fromSpectral E).toEvents.contract measurableSet_Iic x
  have hFix : J a = a := boundedEnergy_mono
    (le_mul_of_one_le_left (Real.rpow_nonneg hl₀.le _) (by norm_num : (1 : ℝ) ≤ 3/2)) ha
  have hSize : L n ≤ L n^k := (pow_one _).symm.le.trans (pow_le_pow_right₀ hl hk)
  have hNorm : ‖T n‖ ≤ L n^(k*100) := by
    rw [hTn, pow_mul]
    exact hCost hD (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl₀.le hSize
      (by norm_num : (0 : ℝ) ≤ 201/200)) (by norm_num)) (i n) hRadius
  obtain ⟨hWindow, hSupport⟩ := hBand hD le_rfl (i n)
  have hInput : J ((I * T n * I) b) = (I * T n * I) b := by
    rw [hTn]
    exact hSupport (NewtonColourMask.one c) b hb
  obtain ⟨hDomain, hAction⟩ := hTranslate (v n)
  have hRef : J (T n (U n (v n).1)) = J (q n) := by
    rw [hTn]
    exact (broad_reference_output C w hD (i n) ⟨_, hDomain⟩ hWindow).trans (congrArg J hAction)
  have hMove : U n (s n • z n : CoreJ).1 = s n • q n := by
    change U n (s n • (z n).1) = _
    rw [map_smul]
  change ‖U n (v n).1 - (show completedHilbert.E from b)‖ ≤ _ at hbNear
  change ‖U n (s n • z n : CoreJ).1 - (show completedHilbert.E from a)‖ ≤ _ at haNear
  rw [hMove] at haNear
  have hOne (x : completedHilbert.E) : ‖I x‖ ≤ ‖x‖ := le_rfl
  have hZero (x : completedHilbert.E) : ‖I x - x‖ ≤ L n^(-(d : ℝ)) := by
    change ‖x - x‖ ≤ _
    rw [sub_self, norm_zero]
    exact Real.rpow_nonneg hl₀.le _
  have hError := broad_joint_norm_scaled J I I (T n) hJ hOne hOne (Commute.one_right J)
    hl hNorm hInput hFix hRef (hZero _) (hZero _) (hZero _) hbNear haNear (hZero _)
  have hSymmRate : ‖s n‖ ≤ ‖(L n : ℂ)‖ := by
    rw [show s n = (L n : ℂ)⁻¹^2 from rfl, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hl₀.le, inv_pow]
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hl)).trans hl
  change ‖s n • (U n).symm (T n (U n (v n).1)) - (s n • z n : CoreJ).1‖ ≤ _
  rw [← (U n).norm_map, map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply, hMove, ← smul_sub]
  calc
    _ ≤ ‖(L n : ℂ) • (T n (U n (v n).1) - q n)‖ := by
      rw [norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_right hSymmRate (norm_nonneg _)
    _ ≤ L n^3 * (8 * L n^(k*100) * L n^(-(d : ℝ))) := by
      simpa only [I, one_mul, mul_one] using hError
    _ ≤ _ := broad_joint_norm_rate hLarge hd

end QG.Scalar.Dynamics.Einstein
