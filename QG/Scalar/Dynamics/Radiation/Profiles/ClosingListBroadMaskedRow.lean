import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMaskedCut
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointFrameTail
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergy
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadWindowNorm

/-! The raw row on a displaced and dilated joint column. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem broad_masked_row_budget {l : ℝ} (hl : 16 ≤ l) :
    let m : ℕ := ⌈l^4⌉₊
    8 * (m : ℝ)⁻¹ * l^2 + ((m : ℝ)+1) * (l^120)⁻¹ +
      (l^8)⁻¹ * l + l^101 * ((l^120)⁻¹ + (l^120)⁻¹) ≤ l⁻¹ := by
  intro m
  have hOne : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 16).trans hl
  have hPos := zero_lt_one.trans_le hOne
  have hPow {p q : ℕ} (hpq : p+2 ≤ q) : l^p * (l^q)⁻¹ ≤ (l^2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div]
    apply (div_le_div_iff₀ (pow_pos hPos _) (pow_pos hPos _)).mpr
    simpa only [← pow_add, one_mul] using pow_le_pow_right₀ hOne hpq
  have hLow : l^4 ≤ (m : ℝ) := Nat.le_ceil _
  have hHigh : (m : ℝ) < l^4 + 1 := Nat.ceil_lt_add_one (pow_nonneg hPos.le _)
  have hM : (m : ℝ)+1 ≤ 3*l^4 := by
    linarith only [hHigh, one_le_pow₀ hOne (n := 4)]
  have hFirst : 8 * (m : ℝ)⁻¹ * l^2 ≤ 8 * (l^2)⁻¹ := calc
    _ = 8 * (l^2 * (m : ℝ)⁻¹) := by ring
    _ ≤ 8 * (l^2 * (l^4)⁻¹) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hPos _) hLow) (pow_nonneg hPos.le _))
      (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPow (by decide : (2+2 : ℕ) ≤ 4)) (by norm_num)
  have hSecond : ((m : ℝ)+1) * (l^120)⁻¹ ≤ 3 * (l^2)⁻¹ := calc
    _ ≤ (3*l^4) * (l^120)⁻¹ := mul_le_mul_of_nonneg_right hM (by positivity)
    _ = 3 * (l^4 * (l^120)⁻¹) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPow (by decide : (4+2 : ℕ) ≤ 120)) (by norm_num)
  have hThird : (l^8)⁻¹ * l ≤ (l^2)⁻¹ := by
    simpa only [pow_one, mul_comm] using hPow (by decide : (1+2 : ℕ) ≤ 8)
  have hFourth : l^101 * ((l^120)⁻¹ + (l^120)⁻¹) ≤ 2 * (l^2)⁻¹ := calc
    _ = 2 * (l^101 * (l^120)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hPow (by decide : (101+2 : ℕ) ≤ 120)) (by norm_num)
  calc
    _ ≤ 8 * (l^2)⁻¹ + 3 * (l^2)⁻¹ + (l^2)⁻¹ + 2 * (l^2)⁻¹ :=
      add_le_add (add_le_add (add_le_add hFirst hSecond) hThird) hFourth
    _ = 14 * (l^2)⁻¹ := by ring
    _ ≤ l * (l^2)⁻¹ := mul_le_mul_of_nonneg_right ((by norm_num : (14 : ℝ) ≤ 16).trans hl)
      (inv_nonneg.mpr (pow_nonneg hPos.le _))
    _ = l⁻¹ := by rw [pow_two, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hPos.ne', one_mul]

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

/-- The retained raw row approximates the raw generator to inverse
power `k` on every joint column in the laboratory frame. -/
theorem broad_either_row (Y : NewtonRows Z visible Ec δ a) (masked : Bool)
    {L : ℕ → ℝ} {y : ℕ → Amp}
    {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {k : ℕ} (hk : 10 ≤ k) :
    ∀ᶠ n in atTop, ∀ j b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ (L n^k)^32) ∧
      ∀ (G : BroadRawGroup Y masked b j) (x : completedHilbert.E),
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
        Graph G.generator.operator u x →
          ‖x - broadNewtonSum Y (2*(L n)^(201/200 : ℝ)) j masked I u‖ ≤ (L n^k)⁻¹ := by
  let l (n : ℕ) := L n^k
  let p : ℝ := 120*(k : ℝ)+1
  have hp : 0 < p := by dsimp only [p]; positivity
  have hTop : Tendsto l atTop atTop := (tendsto_pow_atTop (by omega : k ≠ 0)).comp hL
  have hTen : ∀ᶠ n in atTop, L n^10 ≤ l n :=
    (hL.eventually_ge_atTop 1).mono fun n hn => pow_le_pow_right₀ hn hk
  have hCut := (broad_joint_inputs c hL hv).cut completedSectors rfl hL hy.centre p hp
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (2*Z.window.C₁),
    hTop.eventually_ge_atTop 16, hTen, hCut, broad_joint_frame_count c hL hv hy,
    broad_joint_frame_tail c hL hv hy hTen, hTop.eventually (broad_either_cut Y masked),
    hTop.eventually (broad_newton_wide Y)]
    with n hLn hC hLarge hTen hCut hCount hTail hFinite hWide
  let E := (L n)^(201/200 : ℝ)
  have hLn₀ := zero_lt_one.trans_le hLn
  have hE₀ : 0 ≤ E := Real.rpow_nonneg hLn₀.le _
  have hE : L n ≤ E := by
    simpa only [E, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hLn (by norm_num : (1 : ℝ) ≤ 201/200)
  have hLl : L n ≤ l n := by
    simpa only [pow_one] using (pow_le_pow_right₀ hLn (show 1 ≤ k by omega))
  have hl₀ : 0 ≤ l n := hLn₀.le.trans hLl
  intro j b
  obtain ⟨I, hI, hRow⟩ := hFinite j b
  refine ⟨I, hI, ?_⟩
  intro G x u hx
  obtain ⟨z, hz, hzNorm⟩ := hCount
  obtain ⟨w, hw, hwNorm, _, hwEnergy⟩ := hCut
  change completedHilbert.E at z w
  let F := broadNewtonSum Y (2*E) j masked I
  let m : ℕ := ⌈(l n)^4⌉₊
  let M : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
  have hF : ‖F‖ ≤ (l n)^101 := hWide (mul_nonneg (by norm_num) hE₀)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLn₀.le hLl (by norm_num)) (by norm_num))
    j masked I (fun i hi => ((hI i).mp hi).2)
  have hRate : L n^(-p) * L n = ((l n)^120)⁻¹ := by
    calc
      _ = L n ^ (-p+1) := by rw [Real.rpow_add hLn₀, Real.rpow_one]
      _ = _ := by
        rw [show -p+1 = -(↑(k*120) : ℝ) by dsimp only [p]; push_cast; ring,
          Real.rpow_neg hLn₀.le, Real.rpow_natCast, pow_mul]
  have hDist : ‖u-w‖ ≤ ((l n)^120)⁻¹ := hw.trans_eq hRate
  have hZ : ‖z‖ ≤ (l n)^2 := calc
    _ ≤ L n^16 := hzNorm
    _ ≤ (L n^10)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hLn (by decide)
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hLn₀.le _) hTen _
  have hBudget := hRow (hC.trans hE) hE₀ G hx hz w hwEnergy
  have hTail' : ‖M u-u‖ ≤ ((l n)^120)⁻¹ := hTail
  change ‖x - F u‖ ≤ (l n)⁻¹
  calc
    _ ≤ 8 * (m : ℝ)⁻¹ * ‖z‖ + ((m : ℝ)+1) * ‖u-w‖ +
        ((l n)^8)⁻¹ * ‖w‖ + ‖F‖ * (‖w-u‖ + ‖M u-u‖) := hBudget
    _ ≤ 8 * (m : ℝ)⁻¹ * (l n)^2 + ((m : ℝ)+1) * ((l n)^120)⁻¹ +
        ((l n)^8)⁻¹ * l n + (l n)^101 * (((l n)^120)⁻¹ + ((l n)^120)⁻¹) := by
      have hDist' : ‖w-u‖ ≤ ((l n)^120)⁻¹ := by rwa [norm_sub_rev]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hZ (by positivity))
        (mul_le_mul_of_nonneg_left hDist (by positivity)))
        (mul_le_mul_of_nonneg_left (hwNorm.trans hLl) (inv_nonneg.mpr (pow_nonneg hl₀ _))))
        (mul_le_mul hF (add_le_add hDist' hTail') (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (pow_nonneg hl₀ _))
    _ ≤ _ := broad_masked_row_budget hLarge

/-- The retained approximation for the masked raw row. -/
theorem broad_masked_row (Y : NewtonRows Z visible Ec δ a) {L : ℕ → ℝ} {y : ℕ → Amp}
    {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {k : ℕ} (hk : 10 ≤ k) :
    ∀ᶠ n in atTop, ∀ j b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ (L n^k)^32) ∧
      ∀ (G : BroadRawGroup Y true b j) (x : completedHilbert.E),
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
        Graph G.generator.operator u x →
          ‖x - broadNewtonSum Y (2*(L n)^(201/200 : ℝ)) j true I u‖ ≤ (L n^k)⁻¹ := broad_either_row Y true hL hy hv hk

end QG.Scalar.Dynamics.Radiation
