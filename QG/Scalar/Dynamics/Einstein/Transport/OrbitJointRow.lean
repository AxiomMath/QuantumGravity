import QG.Scalar.Dynamics.Einstein.Transport.OrbitJointCount
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabCut
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMaskedRow

/-! Approximation of the masked raw comparison row on a bounded orbit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral Radiation
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private broad_masked_row_budget from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadMaskedRow

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}

/-- The retained masked row approximates the raw generator to inverse
power `k` on every joint column in the laboratory frame. -/
theorem orbit_masked_row (Y : NewtonRows Z visible Ec δ a)
    {L : ℕ → ℝ} {y : ℕ → Amp}
    {v : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (hv : Einstein.JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    {k : ℕ} (hk : 10 ≤ k) :
    ∀ᶠ n in atTop, ∀ j b, ∃ I : Finset ℕ,
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b j i ∧ r (Z.window.d+i) ≤ (L n^k)^32) ∧
      ∀ (G : BroadRawGroup Y true b j) (x : completedHilbert.E),
        let u : completedHilbert.E :=
          pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
        Graph G.generator.operator u x →
          ‖x - broadNewtonSum Y (2*(L n)^(201/200 : ℝ)) j true I u‖ ≤ (L n^k)⁻¹ := by
  let l (n : ℕ) := L n^k
  let p : ℝ := 120*(k : ℝ)+1
  have hp : 0 < p := by dsimp only [p]; positivity
  have hTop : Tendsto l atTop atTop := (tendsto_pow_atTop (by omega : k ≠ 0)).comp hL
  have hTen : ∀ᶠ n in atTop, L n^10 ≤ l n :=
    (hL.eventually_ge_atTop 1).mono fun n hn => pow_le_pow_right₀ hn hk
  have hCut := OrbitLabels.cut completedSectors rfl hL hy (broad_joint_inputs c hL hv) p hp
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (2*Z.window.C₁),
    hTop.eventually_ge_atTop 16, hTen, hCut, OrbitLabels.frame_count c hL hv hy,
    OrbitLabels.frame_tail c hL hv hy hTen, hTop.eventually (broad_masked_cut Y),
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
  let F := broadNewtonSum Y (2*E) j true I
  let m : ℕ := ⌈(l n)^4⌉₊
  let M : Op completedHilbert := (base c).F.number.P (Iic (m : ℝ))
  have hF : ‖F‖ ≤ (l n)^101 := hWide (mul_nonneg (by norm_num) hE₀)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLn₀.le hLl (by norm_num)) (by norm_num))
    j true I (fun i hi => ((hI i).mp hi).2)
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

end QG.Scalar.Dynamics.Einstein
