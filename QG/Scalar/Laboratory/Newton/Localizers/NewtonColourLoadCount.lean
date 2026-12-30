import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl
import QG.Scalar.Integration.Propagation.RegisteredQuietTail
import QG.Spectral.Continuous

/-! The number cutoff on the displaced load before the colour factors. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Spectral
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false

/-- The incident joint graph pays an inverse-eighth norm error above
the fourth-power number cutoff, uniformly for `d ≥ b * L`. -/
theorem newton_colour_load_count {c : Constants} {H : Hilbert} (S : Sectors H)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b * L ≤ d →
      ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 10) f) →
      normAmp (weightAmp (labelWeight 10) f) ≤ L ^ (1/4 : ℝ) →
      ∀ {v : H.E}, (S.jointEnergy c.hbar 1).graphBound 8 v (L ^ (1/4 : ℝ)) →
      let u := S.scaling L (S.displacement (L • f) v)
      ‖u - (S.fock c.hbar).number.P (Iic (d^4)) u‖ ≤ (L^8)⁻¹ := by
  obtain ⟨C, hC, hWeyl⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power S c.quantum 8
  let K := (4 * C)^8
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (K / b^32)]
    with L hL hLarge
  intro d hd f hf hfWeight hfNorm v hv u
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ := (mul_pos hb hL₀).trans_le hd
  let q := L ^ (1/4 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow hL (by norm_num)
  have hqFour : q^4 = L := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast hL₀.le]
    norm_num
  have hLabel : 1 + normAmp (weightAmp (labelWeight 10) (L • f)) ≤ 2 * q^5 := by
    rw [weightAmp_real_smul, normAmp_real_smul _ hfWeight, abs_of_pos hL₀]
    have hLq : L * q = q^5 := by rw [← hqFour]; ring
    calc
      _ ≤ 1 + L * q := add_le_add le_rfl (mul_le_mul_of_nonneg_left hfNorm hL₀.le)
      _ ≤ _ := by rw [hLq, two_mul]; exact add_le_add (one_le_pow₀ hq) le_rfl
  have hgWeight : Amplitude (weightAmp (labelWeight 10) (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid hfWeight L
  obtain ⟨y, hy, hyNorm⟩ := hv
  obtain ⟨z, hz, hzNorm⟩ := hWeyl (line_valid hf L) hgWeight hy
  have hBase : C * (1 + normAmp (weightAmp (labelWeight 10) (L • f)))^2 ≤
      C * (2 * q^5)^2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hLabel 2) hC.le
  have hZ : ‖z‖ ≤ K * L^21 := hzNorm.trans (calc
    _ ≤ (C * (2 * q^5)^2)^8 * q :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hBase 8) hyNorm (norm_nonneg _) (by positivity)
    _ = K * q^81 := by dsimp only [K]; ring
    _ ≤ K * q^84 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by positivity)
    _ = K * L^21 := by rw [← hqFour]; ring)
  let N := (S.fock c.hbar).number
  let w := S.displacement (L • f) v
  obtain ⟨n, hn, hnNorm⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum (by norm_num) hz).1
  have hCut : N.P (Iic (d^4)) u = S.scaling L (N.P (Iic (d^4)) w) :=
    QG.Scalar.Integration.fock_number_scaling (S.fock c.hbar) hL₀ measurableSet_Iic w
  change ‖S.scaling L w - N.P (Iic (d^4)) u‖ ≤ _
  rw [hCut, ← map_sub, LinearIsometryEquiv.norm_map]
  have hDiff : w - N.P (Iic (d^4)) w = N.P (Ioi (d^4)) w := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm, ← compl_Iic, ← boundedInd N measurableSet_Iic,
      ← boundedInd N measurableSet_Iic.compl, ← boundedAdd N (indBB measurableSet_Iic)
        (indBB measurableSet_Iic.compl)]
    rw [show ind (Iic (d^4)) + ind (Iic (d^4))ᶜ = 1 from
      (Iic (d^4)).indicator_self_add_compl _, boundedOne]
  have hNested : N.P (Ioi (d^4)) w = N.P (Ioi (d^4)) (N.P (Ici (d^4)) w) := by
    have hInter := N.inter (Ioi (d^4)) (Ici (d^4)) measurableSet_Ioi measurableSet_Ici
    rw [inter_eq_left.mpr Ioi_subset_Ici_self] at hInter
    exact DFunLike.congr_fun hInter w
  have hCoeff : K ≤ b^32 * L^3 := calc
    K ≤ b^32 * L := by
      rw [mul_comm]
      exact (div_le_iff₀ (pow_pos hb 32)).mp hLarge
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) (by positivity)
  have hBudget : ‖n‖ * L^8 ≤ (d^4)^8 := calc
    _ ≤ (K * L^21) * L^8 :=
      mul_le_mul_of_nonneg_right (hnNorm.trans hZ) (by positivity)
    _ ≤ (b^32 * L^3 * L^21) * L^8 := by gcongr
    _ = (b * L)^32 := by ring
    _ ≤ (d^4)^8 := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by positivity) hd 32
  calc
    ‖w - N.P (Iic (d^4)) w‖ = ‖N.P (Ioi (d^4)) (N.P (Ici (d^4)) w)‖ := by
      rw [hDiff, hNested]
    _ ≤ ‖N.P (Ici (d^4)) w‖ := (fromSpectral N).toEvents.contract measurableSet_Ioi _
    _ ≤ ((d^4)^8)⁻¹ * ‖n‖ := QG.Scalar.Integration.RegisteredQuiet.ordinary_tail N (m := 8) (by positivity) hn
    _ = ‖n‖ / (d^4)^8 := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ 1 / L^8 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by simpa only [one_mul] using hBudget)
    _ = (L^8)⁻¹ := one_div _

end QG.Scalar.Laboratory
