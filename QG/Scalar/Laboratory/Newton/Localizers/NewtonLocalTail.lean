import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl
import QG.Scalar.Integration.Propagation.RegisteredQuietTail
import QG.Scalar.Integration.Propagation.RegisteredTripleDilation
import QG.Scalar.Scattering.RadialRegistration

/-! Dyadic number cutoffs after a uniform order-eight number-graph bound. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- One large-scale threshold works for all incident loads, all unitaries with
the prescribed number-graph bound, and all doublings of the fourth-power cutoff
at scales `d ≥ b * L`. -/
theorem newton_local_tail (c : Constants) {K : ℝ} (hK : 0 < K) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, b * L ≤ d → ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {v : completedHilbert.E},
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
        let N : Spectrum completedHilbert := (base c).F.number
        ∀ W : Unitary completedHilbert completedHilbert,
          (∀ {u z}, Graph (N.power 8) u z → N.graphBound 8 (W u) (K * ‖z‖)) →
          let u := W (completedSectors.scaling L (completedSectors.displacement (L • f) v))
          ∀ k : ℕ, ‖u - N.P (Iic ((2^k * ⌈d^4⌉₊ : ℕ) : ℝ)) u‖ ≤
            (L^8)⁻¹ * (1/4 : ℝ)^k := by
  obtain ⟨C, hC, hWeyl⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeyl_power completedSectors c.quantum 8
  let D := (4 * C)^8
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (K * D / b^32)]
    with L hL hLarge
  intro d hd f hf hfWeights hfNorm v hv N W hW u k
  have hLPos := zero_lt_one.trans_le hL
  let q := L ^ (1/4 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow hL (by norm_num)
  have hqFour : q^4 = L := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast hLPos.le]
    norm_num
  have hWeight : normAmp (weightAmp (labelWeight 10) f) ≤ q := by
    have h := (weightAmp_budget hf (LabelBounds.measurable_labelWeight 10)
      (hfWeights 17) zero_le_one fun x => by
        rw [abs_of_nonneg (labelWeight_nonneg 10 x), abs_of_nonneg (labelWeight_nonneg 17 x),
          one_mul]
        exact labelWeight_mono (by decide : 10 ≤ 17) x).2
    exact (by simpa only [one_mul] using h : _ ≤ _).trans hfNorm
  have hLabel : 1 + normAmp (weightAmp (labelWeight 10) (L • f)) ≤ 2 * q^5 := by
    rw [weightAmp_real_smul, normAmp_real_smul _ (hfWeights 10), abs_of_pos hLPos]
    have hLq : L * q = q^5 := by rw [← hqFour]; ring
    calc
      _ ≤ 1 + L * q := add_le_add le_rfl (mul_le_mul_of_nonneg_left hWeight hLPos.le)
      _ ≤ _ := by rw [hLq, two_mul]; exact add_le_add (one_le_pow₀ hq) le_rfl
  have hAmp : Amplitude (weightAmp (labelWeight 10) (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hfWeights 10) L
  obtain ⟨y₁₆, hy₁₆, hy₁₆Norm⟩ := hv
  obtain ⟨y, hy, hyNorm⟩ := powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
    (by norm_num : (8 : ℝ) ≤ 16) hy₁₆
  obtain ⟨z, hz, hzNorm⟩ := hWeyl (line_valid hf L) hAmp hy
  have hBase : C * (1 + normAmp (weightAmp (labelWeight 10) (L • f)))^2 ≤
      C * (2 * q^5)^2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _)) hLabel 2) hC.le
  have hZ : ‖z‖ ≤ D * L^21 := hzNorm.trans (calc
    _ ≤ (C * (2 * q^5)^2)^8 * q := mul_le_mul
      (pow_le_pow_left₀ (by positivity) hBase 8) (hyNorm.trans hy₁₆Norm)
      (norm_nonneg _) (by positivity)
    _ = D * q^81 := by dsimp only [D]; ring
    _ ≤ D * q^84 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by positivity)
    _ = D * L^21 := by rw [← hqFour]; ring)
  obtain ⟨n, hn, hnNorm⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum (by norm_num) hz).1
  have hScaled : Graph (N.power 8)
      (completedSectors.scaling L (completedSectors.displacement (L • f) v))
      (completedSectors.scaling L n) :=
    QG.Scalar.Integration.RegisteredQuiet.triple_scaled_number c completedSectors hLPos 8 hn
  obtain ⟨a, ha, haNorm⟩ := hW hScaled
  have hCoeff : K * D ≤ b^32 * L^3 := calc
    _ ≤ b^32 * L := by
      rw [mul_comm (b^32) L]
      exact (div_le_iff₀ (pow_pos hb 32)).mp hLarge
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide)) (by positivity)
  have hA : ‖a‖ ≤ b^32 * L^24 := calc
    _ ≤ K * ‖n‖ := by simpa only [LinearIsometryEquiv.norm_map] using haNorm
    _ ≤ K * (D * L^21) := mul_le_mul_of_nonneg_left (hnNorm.trans hZ) hK.le
    _ = (K * D) * L^21 := by rw [mul_assoc]
    _ ≤ (b^32 * L^3) * L^21 := mul_le_mul_of_nonneg_right hCoeff (by positivity)
    _ = b^32 * L^24 := by ring
  let t := ((2^k * ⌈d^4⌉₊ : ℕ) : ℝ)
  have hThreshold : (2 : ℝ)^k * (b * L)^4 ≤ t := calc
    _ ≤ (2 : ℝ)^k * d^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 4) (by positivity)
    _ ≤ t := by
      dsimp only [t]
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have ht : 0 < t := (by positivity : 0 < (2 : ℝ)^k * (b * L)^4).trans_le hThreshold
  have hDyadic : (4 : ℝ)^k ≤ ((2 : ℝ)^k)^8 := calc
    _ = ((2 : ℝ)^k)^2 := by rw [pow_right_comm]; norm_num
    _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide)
  have hBudget : ‖a‖ * (L^8 * (4 : ℝ)^k) ≤ t^8 := calc
    _ ≤ b^32 * L^24 * (L^8 * (4 : ℝ)^k) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ b^32 * L^24 * (L^8 * ((2 : ℝ)^k)^8) := by gcongr
    _ = ((2 : ℝ)^k * (b * L)^4)^8 := by rw [mul_pow]; ring
    _ ≤ t^8 := pow_le_pow_left₀ (by positivity) hThreshold 8
  have hDiff : u - N.P (Iic t) u = N.P (Ioi t) u := by
    rw [← compl_Iic, sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl N measurableSet_Iic u).symm
  have hNested : N.P (Ioi t) u = N.P (Ioi t) (N.P (Ici t) u) := by
    have hInter := N.inter (Ioi t) (Ici t) measurableSet_Ioi measurableSet_Ici
    rw [inter_eq_left.mpr Ioi_subset_Ici_self] at hInter
    exact DFunLike.congr_fun hInter u
  calc
    ‖u - N.P (Iic t) u‖ = ‖N.P (Ioi t) (N.P (Ici t) u)‖ := by rw [hDiff, hNested]
    _ ≤ ‖N.P (Ici t) u‖ := (fromSpectral N).toEvents.contract measurableSet_Ioi _
    _ ≤ (t^8)⁻¹ * ‖a‖ := QG.Scalar.Integration.RegisteredQuiet.ordinary_tail N (m := 8) ht ha
    _ = ‖a‖ / t^8 := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ 1 / (L^8 * (4 : ℝ)^k) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (by simpa only [one_mul] using hBudget)
    _ = (L^8)⁻¹ * (1/4 : ℝ)^k := by rw [one_div, mul_inv, ← inv_pow (4 : ℝ) k, one_div]

end QG.Scalar.Laboratory
