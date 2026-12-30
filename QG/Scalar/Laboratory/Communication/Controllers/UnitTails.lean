import QG.Scalar.Laboratory.Communication.Controllers.FrameCuts
import QG.Scalar.Laboratory.Communication.Offers.ScaledStockCap
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals
import QG.Scalar.Integration.Propagation.RegisteredQuietTail
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling
import QG.Scalar.BlackHoles.Binding.Receipts.ReservedMoment

/-! The two low exits on an arbitrary centred column. Both are paid
by a single graph at the original scale before Fock dilation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson
open private moment_compl from QG.Scalar.BlackHoles.Binding.Receipts.ReservedMoment

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {j m : ℕ}

private theorem cut_tail {H : Hilbert} (A : Spectrum H) {v : H.E} {C s t : ℝ}
    (hs : 0 < s) (ht : s ≤ t) (hg : A.graphBound m v C) :
    ‖v - A.P (Iic t) v‖ ≤ (s^m)⁻¹ * C := by
  obtain ⟨y, hy, hC⟩ := hg
  have h := QG.Scalar.Integration.RegisteredQuiet.ordinary_tail A hs hy
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left hC (by positivity)))
  rw [← eq_sub_of_add_eq' (moment_compl A t v)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  let := A.finite v
  rw [← A.mass _ _ measurableSet_Ioi, ← A.mass _ _ measurableSet_Ici]
  exact measureReal_mono (fun _ he => ht.trans (le_of_lt he))

/-- The square graph bound uses the undilated joint energy at shift one.
The weights need only dominate pointwise. -/
def UnitGraph (S : Sectors x.H) (j m : ℕ) (u : ℕ → Forty → x.H.E) (C : ℝ≥0∞) : Prop :=
  ∃ g : ℕ → Forty → ℝ,
    (∀ i, ∀ᵐ X ∂volume, (S.jointEnergy c.hbar 1).graphBound m
      ((S.scaling (physicalS j)).symm (u i X)) (g i X)) ∧
    (∑' i, ∫⁻ X, ENNReal.ofReal (g i X ^ 2)) ≤ C

private theorem scaled_tails (hF : x.F = S.fock c.hbar)
    (hj : 1 ≤ (j : ℝ)) (hE : (j : ℝ) ≤ c.mass / 2 * physicalS j) {v : x.H.E} {C : ℝ}
    (hv : (S.jointEnergy c.hbar 1).graphBound m ((S.scaling (physicalS j)).symm v) C) :
    ‖v - x.F.energy.P (Iic (c.mass/2)) v‖ ≤ ((j : ℝ)^m)⁻¹ * C ∧
      ‖v - x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) v‖ ≤ ((j : ℝ)^m)⁻¹ * C := by
  have hp : 0 < (j : ℝ) := zero_lt_one.trans_le hj
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  let w := (S.scaling (physicalS j)).symm v
  obtain ⟨y, hy, hC⟩ := hv
  have hm : x.F.number.graphBound m w ‖y‖ ∧ x.F.energy.graphBound m w ‖y‖ := by
    rw [hF]
    exact QG.Scalar.Integration.JointOrders.marginals c.quantum (Nat.cast_nonneg m) hy
  have he : S.scaling (physicalS j) w = v := LinearIsometryEquiv.apply_symm_apply _ _
  have hN : (j : ℝ) ≤ ((j^2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact le_self_pow₀ hj (by decide)
  have hMax := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ ((j : ℝ)^m)⁻¹)
  have hEnergy := ScaledStockCap.energyCutoff_scaling S hF hS (c.mass/2 * physicalS j) w
  rw [mul_div_cancel_right₀ _ hS.ne', he] at hEnergy
  have hCount : x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) (S.scaling (physicalS j) w) =
      S.scaling (physicalS j) (x.F.number.P (Iic ((j^2 : ℕ) : ℝ)) w) := by
    rw [hF]
    exact QG.Scalar.Integration.fock_number_scaling (S.fock c.hbar) hS measurableSet_Iic w
  rw [he] at hCount
  constructor
  · rw [hEnergy, ← he, ← map_sub, LinearIsometryEquiv.norm_map]
    exact (cut_tail _ hp hE hm.2).trans hMax
  · rw [hCount, ← he, ← map_sub, LinearIsometryEquiv.norm_map]
    exact (cut_tail _ hp hN hm.1).trans hMax

theorem UnitGraph.omitted {u : ℕ → Forty → x.H.E} {C : ℝ≥0∞}
    (h : UnitGraph S j m u C) (hF : x.F = S.fock c.hbar)
    (hj : 1 ≤ (j : ℝ)) (hE : (j : ℝ) ≤ c.mass / 2 * physicalS j) :
    omittedMass (x.F.energy.P (Iic (c.mass/2))) u ≤ ENNReal.ofReal (((j : ℝ)^m)⁻¹ ^ 2) * C ∧
    omittedMass (x.F.number.P (Iic ((j^2 : ℕ) : ℝ))) u ≤ ENNReal.ofReal (((j : ℝ)^m)⁻¹ ^ 2) * C := by
  obtain ⟨g, hg, hC⟩ := h
  have both (i : ℕ) := (hg i).mono fun _ hX => scaled_tails hF hj hE hX
  have bound (Q : Op x.H)
      (hQ : ∀ i, ∀ᵐ X ∂volume, ‖u i X - Q (u i X)‖ ≤ ((j : ℝ)^m)⁻¹ * g i X) :
      omittedMass Q u ≤ ENNReal.ofReal (((j : ℝ)^m)⁻¹ ^ 2) * C := by
    refine le_trans ?_ (mul_le_mul_right hC _)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((hQ i).mono fun X hX => ?_)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hX 2)
  exact ⟨bound _ (fun i => (both i).mono fun _ hX => hX.1),
    bound _ (fun i => (both i).mono fun _ hX => hX.2)⟩

end QG.Scalar.Measurements.Laboratory
