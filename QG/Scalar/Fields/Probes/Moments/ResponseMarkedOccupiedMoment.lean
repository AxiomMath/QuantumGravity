import QG.Scalar.Fields.Probes.Moments.ResponseInitialSineMoment
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingRows

/-! The clipped response moment of the localized marked moving reserve. -/

noncomputable section
open Filter MeasureTheory Set QG.Recognition QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Spectral
open QG.Canonical.MovingProduct

namespace QG.Scalar.Fields

open QG.Scalar.Binding
open PrivateSchedule (Schedule digits)
open MovingFillingFamilies (ActiveCell midpoint_bounds)
open MovingCellApart (hardTuple fillingTuple)
open private travelTuple partitionRead from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachedSupport
open private whole_support from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMovingWhole
open private primary secondary primary_eq secondary_bounds from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private mid_pos from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private moving_scale_one moving_mid_bound clipped_leg_le fillingPrice fillingPrice_pos
  from QG.Scalar.Fields.Probes.Moments.ResponseMovingAttachedMoment
open private kappa_pos from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds
open private response_clipped_cut_wave from QG.Scalar.Fields.Probes.Moments.ResponseInitialSineMoment
open private scale_le_dyad from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option maxHeartbeats 2000000
set_option maxRecDepth 1300

private theorem clipped_fixes_of_wave {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {B : ℝ} {u : x.H.E}
    (hw : ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ,
      x.F.wave n u k σ ≠ 0 → responseMomentObservable.value n k ≤ B) :
    (responseMomentObservable.spectral S).P (Iic B) u = u := by
  apply S.ext
  intro n
  have hP := response_clipped_cut_wave S hF B n u
  have hW := hw n
  rw [hF] at hP hW
  filter_upwards [hP, hW] with k hk hwk
  change S.wave n ((responseMomentObservable.spectral S).P (Iic B) u) k =
    if responseMomentObservable.value n k ≤ B then S.wave n u k else 0 at hk
  rw [hk]
  split_ifs with h
  · rfl
  · exact (funext fun σ => not_ne_iff.mp fun hn => h (hwk σ hn)).symm

private def markedFillingPrice {b : Radius} (p : Body.Calibration b) : ℝ := fillingPrice p + 13

private def markedMomentPrice (c : Constants) {b : Radius} (p : Body.Calibration b) : ℝ :=
  8 * ((2 : ℝ) ^ (8 / 15 : ℝ) / c.length) + markedFillingPrice p / c.length ^ (23 / 15 : ℝ)

private theorem markedMomentPrice_nonneg (c : Constants) {b : Radius} (p : Body.Calibration b) :
    0 ≤ markedMomentPrice c p := by
  have hP := (fillingPrice_pos p).le
  have hL : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  unfold markedMomentPrice markedFillingPrice
  positivity

private theorem marked_filling_budget {c : Constants} {b : Radius} {p : Body.Calibration b}
    {a : Cell} (ha : 0 < a.scaleIndex) (hb : MovingFilling.Bands p a) {C τ : ℝ}
    {l : ℕ} {f : Shell l} {σ : Spins l} (h : PrivateMarkedShell.conclusions p c a C τ f σ) :
    (∀ j, frequency c (f j) ≤ a.scale ^ (-1 / 4 : ℝ)) ∧
      Body.energy c f ≤ markedFillingPrice p * a.scale ^ (5 / 3 : ℝ) := by
  have hs := moving_scale_one ha
  have hEdge : a.scale ^ (-2 / 5 : ℝ) ≤ a.scale ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  refine ⟨?_, ?_⟩
  · intro j
    rcases h.1.2.2.2.2.2.2.2 j with (hf | hp) | hs
    · exact hf.2
    · rw [primary_eq hb.scale] at hp
      exact hp.2.le.trans (hb.primaryFilling.le.trans hEdge)
    · have hz := Real.rpow_nonneg hb.scale.le (-3 / 4 : ℝ)
      have ht := (secondary_bounds.mp hs).2
      linarith only [ht, hb.secondPrimary, hb.primaryFilling, hEdge, hz]
  · have hκ := kappa_pos p true
    have ht := Real.rpow_le_rpow (div_nonneg (mid_pos a).le hκ.le)
      (div_le_div_of_nonneg_right (moving_mid_bound ha) hκ.le) (by norm_num : (0 : ℝ) ≤ 8 / 3)
    have hpow : a.scale ^ (8 / 3 : ℝ) / a.scale = a.scale ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_sub_one hb.scale.ne']
      norm_num
    have hR : MovingFilling.target p a ≤ fillingPrice p * a.scale ^ (5 / 3 : ℝ) := by
      unfold MovingFilling.target
      calc
        _ ≤ ((6 : ℝ) * a.scale / Body.kappa p true) ^ (8 / 3 : ℝ) / a.scale :=
          div_le_div_of_nonneg_right ht hb.scale.le
        _ = (6 / Body.kappa p true) ^ (8 / 3 : ℝ) * a.scale ^ (5 / 3 : ℝ) := by
          rw [show (6 : ℝ) * a.scale / Body.kappa p true = (6 / Body.kappa p true) * a.scale by ring,
            Real.mul_rpow (by positivity) hb.scale.le, mul_div_assoc, hpow]
        _ ≤ _ := by
          unfold fillingPrice
          gcongr
          linarith
    have hErr := (abs_le.mp h.2.1.1).2
    have hOne := Real.one_le_rpow hs (by norm_num : (0 : ℝ) ≤ 5 / 3)
    unfold markedFillingPrice
    rw [add_mul]
    linarith only [hErr, hR, hOne]

private theorem marked_active_moment {c : Constants} {x : Realized c} {b : Radius}
    {p : Body.Calibration b} {τ : ℝ} (S : Schedule x p τ) {m : ℕ} (hm : S.first ≤ m)
    (a : ActiveCell m) (v : MovingCellCoefficients.State a.val c S.first (digits S m)) (L : ℕ) :
    ∀ᵐ k : Shell L ∂volume, ∀ σ,
      x.F.wave L (PrivateMovingAttachment.attach S hm a v) k σ ≠ 0 →
        responseMomentObservable.value L k ≤ markedMomentPrice c p * a.val.scale ^ (23/15 : ℝ) := by
  filter_upwards [whole_support S hm a v (PrivateMovingAttachment.admissible S hm a v) L] with k hk σ hn
  obtain ⟨n, l, _, parts, hS, _⟩ := hk σ hn
  let A := a.val.scale
  have hm' : S.first ≤ a.val.scaleIndex := PrivateMovingCell.large S hm a
  have hi := S.large.trans hm'
  have ha : 0 < a.val.scaleIndex := by omega
  have hA : 1 ≤ A := moving_scale_one ha
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let t := travelTuple parts k
  let h := hardTuple parts k
  let f := fillingTuple parts k
  have ht : Body.energy c t ≤ 6 * A :=
    hS.enlarged.2.2.2.2.1.trans ((midpoint_bounds a.val).1.trans (moving_mid_bound ha))
  have hh : Body.energy c h ≤ 2 * A :=
    (MovingCellGeometry.hardTotal_relative hi hS.domain).2.le
  obtain ⟨i, hDigit⟩ := hS.digit
  have hMarked := (PrivateMovingCell.support S hm a hDigit).2
  obtain ⟨hfFreq, hf⟩ := marked_filling_budget ha (S.bands a.val hm') hMarked
  have hSplit : (∑ j, responseRemovalLeg (k j)) =
      (∑ j, responseRemovalLeg (t j)) + ((∑ j, responseRemovalLeg (h j)) + (∑ j, responseRemovalLeg (f j))) := by
    rw [← parts.sum_comp (fun j => responseRemovalLeg (k j)), Fintype.sum_sum_type, Fintype.sum_sum_type]
    rfl
  have hlength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  let U := (2 : ℝ) ^ (8 / 15 : ℝ) / c.length
  have hU : 0 ≤ U := by unfold U; positivity
  have hBound {s : ℕ} (w : Shell s) {B : ℝ} (hB : 0 ≤ B)
      (hw : ∀ j, min 2 ‖w j‖ ≤ B) :
      (∑ j, responseRemovalLeg (w j)) ≤ (B ^ (8 / 15 : ℝ) / c.length) * Body.energy c w := by
    rw [Body.energy, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => clipped_leg_le c _ hB (hw j)
  have hT := (hBound t (by norm_num) (fun j => min_le_left 2 ‖t j‖)).trans
    (mul_le_mul_of_nonneg_left ht hU)
  have hH := (hBound h (by norm_num) (fun j => min_le_left 2 ‖h j‖)).trans
    (mul_le_mul_of_nonneg_left hh hU)
  have hFreq (j : Fin l) : min 2 ‖f j‖ ≤ A ^ (-1 / 4 : ℝ) / c.length :=
    (min_le_right _ _).trans ((le_div_iff₀ hlength).mpr (by simpa only [frequency, mul_comm] using hfFreq j))
  let W := (A ^ (-1 / 4 : ℝ) / c.length) ^ (8 / 15 : ℝ) / c.length
  have hW : 0 ≤ W := by unfold W; positivity
  have hF := (hBound f (by positivity) hFreq).trans (mul_le_mul_of_nonneg_left hf hW)
  change (∑ j, responseRemovalLeg (k j)) ≤ _
  rw [hSplit]
  have hPrice : W * (markedFillingPrice p * A ^ (5 / 3 : ℝ)) =
      (markedFillingPrice p / c.length ^ (23 / 15 : ℝ)) * A ^ (23 / 15 : ℝ) := by
    unfold W
    rw [Real.div_rpow (Real.rpow_nonneg hA₀.le _) hlength.le, ← Real.rpow_mul hA₀.le]
    have hAeq : A ^ (-1 / 4 * (8 / 15) : ℝ) * A ^ (5 / 3 : ℝ) = A ^ (23 / 15 : ℝ) := by
      rw [← Real.rpow_add hA₀]; norm_num
    have hLeq : c.length ^ (8 / 15 : ℝ) * c.length = c.length ^ (23 / 15 : ℝ) := by
      calc
        _ = c.length ^ (8 / 15 : ℝ) * c.length ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hlength]; norm_num
    rw [← hAeq, ← hLeq]
    ring
  have hGrow : A ≤ A ^ (23 / 15 : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (1 : ℝ) ≤ 23/15)
  calc
    _ ≤ U * (6 * A) + (U * (2 * A) + W * (markedFillingPrice p * A ^ (5 / 3 : ℝ))) :=
      add_le_add hT (add_le_add hH hF)
    _ = (8 * U) * A + (markedFillingPrice p / c.length ^ (23 / 15 : ℝ)) * A ^ (23 / 15 : ℝ) := by
      rw [hPrice]; ring
    _ ≤ markedMomentPrice c p * A ^ (23 / 15 : ℝ) := by
      unfold markedMomentPrice
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hGrow (by positivity)) le_rfl

/-- On the actual marked moving attachment the two marker blocks and the
soft filling stay under the original clipped-moment price. -/
theorem response_marked_attachment_moment {c : Constants} {x : Realized c}
    (F : Sectors x.H) (hF : x.F = F.fock c.hbar) {b : Radius} {p : Body.Calibration b} {τ : ℝ}
    (S : Schedule x p τ) (a : Cell)
    (v : MovingCellCoefficients.State a c S.first (digits S a.scaleIndex)) :
    let u := PrivateMovingRows.attachment S a v
    let M := markedMomentPrice c p * 4 ^ (23/15 : ℝ) * r a.dyad ^ (23/15 : ℝ)
    (responseMomentObservable.spectral F).P (Iic M) u = u := by
  intro u M
  dsimp only [u, PrivateMovingRows.attachment]
  split
  · rename_i h
    change (responseMomentObservable.spectral F).P (Iic M)
      (PrivateMovingAttachment.attach S h.1 ⟨a, rfl, h.2⟩ v) = _
    apply clipped_fixes_of_wave F hF
    intro L
    filter_upwards [marked_active_moment S h.1 ⟨a, rfl, h.2⟩ v L] with k hk σ hn
    have hs : 0 ≤ a.scale := by change 0 ≤ (a.scaleIndex : ℝ)^4; positivity
    have hPrice := Real.rpow_le_rpow hs (scale_le_dyad (S.large.trans h.1))
      (by norm_num : (0 : ℝ) ≤ 23/15)
    rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) (zero_le_one.trans (r_one_le _))] at hPrice
    exact (hk σ hn).trans (by
      simpa only [M, mul_assoc] using mul_le_mul_of_nonneg_left hPrice (markedMomentPrice_nonneg c p))
  · exact map_zero ((responseMomentObservable.spectral F).P (Iic M))

end QG.Scalar.Fields
