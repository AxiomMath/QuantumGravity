import QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport
import QG.Scalar.Fields.Transfers.NewtonHardProjection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonSoftLegs
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma

/-! A common one-leg cutoff for all active dyads of the final conversion. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Fields
open Canonical.CellRegion (scale)
open private length_mul_mass from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSigma
open private newton_projection_compl from QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport
open private hard_projection_rate from QG.Scalar.Fields.Transfers.NewtonHardProjection
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private labelWeight_nonneg labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem soft_count_tail {H : Hilbert} {E : Spectrum H} {v y : H.E}
    (hy : Graph E.operator v y) : ‖v - E.P (Iio 1) v‖ ≤ ‖y‖ := by
  have hs : MeasurableSet (Iio (1:ℝ)) := measurableSet_Iio
  have hDom (x : ℝ) : ‖ind (Iio 1)ᶜ x‖ ≤ 1 * ‖freq x‖ := by
    by_cases hx : x < 1
    · simp [ind,hx]
    · have hx' := le_of_not_gt hx
      rw [show ind (Iio 1)ᶜ x = 1 by simp [ind, hx'], norm_one, one_mul, freq,
        Complex.norm_real, Real.norm_eq_abs]
      exact hx'.trans (le_abs_self x)
  obtain ⟨w,hw,hwN⟩ := graphOfDomination (indBB hs.compl).1 freqMeas hy
    zero_le_one (Eventually.of_forall hDom)
  have heq : w = E.P (Iio 1)ᶜ v := by
    rw [← boundedInd E hs.compl]
    exact graphUnique hw (graphBounded E (indBB hs.compl) v)
  rw [heq,one_mul] at hwN
  rwa [show v - E.P (Iio 1) v = E.P (Iio 1)ᶜ v from
    sub_eq_iff_eq_add.mpr ((newton_projection_compl E hs v).symm.trans (add_comm _ _))]

private theorem soft_count_cut {H : Hilbert} (c : Constants) (S : Sectors H)
    {L : ℝ} (hL : 1 ≤ L) {i : ℕ} (hi : L ≤ scale i) :
    let w := fun k : Space3 =>
      movingOrderedWait_hardWeight (c.hbar / c.mass) (scale i) (L⁻¹ • k)
    ∀ (hw : Measurable w) {v y : H.E},
      Graph (Spectrum.operator ((sharpAdditiveObservable w hw).spectral S)) v y →
        ∃ u, ‖S.scaling L v - u‖ ≤ ‖y‖ ∧ NewtonSoftLegs c (L^2) S u := by
  intro w hw v y hy
  have hL₀ := zero_lt_one.trans_le hL
  let W := sharpAdditiveObservable (fun k => w (L • k)) (hw.comp (by fun_prop))
  refine ⟨(W.spectral S).P (Iio 1) (S.scaling L v), ?_, ?_⟩
  · rw [newton_band_scaling S hw hL₀ measurableSet_Iio v, ← map_sub,
      LinearIsometryEquiv.norm_map]
    exact soft_count_tail hy
  have hScale : (scale i)^(-(1/3):ℝ) ≤ (L^2)^(-(1/8):ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos hL₀ hi (by norm_num : (-(1/3):ℝ) ≤ 0)).trans ?_
    rw [← Real.rpow_two, ← Real.rpow_mul hL₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hUnit : c.hbar / c.mass = c.length :=
    (div_eq_iff hMass.ne').mpr (length_mul_mass c).symm
  intro n
  filter_upwards [W.spectral_event S (Iio 1) measurableSet_Iio n (S.scaling L v)] with k hk hne j
  have hInside : W.value n k ∈ Iio 1 := by
    by_contra h
    exact hne (hk.trans (ite_eq_right h))
  change (∑ l, w (L • k l)) < 1 at hInside
  by_contra! h
  have hHard : (scale i)^(-(1/3):ℝ) ≤ c.hbar / c.mass * ‖k j‖ := by
    rw [hUnit]
    exact hScale.trans h
  have hOne : w (L • k j) = 1 := by
    have hm : k j ∈ {p | (scale i)^(-(1/3):ℝ) ≤ c.hbar / c.mass * ‖p‖} := hHard
    unfold w movingOrderedWait_hardWeight
    rw [inv_smul_smul₀ hL₀.ne', indicator_of_mem hm]
  have hNonnegative (l : Fin n) : 0 ≤ w (L • k l) :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  exact hInside.not_ge (hOne.symm.trans_le
    (Finset.single_le_sum (fun l _ => hNonnegative l) (Finset.mem_univ j)))

/-- A single dyad between L and 2L suffices. The closed high-leg
event on that dyad includes every frequency at or above (L²)^(-1/8).
The norm loss is uniform in the spectator occupation. -/
theorem newton_soft_leg_cut {c : Constants} {H : Hilbert} (S : Sectors H) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power 16) v z →
        let u := S.scaling L (S.displacement (L • f) v)
        ∃ y, ‖u-y‖ ≤ (L^5)⁻¹ * ‖z‖ ∧ NewtonSoftLegs c (L^2) S y := by
  obtain ⟨C,hC,shift⟩ := newton_hard_shift S c.quantum
  filter_upwards [eventually_ge_atTop (1:ℝ), newton_hard_label c zero_lt_two,
    hard_projection_rate hC.le (pow_nonneg c.quantum.le 16)] with L hL hard rate
  obtain ⟨n,hn,hLt⟩ := exists_nat_pow_near hL (by norm_num : (1:ℝ) < 2)
  have hi : scale (n+1) ≤ 2 * L := by
    unfold scale
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hn zero_le_two
  intro f hf hfW h₁₇ v z hz u
  let w := fun k : Space3 =>
    movingOrderedWait_hardWeight (c.hbar / c.mass) (scale (n+1)) (L⁻¹ • k)
  have hw : Measurable w := (movingOrderedWait_hardWeight_measurable _ _).comp (by fun_prop)
  have hL₀ := zero_lt_one.trans_le hL
  have hf' := line_valid hf L
  have hfW' (j : ℕ) : Amplitude (weightAmp (labelWeight j) (L • f)) := by
    rw [weightAmp_real_smul]
    exact line_valid (hfW j) L
  let N := normAmp (weightAmp (labelWeight 17) (L • f))
  have hN : N ≤ L * L^(1/4:ℝ) := by
    unfold N
    rw [weightAmp_real_smul, normAmp_real_smul _ (hfW 17), abs_of_pos hL₀]
    exact mul_le_mul_of_nonneg_left h₁₇ hL₀.le
  have hLabel : normAmp (L • f) ≤ N := by
    apply normAmp_le_of_component_le hf' (hfW' 17)
    intro k j
    change ‖(L • f) k j‖ ≤ ‖(labelWeight 17 k : ℂ) * (L • f) k j‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (labelWeight_nonneg 17 k)]
    exact le_mul_of_one_le_left (norm_nonneg _) (labelWeight_ge_one _ _)
  obtain ⟨hW,weights⟩ := hard (n+1) hi
  obtain ⟨hg,hg₁,hgf,hgN,hg₁N⟩ := weights hf' hfW'
  obtain ⟨y,hy,hyN⟩ := shift hw (by positivity : 0 ≤ (L^8)⁻¹) hW hf' (hfW' 1) hg hg₁ hgf hz
  obtain ⟨q,hq,hSoft⟩ := soft_count_cut c S hL (i := n+1) hLt.le hw hy
  refine ⟨q,hq.trans (hyN.trans ?_),hSoft⟩
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (rate N (Real.sqrt_nonneg _) hN)) (norm_nonneg _)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg₁N hC.le))
    (mul_le_mul hLabel hgN (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end QG.Scalar.Laboratory
