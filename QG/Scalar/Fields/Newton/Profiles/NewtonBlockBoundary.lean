import QG.Scalar.Fields.Newton.Profiles.NewtonBlockTails
import QG.Scalar.Fields.Newton.Profiles.NewtonBlockCommute
import QG.Scalar.Fields.Newton.Profiles.NewtonBlockEdge

/-! The applied commutator and both form bounds at the first rounded decision. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering QG.Spectral
open private coarseTrialEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private boundedEnergy_cut_commutes from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails
open private event_projection coarse_energy_partition lower_middle lower_middle_disjoint
  lower_upper_disjoint middle_upper_disjoint from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarsePartition
open private energyCut_commutes_spatial coarseTrialEnergy_commutes_of_events
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointCommutation

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem block_boundary_rate (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, 66*b*(b^(m+2))⁻¹ + 2 * Real.exp (-b) ≤ (b^m)⁻¹ := by
  filter_upwards [eventually_ge_atTop (132:ℝ),
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).eventually_le_const
      (show 0 < (1/4:ℝ) by norm_num)] with b hb h
  have hb' : 0 < b := by linarith
  have h₁ : 66 / b ≤ 1 / 2 := by rw [div_le_iff₀ hb']; linarith
  have h₂ : b ^ m * Real.exp (-b) ≤ 1/4 := h
  rw [← one_div (b^m), le_div_iff₀ (by positivity)]
  rw [add_mul, show 66*b*(b^(m+2))⁻¹*b^m = 66/b by rw [pow_add]; field_simp]
  linarith only [h₁,h₂]

/-- A single threshold before the choice of either trial coefficient.
The form estimates hold on the full compression window. The commutator
acts on the whole free domain, with no upper support condition. -/
theorem newton_block_boundary {c : Constants} (x : Realized c) {C : ℕ → Op x.H}
    {a ζ : ℝ} (D : TrialShellBounds x.F.energy C a ζ)
    (hSpatial : ∀ j B, MeasurableSet B → Commute (C j) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hζ : ζ ≤ 1/200) {K : ℝ} (hK : 0 < K)
    (hTransfer : ∀ j, TrialTransferUp x.F.energy (C j) (K * Real.sqrt ((2:ℝ)^j)))
    (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ (hb : 0 < b) (s : ℝ),
      ‖(s : ℂ) • (D.compression (32*b) * D.compression (32*b))‖ ≤ Real.exp (-b) →
      let R := coarseRoundedTrialCut x hb (D.compression_selfAdjoint (32*b)) s
      Real.exp (-b) ≤ (b^m)⁻¹ ∧
      ∀ {v w : x.H.E}, Graph D.operator v w →
        (∃ z, Graph D.operator (R v) z ∧ ‖z - R w‖ ≤ (b^m)⁻¹ * ‖v‖) ∧
        (x.F.energy.P (Iic (32*b)) v = v →
          (R v = v → (⟪v,w⟫_ℂ).re ≤ (b + (b^m)⁻¹) * ‖v‖^2) ∧
          (R v = 0 → coarseSpatialCut x b v = v →
            (b - (b^m)⁻¹) * ‖v‖^2 ≤ (⟪v,w⟫_ℂ).re)) := by
  filter_upwards [newton_block_tails x D hζ hK hTransfer (m+2), block_boundary_rate m]
    with b hTails hRate hb s hε R
  let B := D.compression (32*b)
  let T := coarseTrialEnergy x b B s
  let hC := D.compression_selfAdjoint (32*b)
  let hT := coarseTrialEnergy_selfAdjoint x hb hC s
  let P := coarseTrialJointCut x hb hC s
  let X := coarseSpatialCut x b
  let U := {p : Space3 | ‖p‖ < b}
  have hU : MeasurableSet U := measurableSet_lt measurable_id.norm measurable_const
  have hFree (V : Set ℝ) (hV : MeasurableSet V) : Commute X (x.F.energy.P V) :=
    (energyCut_commutes_spatial x hV hU).symm
  have hB : Commute B X := D.compression_commutes _ (hFree _ measurableSet_Iic).symm
    (fun j => hSpatial j U hU)
  obtain ⟨hN,hR,hNear⟩ := hTails hb s hB hε
  have hP := coarseTrialJointCut_projection x hb hC s hB
  have hTP : Commute T P :=
    (boundedEnergy_cut_commutes T hT measurableSet_Iio).mul_right
      (coarseTrialEnergy_commutes_of_events x hb B X s hB hFree)
  have hCut : x.F.energy.P (Iic (2*b)) * R = R := by
    have hBand : x.F.energy.P (Iio (2*b)) * R = R := by
      rw [← lower_middle x.F.energy hb]
      exact (coarseTrialCut_localization (event_projection x.F.energy measurableSet_Iio)
        (event_projection x.F.energy measurableSet_Ico) hP
        (coarse_energy_partition x.F.energy hb) (lower_middle_disjoint x.F.energy b)
        (lower_upper_disjoint x.F.energy hb) (middle_upper_disjoint x.F.energy b)).2.2.2
    calc
      _ = x.F.energy.P (Iic (2*b)) * (x.F.energy.P (Iio (2*b)) * R) := by rw [hBand]
      _ = R := by rw [← mul_assoc, ← x.F.energy.inter _ _ measurableSet_Iic measurableSet_Iio,
        inter_eq_right.mpr Iio_subset_Iic_self, hBand]
  have hPos : 0 ≤ b * (b^(m+2))⁻¹ := by positivity
  have hForm : 34*b*(b^(m+2))⁻¹ + Real.exp (-b) ≤ (b^m)⁻¹ := by
    linarith only [hRate, Real.exp_pos (-b), hPos]
  refine ⟨by linarith only [hForm,hPos],?_⟩
  intro v w hw
  obtain ⟨z,hz,hzN⟩ := newton_block_commute x D hb s P R hTP hR hCut hNear hN hε hw
  refine ⟨⟨z,hz,hzN.trans (mul_le_mul_of_nonneg_right hRate (norm_nonneg _))⟩,?_⟩
  intro hv
  obtain ⟨upper,lower⟩ := newton_block_edge x D hb s R hN hε hNear hw hv
  exact ⟨fun h => (upper h).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hForm) (sq_nonneg _)),
    fun h hX => (mul_le_mul_of_nonneg_right
      (sub_le_sub_left hForm b) (sq_nonneg _)).trans (lower h hX)⟩

end QG.Scalar.Fields
