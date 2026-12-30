import QG.Scalar.Measurements.Stations.Ward.StationWardBands
import QG.Scalar.Measurements.Stations.Ward.StationWardSigns
import QG.Scalar.Measurements.Stations.Ward.StationWardComparable

/-! The signed test and the excluded frequencies give both weighted synthesis prices. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The variables u and d represent the same synthesis after the
positive and negative half powers of the inhomogeneous weight. The
off-band test uses just the positive half power. -/
theorem stationWardWeights {R A B : ℝ} (hR : 1 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ D > (0:ℝ), ∀ (S : Finset (ModeIndex × ℤ)) (r : ModeIndex × ℤ → ℝ)
      (y v u d : ModeIndex × ℤ → RealFrameAmbient),
      (∀ i ∈ S, 0 ≤ r i) →
      (∀ i ∈ S, ∀ᵐ p ∂(volume : Measure Space3), u i p = Real.sqrt (1+‖p‖) • y i p) →
      (∀ i ∈ S, ∀ᵐ p ∂(volume : Measure Space3), d i p = (Real.sqrt (1+‖p‖))⁻¹ • y i p) →
      (∀ i ∈ S, 0 ≤ i.2 → ‖y i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) →
      (∀ i ∈ S, i.2 < 0 → ‖v i‖ ≤ A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) →
      (∀ i ∈ S, let k := 1+|(i.2:ℝ)|
        ‖u i - stationWardBand (k/R) (R*k) (u i)‖ ≤
          A * r i / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^14) →
      (∀ H ≥ (1:ℝ), ∀ T ⊆ S, (∀ i ∈ T, i.2 < 0 ∧ H ≤ 1+|(i.2:ℝ)|) →
        ‖∑ i ∈ T, y i‖^2 ≤ ‖∑ i ∈ T, v i‖^2 + B/H * ∑ i ∈ T, (r i)^2) →
      ‖∑ i ∈ S, u i‖^2 ≤ D * ∑ i ∈ S, (r i)^2 ∧
      ‖∑ i ∈ S, d i‖^2 ≤ D * ∑ i ∈ S, (r i/(1+|(i.2:ℝ)|))^2 := by
  have hR₀ := zero_lt_one.trans hR
  obtain ⟨C,hC,signs⟩ := stationWardSigns hA hB
  obtain ⟨K,hK,large⟩ := stationWardBands hR (show 0 ≤ R^2*C by positivity) hA
  obtain ⟨L,_,small⟩ := stationWardBands hR (show 0 ≤ R^3*C by positivity) hA
  refine ⟨max K L,lt_max_of_lt_left hK,?_⟩
  intro S r y v u d hr up down hy hv tail compare
  have near (H : ℝ) (hH : 1 ≤ H) (T : Finset (ModeIndex × ℤ)) (hT : T ⊆ S)
      (hm : ∀ i ∈ T, 1+|(i.2:ℝ)| ∈ Ico H (R*H)) :=
    stationWardComparable hR hH hC.le T r y u d (fun i hi => up i (hT hi))
      (fun i hi => down i (hT hi)) hm
      (signs hH T y v r (fun i hi => (hm i hi).1) (fun i hi => hy i (hT hi))
        (fun i hi => hv i (hT hi)) (fun U hU hneg =>
          compare H hH U (hU.trans hT) fun i hi => ⟨hneg i hi,(hm i (hU hi)).1⟩))
  have far (i : ModeIndex × ℤ) (hi : i ∈ S) :
      let k := 1+|(i.2:ℝ)|
      let q := 1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|
      ‖u i - stationWardBand (k/R) (R*k) (u i)‖ ≤ A * r i / q^13 ∧
      ‖d i - stationWardBand (k/R) (R*k) (d i)‖ ≤ A * (r i/k) / q^13 := by
    intro k q
    have hk : 1 ≤ k := le_add_of_nonneg_right (abs_nonneg _)
    have hkq : k ≤ q := by
      dsimp only [k,q]
      linarith only [Nat.cast_nonneg (α := ℝ) i.1.degree]
    have hq := hk.trans hkq
    have hpos := zero_lt_one.trans_le hk
    have hq₀ := zero_lt_one.trans_le hq
    have hn := mul_nonneg hA (hr i hi)
    have hdu : ∀ᵐ p ∂(volume : Measure Space3), ‖d i p‖ ≤ ‖u i p‖ := by
      filter_upwards [up i hi,down i hi] with p hu hd
      have h : 1 ≤ Real.sqrt (1+‖p‖) := Real.one_le_sqrt.mpr (by simp)
      rw [hd,hu,norm_smul_of_nonneg (by positivity),norm_smul_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h |>.trans h) (norm_nonneg _)
    refine ⟨(tail i hi).trans (div_le_div_of_nonneg_left hn (pow_pos hq₀ 13)
      (pow_le_pow_right₀ hq (by decide : 13 ≤ 14))),?_⟩
    have ht := (stationWardBand_tail (le_refl (k/R)) (le_refl (R*k)) hdu).trans (tail i hi)
    refine ht.trans ?_
    change A*r i/q^14 ≤ _
    rw [show q^14 = q*q^13 by ring,← mul_div_assoc,div_div]
    exact div_le_div_of_nonneg_left hn (by positivity)
      (mul_le_mul_of_nonneg_right hkq (by positivity))
  constructor
  · exact (large S u r (fun H hH T hT hm => (near H hH T hT hm).1)
      (fun i hi => (far i hi).1)).trans (mul_le_mul_of_nonneg_right (le_max_left K L)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · exact (small S d (fun i => r i / (1+|(i.2:ℝ)|))
      (fun H hH T hT hm => (near H hH T hT hm).2) (fun i hi => (far i hi).2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right K L) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end QG.Scalar.Measurements.Stations
