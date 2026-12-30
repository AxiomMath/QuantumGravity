import QG.Scalar.Measurements.Stations.Rays.StationRayEmit
import QG.Scalar.Measurements.Stations.Rays.StationRaySum
import QG.Scalar.Measurements.Stations.Rays.StationCauchyForm
import QG.Scalar.Measurements.Stations.Rays.StationCutProduct
import QG.Scalar.Measurements.Stations.Rays.StationCutMode

/-! Compact Cauchy tests on the finite angular list are realized by line packets. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped BigOperators ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone

open private stationCutIndex_injective from QG.Scalar.Measurements.Stations.Rays.StationCutProduct

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

theorem stationRayCompact (c : Constants) (I : Band) {t : ℝ} (ht : 0 < t) (d : ℝ)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    ∃ u : StationCutList t S P → Amp,
      (∀ z, StationCauchyTest false z → Amplitude (u z) ∧ Amplitude (toEnergy c (u z)) ∧
        Amplitude (toAmp c (u z)) ∧ normAmp (toEnergy c (u z)) ≤ Real.sqrt (c.hbar / 2) * ‖z‖ ∧
        ∀ (f : Amp), Annular f →
          ∀ h q p : StationCutSlot S P → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (h i)) →
          (∀ i, StationCutRegular t (q i) (p i)) →
          (∀ i, StationRayLink t d (h i) (stationCutIndex i).degree (q i) (p i)) →
          (∀ i, ∀ g : ℝ → ℝ, GramData g → HasCompactSupport g →
            (∫ x, deriv (h i) x * g x) = (pairAmp f (stationRayMode c I (stationCutIndex i) g)).im) →
          (stationCauchyCut t false q p).form z = -2 * (pairAmp f (u z)).im) ∧
      ∀ z, StationCauchyTest false z → ∀ v, StationCauchyTest false v →
        -2 * (pairAmp (u z) (u v)).im = z.form v := by
  classical
  have hIndex := stationCutIndex_injective (P := P) ho
  have hPackets (z : StationCutList t S P) (hz : StationCauchyTest false z) :
      ∃ Q R g : StationCutSlot S P → ℝ → ℝ,
        StationCauchySmooth t Q R ∧ stationCauchyCut t false Q R = z ∧
        ∀ i, (ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i)) ∧
          StationRayLink t d (g i) (stationCutIndex i).degree (Q i) (R i) ∧
          (∫ x, (deriv (g i) x)^2) = stationCapData t (stationCutIndex i).degree (Q i) (R i) ∧
          ∀ h q p : ℝ → ℝ, ContDiff ℝ ∞ h → StationCutRegular t q p →
            StationRayLink t d h (stationCutIndex i).degree q p →
            (∫ r in (0:ℝ)..t, Q i r * p r - R i r * q r) = -2 * ∫ x, deriv h x * g i x := by
    obtain ⟨Q, R, hQR, hRep⟩ := stationCauchyRepresentative hz
    have hSlot (i : StationCutSlot S P) :=
      stationRayEmit ht d (stationCutIndex i).degree (hQR i).1 (hQR i).2.1
        (stationRayData_of_compact ht _ (hQR i).1 (hQR i).2.2.2.2.1)
        (stationRayData_of_compact ht _ (hQR i).2.1 (hQR i).2.2.2.2.2)
    choose g hSmooth hSupport hLink hEnergy hPair using hSlot
    refine ⟨Q, R, g, hQR, hRep, fun i => ⟨⟨hSmooth i, ?_⟩, hLink i, hEnergy i, hPair i⟩⟩
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport (g i))
      ((hSupport i).trans Ioo_subset_Icc_self)
  choose! Q R g hQR hRep hEmit using hPackets
  let u (z : StationCutList t S P) : Amp := ∑ i, stationRayMode c I (stationCutIndex i) (g z i)
  have hGood (z : StationCutList t S P) (hz : StationCauchyTest false z)
      (i : StationCutSlot S P) := (hEmit z hz i).1
  have hForm (z : StationCutList t S P) (hz : StationCauchyTest false z)
      (h q p : StationCutSlot S P → ℝ → ℝ) (hh : ∀ i, ContDiff ℝ ∞ (h i))
      (hReg : ∀ i, StationCutRegular t (q i) (p i))
      (hLink : ∀ i, StationRayLink t d (h i) (stationCutIndex i).degree (q i) (p i)) :
      (stationCauchyCut t false q p).form z = -2 * ∑ i, ∫ x, deriv (h i) x * g z i x := by
    conv_lhs => rw [← hRep z hz, stationCauchyForm_eq ht false hReg (hQR z hz).regular]
    rw [stationCauchyForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (hEmit z hz i).2.2.2 _ _ _ (hh i) (hReg i) (hLink i)
  refine ⟨u, ?_, ?_⟩
  · intro z hz
    obtain ⟨hu, hE, hA, hEnergy, _⟩ := stationRaySum_weights c I hIndex (hGood z hz)
    refine ⟨hu, hE, hA, ?_, ?_⟩
    · have hNonneg : 0 ≤ c.hbar / 2 := div_nonneg c.quantum.le (by norm_num)
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      change normAmp (toEnergy c (u z))^2 ≤ (Real.sqrt (c.hbar / 2) * ‖z‖)^2
      rw [hEnergy, mul_pow, Real.sq_sqrt hNonneg]
      apply mul_le_mul_of_nonneg_left _ hNonneg
      rw [PiLp.norm_sq_eq_of_L2]
      apply Finset.sum_le_sum
      intro i _
      rw [(hEmit z hz i).2.2.1]
      conv_rhs => rw [← hRep z hz]
      simpa [stationCauchyCut, order] using
        (stationCutMode_bound ht (stationCutIndex i).degree ((hQR z hz).regular i)).1
    · intro f hf h q p hh hReg hLink hRead
      rw [hForm z hz h q p hh hReg hLink]
      change -2 * (∑ i, ∫ x, deriv (h i) x * g z i x) =
        -2 * (pairAmp f (∑ i, stationRayMode c I (stationCutIndex i) (g z i))).im
      rw [stationRaySum_read c I stationCutIndex (g z) hf.1]
      congr 1
      exact Finset.sum_congr rfl fun i _ =>
        hRead i (g z i) (gramData_of_smooth_compact (hGood z hz i).1 (hGood z hz i).2)
          (hGood z hz i).2
  · intro z hz v hv
    change -2 * (pairAmp (∑ i, stationRayMode c I (stationCutIndex i) (g z i))
      (∑ i, stationRayMode c I (stationCutIndex i) (g v i))).im = z.form v
    rw [stationRaySum_pair c I hIndex (hGood z hz) (hGood v hv),
      ← hForm v hv (g z) (Q z) (R z) (fun i => (hGood z hz i).1) (hQR z hz).regular
        (fun i => (hEmit z hz i).2.1), hRep z hz]

end QG.Scalar.Measurements.Stations
