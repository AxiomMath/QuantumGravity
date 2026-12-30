import QG.Scalar.Measurements.Stations.Waves.StationWaveBarrier
import QG.Scalar.Measurements.Stations.Cells.StationWaveBoxResidual

/-! The L¹ norm of the complex wave suffices for the rough time bound.
The loss of one angular eigenvalue in the barrier argument is recovered
by a single interior step. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ScalarModel.Null

theorem stationWaveBoxBound {l A B b d : ℝ} (hl : 0 < l) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hb : 0 < b) (hd : b < d) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hs : tsupport ρ ⊆ Ioo 0 l) :
    ∃ C ≥ (0:ℝ), ∀ {m : ModeIndex}, 1 ≤ angular m →
    ∀ {Y : ℝ × ℝ → ℂ} {u v : ℝ × ℝ → ℝ},
      StationWaveAverageSystem l d A B (tsupport ρ) 4 m Y u v →
      (∀ r ∈ Ioo (0:ℝ) d, ∀ t ∈ Icc (0:ℝ) l, |u (t,r)| ≤ B ∧ |v (t,r)| ≤ B) →
      let g := fun r => ∫ t in (0:ℝ)..l, ‖Y (t,r)‖
      ContinuousOn g (Icc 0 d) → ∀ {M : ℝ}, 0 ≤ M → (∫ x in (0:ℝ)..d, g x) ≤ M →
      ∀ k : ℤ, ∀ r ∈ Ioo (0:ℝ) b,
        ‖stationWaveAverage l k Y ρ r‖ ≤ C*M*(1+|(k:ℝ)|)^4 := by
  obtain ⟨e,hbe,hed⟩ := exists_between hd
  obtain ⟨K,hK,residue⟩ := stationWaveBoxResidual hl hA hB
  obtain ⟨D,hD,step⟩ := stationWaveAverageStep hl hA hB hb hbe
  obtain ⟨T,hT,test⟩ := stationWaveTimeTest_exists (l := l) hA hρ 4
  have hd₀ := hb.trans hd
  have hGap := sub_pos.mpr hed
  let P := (d-e)⁻¹ + d*K
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨T*D*P,by positivity,?_⟩
  intro m hm Y u v wave coeff g hg M hM cap k
  let R := 1+|(k:ℝ)|
  have hR : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  have hk : |(k:ℝ)| ≤ R := le_add_of_nonneg_left zero_le_one
  have hAng : 0 < angular m := zero_lt_one.trans_le hm
  let L := P * angular m * R^2 * M
  have hL : 0 ≤ L := by unfold L; positivity
  have low (φ : ℝ → ℝ) (hφ : StationWaveTimeTest l (tsupport ρ) A 1 2 φ)
      (x : ℝ) (hx : x ∈ Ioo 0 e) : ‖stationWaveAverage l k Y φ x‖ ≤ L := by
    obtain ⟨hValue,hEq⟩ := residue hm hs wave coeff hR hk hφ
    have h₀ : stationWaveAverage l k Y φ 0 = 0 := by
      unfold stationWaveAverage
      refine Eq.trans ?_ (intervalIntegral.integral_zero (μ := volume) (a := (0:ℝ)) (b := l))
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hl.le] at ht
      simp only [wave.axis t ht,zero_mul]
    have hSource : 0 ≤ K * angular m * R^2 := by positivity
    refine (stationWaveBarrier (hb.trans hbe) hed hAng hSource
      (stationWaveAverageContinuous hl k wave.continuous hφ.smooth.continuous)
      h₀ hg hValue ?_ x hx).trans ?_
    · intro y hy
      obtain ⟨h₁,h₂⟩ := stationWaveAverageRadial hl k (Y := Y)
        (fun p h => (wave.equation p h).1) hφ.smooth.continuous hy
      exact ⟨h₁,h₂.differentiableAt,hEq y hy⟩
    · refine (mul_le_mul_of_nonneg_left cap (by positivity)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hM
      calc
        _ ≤ (d-e)⁻¹ * (angular m * R^2) + d * (K * angular m * R^2) :=
          add_le_add_left (le_mul_of_one_le_right (by positivity)
            (one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hR))) _
        _ = P * angular m * R^2 := by unfold P; ring
  intro r hr
  have gain := step hAng hed.le hs wave hR hk hL (j := 2) le_rfl low _ (test.normalize hT) r hr
  rw [stationWaveAverage_const_mul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hT).le] at gain
  calc
    _ = T * (angular m * (T⁻¹ * ‖stationWaveAverage l k Y ρ r‖)) / angular m := by field_simp
    _ ≤ T * (D*(R^2*L)) / angular m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gain hT.le) hAng.le
    _ = _ := by unfold L R; field_simp

end QG.Scalar.Measurements.Stations
