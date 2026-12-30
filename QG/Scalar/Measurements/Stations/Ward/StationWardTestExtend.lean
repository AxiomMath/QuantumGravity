import QG.Scalar.Measurements.Stations.Rays.StationCauchyForm

/-! Extension of compact Cauchy tests to a larger radial cut. -/

noncomputable section

open QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open Function MeasureTheory Set QG.Scalar.Laboratory
open scoped BigOperators Interval

theorem stationWardTestExtend {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    {f p : StationCutSlot S P → ℝ → ℝ} (h : StationCauchySmooth a f p) :
    StationCauchySmooth b f p ∧
    ‖stationCauchyCut b true f p‖^2 ≤ 5 * ‖stationCauchyCut a true f p‖^2 ∧
    ∀ q u : StationCutSlot S P → ℝ → ℝ, (∀ i, StationCutRegular b (q i) (u i)) →
      (stationCauchyCut b true q u).form (stationCauchyCut b true f p) =
      (stationCauchyCut a true q u).form (stationCauchyCut a true f p) := by
  have hb := ha.trans_le hab
  have hSmooth : StationCauchySmooth b f p := by
    intro i
    obtain ⟨hf, hp, hfc, hpc, hfs, hps⟩ := h i
    exact ⟨hf, hp, hfc, hpc, hfs.trans (Ioo_subset_Ioo_right hab),
      hps.trans (Ioo_subset_Ioo_right hab)⟩
  have hZero (i : StationCutSlot S P) {x : ℝ} (hx : x ∉ Ioo 0 a) :
      f i x = 0 ∧ p i x = 0 ∧ deriv (f i) x = 0 := by
    obtain ⟨_, _, _, _, hfs, hps⟩ := h i
    have hOff : x ∉ tsupport (f i) := fun hx' => hx (hfs hx')
    exact ⟨image_eq_zero_of_notMem_tsupport hOff,
      image_eq_zero_of_notMem_tsupport (fun hx' => hx (hps hx')),
      deriv_of_notMem_tsupport hOff⟩
  have hIntegral {F : ℝ → ℝ} (hF : support F ⊆ Ioo 0 a) :
      (∫ x in (0:ℝ)..b, F x) = ∫ x in (0:ℝ)..a, F x := by
    have hFa : support F ⊆ Ioc 0 a := hF.trans Ioo_subset_Ioc_self
    exact (intervalIntegral.integral_eq_integral_of_support_subset
      (hFa.trans (Ioc_subset_Ioc le_rfl hab))).trans
      (intervalIntegral.integral_eq_integral_of_support_subset hFa).symm
  refine ⟨hSmooth, ?_, ?_⟩
  · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let n := order true (stationCutIndex i)
    change ‖stationCutMode b n (f i) (p i)‖^2 ≤ 5 * ‖stationCutMode a n (f i) (p i)‖^2
    have hEnergy : stationCapData b n (f i) (p i) = stationCapData a n (f i) (p i) := by
      unfold stationCapData
      apply hIntegral
      intro x hx
      by_contra hOutside
      obtain ⟨hf, hp, hd⟩ := hZero i hOutside
      exact hx (by simp [Area.Cone.degreeDensity, hf, hp, hd])
    calc
      _ ≤ 5 * stationCapData b n (f i) (p i) :=
        (stationCutMode_bound hb n (hSmooth.regular i)).2
      _ = 5 * stationCapData a n (f i) (p i) := by rw [hEnergy]
      _ ≤ _ := mul_le_mul_of_nonneg_left (stationCutMode_bound ha n (h.regular i)).1 (by norm_num)
  · intro q u hReg
    have hSmall (i : StationCutSlot S P) : StationCutRegular a (q i) (u i) :=
      ⟨fun x hx => (hReg i).1 x (Icc_subset_Icc_right hab hx),
        (hReg i).2.1, (hReg i).2.2.mono (Icc_subset_Icc_right hab)⟩
    rw [stationCauchyForm_eq hb true hReg hSmooth.regular,
      stationCauchyForm_eq ha true hSmall h.regular]
    unfold stationCauchyForm
    apply Finset.sum_congr rfl
    intro i _
    apply hIntegral
    intro x hx
    by_contra hOutside
    obtain ⟨hf, hp, _⟩ := hZero i hOutside
    exact hx (by simp [hf, hp])

end QG.Scalar.Measurements.Stations
