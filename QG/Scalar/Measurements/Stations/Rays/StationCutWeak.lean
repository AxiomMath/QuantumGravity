import QG.Scalar.Measurements.Stations.Rays.StationCutSeparate

/-! Compactly supported Cauchy pairs separate the completed cut under its form. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open private stationCut_inner from QG.Scalar.Measurements.Stations.Rays.StationCutMode

set_option autoImplicit false

def StationCutTest (b : ℝ) (n : ℕ) (u : StationCutMode b) : Prop :=
  ∃ f p : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ p ∧ HasCompactSupport f ∧
    HasCompactSupport p ∧ tsupport f ⊆ Ioo 0 b ∧ tsupport p ⊆ Ioo 0 b ∧
    stationCutMode b n f p = u

private theorem compactCut_regular {b : ℝ} {f p : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (hs : tsupport f ⊆ Ioo 0 b) :
    StationCutRegular b f p :=
  ⟨fun _ _ => hf.contDiffAt.of_le (by simp),
    image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl 0) (hs h).1),
    hp.continuous.continuousOn⟩

theorem StationCutTest.valid {b : ℝ} (hb : 0 < b) (n : ℕ)
    {u : StationCutMode b} (h : StationCutTest b n u) :
    u ∈ stationCutSpace b hb n ∧ stationCutRim b u = 0 := by
  obtain ⟨f, p, hf, hp, _, _, hs, _, rfl⟩ := h
  have hReg := compactCut_regular hf hp hs
  refine ⟨stationCutSpace_mem hb n hReg, ?_⟩
  rw [stationCutRim_apply hb n hReg]
  exact image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (hs h).2)

theorem stationCutWeak {b : ℝ} (hb : 0 < b) (n : ℕ) {X : StationCutMode b}
    (hX : X ∈ stationCutSpace b hb n)
    (h : ∀ u, StationCutTest b n u → X.form u = 0) : X = 0 := by
  have hzero : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_zero_fun
  have hcompactZero : HasCompactSupport (0 : ℝ → ℝ) := .zero
  have hsupportZero : tsupport (0 : ℝ → ℝ) ⊆ Ioo 0 b := by
    simp only [tsupport_zero, empty_subset]
  apply stationCutSeparate hb n hX
  · apply stationCutL2_separate
    intro φ hφ hcompact hsupport
    have hForm := h (stationCutMode b n 0 φ)
      ⟨0, φ, hzero, hφ, hcompactZero, hcompact, hsupportZero, hsupport, rfl⟩
    obtain ⟨hTestF, hTestP, _, _⟩ := stationCutMode_ae hb n
      (compactCut_regular hzero hφ hsupportZero)
    rw [StationCutMode.form, stationCut_inner hTestF Filter.EventuallyEq.rfl,
      stationCut_inner hTestP Filter.EventuallyEq.rfl] at hForm
    simpa only [Pi.zero_apply, zero_div, zero_mul, integral_zero, zero_sub, neg_eq_zero] using
      (mul_eq_zero.mp hForm).resolve_left hb.ne'
  · apply stationCutL2_separate
    intro φ hφ hcompact hsupport
    have hForm := h (stationCutMode b n φ 0)
      ⟨φ, 0, hφ, hzero, hcompact, hcompactZero, hsupport, hsupportZero, rfl⟩
    obtain ⟨hTestF, hTestP, _, _⟩ := stationCutMode_ae hb n
      (compactCut_regular hφ hzero hsupport)
    rw [StationCutMode.form, stationCut_inner hTestF Filter.EventuallyEq.rfl,
      stationCut_inner hTestP Filter.EventuallyEq.rfl] at hForm
    have hNormalized : (∫ x in Ioo (0:ℝ) b, (φ x / b) * X 1 x) = 0 := by
      simpa only [Pi.zero_apply, zero_mul, integral_zero, sub_zero] using
        (mul_eq_zero.mp hForm).resolve_left hb.ne'
    calc
      _ = b * (∫ x in Ioo (0:ℝ) b, (φ x / b) * X 1 x) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by field_simp [hb.ne']
      _ = 0 := by rw [hNormalized, mul_zero]

end QG.Scalar.Measurements.Stations
