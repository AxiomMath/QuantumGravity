import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore

/-! Detection of the pointwise master trace by the canonical half norm. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel
open QG.ScalarModel.Null QG.Scalar.Laboratory
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff Interval

set_option autoImplicit false

variable {B : ℝ} {positive : Bool} {F : Profile}

/-- For an energy trace, the whole-line half seminorm detects every
pointwise value, including the prescribed low orders on the positive face. -/
theorem faceHalfSq_zero_iff (hb : 0 < B) (hF : energyDomain positive B F) :
    halfSq F = 0 ↔ F = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, halfSq]⟩
  have hπ : (0:ℝ≥0∞) < ENNReal.ofReal (1/(2*Real.pi)) := by positivity
  rw [halfSq, mul_eq_zero, or_iff_right hπ.ne', ENNReal.tsum_eq_zero] at h
  funext j t
  by_cases ht : t ∈ Ioo 0 B
  · let S : Set (ℝ × ℝ) := Ioo 0 B ×ˢ Iio 0
    have hS : IsOpen S := isOpen_Ioo.prod isOpen_Iio
    let q := fun z : ℝ × ℝ => ENNReal.ofReal (((F j z.1 - F j z.2)/(z.1-z.2))^2)
    have hm := (hF.1.1 j).1
    have hq : Measurable q :=
      ((((hm.comp measurable_fst).sub (hm.comp measurable_snd)).div
        (measurable_fst.sub measurable_snd)).pow_const 2).ennreal_ofReal
    have hzero : q =ᵐ[volume] 0 := (lintegral_eq_zero_iff hq).mp (h j)
    have hi : ContinuousOn (F j) (Ioo 0 B) :=
      (hF.2.1 j).continuousOn.mono (by rw [uIcc_of_le hb.le]; exact Ioo_subset_Icc_self)
    have hn (s : ℝ) (hs : s < 0) : F j s = 0 :=
      (hF.1.1 j).2 _ (fun h => hs.not_ge h.1.le)
    have hcont : ContinuousOn q S := by
      have ha : ContinuousOn (fun z : ℝ × ℝ => F j z.1) S :=
        hi.comp continuousOn_fst (fun _ h => h.1)
      have hc : ContinuousOn (fun z : ℝ × ℝ => F j z.2) S :=
        (continuousOn_const (c := 0)).congr fun _ h => hn _ h.2
      have hd : ∀ z ∈ S, z.1-z.2 ≠ 0 := fun _ h => sub_ne_zero.mpr (h.2.trans h.1.1).ne'
      exact ENNReal.continuous_ofReal.comp_continuousOn
        (((ha.sub hc).div (continuousOn_fst.sub continuousOn_snd) hd).pow 2)
    have hz : EqOn q 0 S := Measure.eqOn_of_ae_eq (ae_restrict_of_ae hzero) hcont
      continuousOn_const (by rw [hS.interior_eq]; exact subset_closure)
    have hpt := hz (show (t, -1) ∈ S from ⟨ht, by norm_num⟩)
    simp only [q, Pi.zero_apply, hn _ (by norm_num : (-1:ℝ) < 0), sub_zero,
      ENNReal.ofReal_eq_zero] at hpt
    have ht' : t - (-1) ≠ 0 := by linarith [ht.1]
    exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp
      (le_antisymm hpt (sq_nonneg _)))).resolve_right ht'
  · exact (hF.1.1 j).2 t ht

end QG.Scalar.Measurements.Stations
