import QG.Canonical.Passage
import QG.Recognition.Spectral

/-! Full accepted and missed column mass for the original physical and
ordinary laboratory opening instruments. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition ContinuousLinearMap

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {D : Ordinary A} {L : Pilot ι}
  {o : Opening A} {W : Dials A L} {n : ℕ} {S t : ℝ} {tag : ℤ}

private theorem labOpeningSymbol_integrable {H : Hilbert} (M : Spectral H Values)
    {f : Values → ℂ} (hf : IsBoundedBorel f) (v : H.E) : Integrable f (M.law v) := by
  let _ := M.finite v
  obtain ⟨K, _, hK⟩ := bbBound hf
  exact Integrable.of_bound hf.1.aestronglyMeasurable K (ae_of_all _ hK)

private theorem labOpeningSymbol_norm {H : Hilbert} (M : Spectral H Values)
    {s : Values → ℂ} (hs : IsBoundedBorel s) (v : H.E) :
    ‖M.bounded s v‖ ^ 2 = (∫ z, (star s * s) z ∂M.law v).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), boundedPair M hs hs,
    boundedDiag M (bbMul (bbStar hs) hs)]
  rfl

/-- The sine and cosine tests have exact complementary column mass on
the same spectral measure, for every unnormalized input column. -/
theorem labOpening_sin_cos_norm_sq {H : Hilbert} (M : Spectral H Values)
    (α : Values → ℝ) (hα : Measurable α) (v : H.E) :
    ‖M.bounded (fun y => (Real.sin (α y) : ℂ)) v‖ ^ 2 +
      ‖M.bounded (fun y => (Real.cos (α y) : ℂ)) v‖ ^ 2 = ‖v‖ ^ 2 := by
  let s (y : Values) := (Real.sin (α y) : ℂ)
  let c (y : Values) := (Real.cos (α y) : ℂ)
  have hs : IsBoundedBorel s := ⟨Complex.continuous_ofReal.measurable.comp (Real.measurable_sin.comp hα),
    1, fun y => by simpa only [s, Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (α y)⟩
  have hc : IsBoundedBorel c := ⟨Complex.continuous_ofReal.measurable.comp (Real.measurable_cos.comp hα),
    1, fun y => by simpa only [c, Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (α y)⟩
  have hSum : star s * s + star c * c = 1 := by
    funext y
    change star (s y) * s y + star (c y) * c y = 1
    simp only [s, c, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact_mod_cast (by simpa only [pow_two] using Real.sin_sq_add_cos_sq (α y))
  change ‖M.bounded s v‖ ^ 2 + ‖M.bounded c v‖ ^ 2 = ‖v‖ ^ 2
  rw [labOpeningSymbol_norm M hs, labOpeningSymbol_norm M hc, ← Complex.add_re,
    ← integral_add (labOpeningSymbol_integrable M (bbMul (bbStar hs) hs) v)
      (labOpeningSymbol_integrable M (bbMul (bbStar hc) hc) v)]
  change (∫ z, (star s * s + star c * c) z ∂M.law v).re = _
  rw [hSum, ← boundedDiag M bbOne, boundedOne]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

/-- The retained accepted flag and all the first-failure flags of the
actual ordinary comparator preserve the complete sum of column squares. -/
theorem labCompared_opening_norm_sq (E : Compared D o W n S tag t)
    (l : ScalarModel.Lab.Letter) (v : x.H.E) :
    ∑ f : Flag, ‖E.row l f v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [Fintype.sum_option]
  change ‖E.write l (E.meter.bounded (fun y => (Real.sin (E.α y) : ℂ)) v)‖ ^ 2 +
    ∑ k : ScalarModel.Lab.Letter, ‖(if k = l then E.meter.bounded (fun y => (Real.cos (E.α y) : ℂ)) else 0) v‖ ^ 2 = _
  rw [(E.write l).norm_map]
  have hReject : ∑ k : ScalarModel.Lab.Letter, ‖(if k = l then
      E.meter.bounded (fun y => (Real.cos (E.α y) : ℂ)) else 0) v‖ ^ 2 =
      ‖E.meter.bounded (fun y => (Real.cos (E.α y) : ℂ)) v‖ ^ 2 := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [hReject]
  exact labOpening_sin_cos_norm_sq E.meter E.α ((E.decides.1 0).continuous.measurable) v

/-- The same opening comparison controls the total branch difference
without a factor for the number of possible missed labels. -/
theorem labCompared_opening_difference (E : Compared D o W n S tag t)
    (l : ScalarModel.Lab.Letter) (v u : x.H.E) :
    ∑ f : Flag, ‖E.row l f v - E.row l f u‖ ^ 2 = ‖v-u‖ ^ 2 := by
  simp_rw [← map_sub]
  exact labCompared_opening_norm_sq E l (v-u)

end QG.Scalar.Laboratory
