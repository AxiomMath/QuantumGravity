import QG.Scalar.Laboratory.Controls.LabOpeningAngle
import QG.Spectral.Continuous

/-! Operator-norm continuity of the opening symbols and rows on a fixed
ordinary meter and writer. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition
open private bbSub boundedSub from QG.Spectral.Continuous

private theorem openingBounded_sub_norm {H : Hilbert} (M : Spectral H Values)
    {f g : Values → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ y, ‖f y - g y‖ ≤ K) :
    ‖M.bounded f - M.bounded g‖ ≤ K := by
  have he : M.bounded f - M.bounded g = M.bounded (f - g) :=
    ContinuousLinearMap.ext fun v => (boundedSub M hf hg v).symm
  rw [he]
  exact boundedNorm M (bbSub hf hg) hK h

def labOpeningAngleSin (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) : ℂ :=
  Real.sin (labOpeningAngle n S tag t y)

def labOpeningAngleCos (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (y : Values) : ℂ :=
  Real.cos (labOpeningAngle n S tag t y)

private theorem labOpeningAngle_trig_boundedBorel (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ v, |f v| ≤ 1) :
    IsBoundedBorel (fun y => (f (labOpeningAngle n S tag t y) : ℂ)) :=
  ⟨(Complex.continuous_ofReal.comp (hf.comp (labOpeningAngle_smooth n S tag t 0).continuous)).measurable,
    1, fun y => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb (labOpeningAngle n S tag t y)⟩

/-- On the same spectral meter, the sine and cosine tests vary in
operator norm with the same uniform date estimate as their symbols. -/
theorem labOpeningAngle_symbols_opNorm_lipschitz {H : Hilbert} (M : Spectral H Values)
    (n : ℕ) (S : ℝ) (hn : 0 < n) :
    ∃ K ≥ (0 : ℝ), ∀ tag t u,
      ‖M.bounded (labOpeningAngleSin n S tag t) - M.bounded (labOpeningAngleSin n S tag u)‖ ≤ K * |t - u| ∧
      ‖M.bounded (labOpeningAngleCos n S tag t) - M.bounded (labOpeningAngleCos n S tag u)‖ ≤ K * |t - u| := by
  obtain ⟨K, hK, h⟩ := labOpeningAngle_symbols_date_lipschitz n S hn
  refine ⟨K, hK, fun tag t u => ⟨?_, ?_⟩⟩
  · refine openingBounded_sub_norm M
      (labOpeningAngle_trig_boundedBorel n S tag t Real.sin Real.continuous_sin Real.abs_sin_le_one)
      (labOpeningAngle_trig_boundedBorel n S tag u Real.sin Real.continuous_sin Real.abs_sin_le_one)
      (mul_nonneg hK (abs_nonneg _)) fun y => ?_
    simpa only [labOpeningAngleSin, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      (h tag t u y).1
  · refine openingBounded_sub_norm M
      (labOpeningAngle_trig_boundedBorel n S tag t Real.cos Real.continuous_cos Real.abs_cos_le_one)
      (labOpeningAngle_trig_boundedBorel n S tag u Real.cos Real.continuous_cos Real.abs_cos_le_one)
      (mul_nonneg hK (abs_nonneg _)) fun y => ?_
    simpa only [labOpeningAngleCos, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      (h tag t u y).2

/-- The accepted row applies the fixed writer after the sine test. The
matching missed row uses the cosine test. -/
def labOpeningAngleRow {H : Hilbert} (M : Spectral H Values) (W : ScalarModel.Lab.Letter → Iso H H)
    (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (l : ScalarModel.Lab.Letter) : Flag → Op H
  | none => (W l).toContinuousLinearMap * M.bounded (labOpeningAngleSin n S tag t)
  | some k => if k = l then M.bounded (labOpeningAngleCos n S tag t) else 0

theorem labOpeningAngleRow_opNorm_lipschitz {H : Hilbert} (M : Spectral H Values) (W : ScalarModel.Lab.Letter → Iso H H)
    (n : ℕ) (S : ℝ) (hn : 0 < n) :
    ∃ K ≥ (0 : ℝ), ∀ tag t u l f,
      ‖labOpeningAngleRow M W n S tag t l f - labOpeningAngleRow M W n S tag u l f‖ ≤ K * |t - u| := by
  obtain ⟨K, hK, h⟩ := labOpeningAngle_symbols_opNorm_lipschitz M n S hn
  refine ⟨K, hK, fun tag t u l f => ?_⟩
  cases f with
  | none =>
    simp only [labOpeningAngleRow, ← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (W l).norm_toContinuousLinearMap_le).trans (h tag t u).1)
  | some k =>
    by_cases hk : k = l
    · simpa only [labOpeningAngleRow, ite_eq_left hk] using (h tag t u).2
    · simp only [labOpeningAngleRow, ite_eq_right hk, sub_self, norm_zero]
      exact mul_nonneg hK (abs_nonneg _)

theorem labOpeningAngleRow_continuous {H : Hilbert} (M : Spectral H Values) (W : ScalarModel.Lab.Letter → Iso H H)
    {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (l : ScalarModel.Lab.Letter) (f : Flag) :
    Continuous (fun t => labOpeningAngleRow M W n S tag t l f) := by
  obtain ⟨K, hK, h⟩ := labOpeningAngleRow_opNorm_lipschitz M W n S hn
  have hL : LipschitzWith ⟨K, hK⟩ (fun t => labOpeningAngleRow M W n S tag t l f) :=
    LipschitzWith.of_dist_le_mul fun t u => by
      change dist _ _ ≤ K * dist t u
      simpa only [dist_eq_norm, Real.norm_eq_abs] using h tag t u l f
  exact hL.continuous

/-- The constructed row is the canonical comparator row when the
comparator uses the constructed angle. -/
theorem labOpeningAngleRow_eq_compared {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
    {A : OscFrame w ι} {D : Ordinary A} {L : Pilot ι} {o : Opening A} {W : Dials A L}
    {n : ℕ} {S t : ℝ} {tag : ℤ} (E : Compared D o W n S tag t)
    (hAngle : E.α = labOpeningAngle n S tag t) (l : ScalarModel.Lab.Letter) (f : Flag) :
    labOpeningAngleRow E.meter E.write n S tag t l f = E.row l f := by
  cases f <;> simp only [labOpeningAngleRow, Compared.row, hAngle] <;> rfl

end QG.Scalar.Laboratory
