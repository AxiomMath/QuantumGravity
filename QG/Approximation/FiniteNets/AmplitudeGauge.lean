import QG.Approximation.FiniteNets.FourierGauge

/-! Control every weighted cut amplitude by the common Fourier norm through that order. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

open QG.Boson (labelWeight weightAmp weighted_amplitude_valid)
variable {h : ℝ} {p : ℕ} {w : Space3 → ℝ}

def fromComponent : ScalarModel.Component → Component
  | .inl i => some i
  | .inr _ => none

theorem spectrum_component (a : ScalarModel.Component) (u : Slice) (k : Space3) :
    spectrum (fromComponent a) u k = fourierSlice u k a := by
  rw [spectrum_apply]
  cases a <;> rfl

private theorem weighted_slot (hm : Measurable w) (hw : ∀ k, |w k| ≤ radialBound k)
    (p : ℕ) (i : Component) (u : Slice) :
    ‖weightedSchwartz p hm hw (spectrum i u)‖ ≤ ‖row p u‖ := by
  refine le_trans ?_ (norm_le_pi_norm (row p u) i)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [weightedSchwartz_coe p hm hw (spectrum i u),row_ae p u i] with k ha hb
  rw [ha,hb,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (gain_ge ..)),Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (labelWeight_pos _ _)]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hw k) (labelWeight_pos _ _)).trans
    (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)

theorem componentBound (hh : 0 < h) (p : ℕ) (z : Label) (a : ScalarModel.Component) :
    let f := weightAmp (labelWeight p) (amplitude h z)
    ∃ v : MomentumLp, (v : Space3 → ℂ) =ᵐ[volume] (fun k => f k a) ∧
      ‖v‖ ≤ ‖fieldScale h‖ * (2 * ‖gauge p z‖) := by
  let i := fromComponent a
  let u := weightedSchwartz p measurable_positionWeight positionWeight_le_radialBound
    (spectrum i z.1)
  let v := weightedSchwartz p measurable_momentumWeight momentumWeight_le_radialBound
    (spectrum i z.2)
  refine ⟨fieldScale h • (u + Complex.I • v),?_,?_⟩
  · filter_upwards [weightedSchwartz_coe p measurable_positionWeight positionWeight_le_radialBound
      (spectrum i z.1),weightedSchwartz_coe p measurable_momentumWeight momentumWeight_le_radialBound
      (spectrum i z.2),Lp.coeFn_smul (fieldScale h) (u + Complex.I • v),
      Lp.coeFn_add u (Complex.I • v),Lp.coeFn_smul Complex.I v] with k hu hv he hf hg
    rw [he,Pi.smul_apply,hf,Pi.add_apply,hg,Pi.smul_apply,show u k = _ from hu, show v k = _ from hv]
    simp only [i,spectrum_component,amplitude_eq_weighted hh,weightedSlice,weightAmp,
      Complex.ofReal_mul,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [norm_smul,two_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · exact (weighted_slot _ positionWeight_le_radialBound p i z.1).trans (le_max_left _ _)
  rw [norm_smul,Complex.norm_I,one_mul]
  exact (weighted_slot _ momentumWeight_le_radialBound p i z.2).trans (le_max_right _ _)

theorem amplitude_gauge (hh : 0 < h) (p : ℕ) (z : Label) :
    normAmp (weightAmp (labelWeight p) (amplitude h z)) ≤
      (8 * ‖fieldScale h‖) * ‖gauge p z‖ := by
  choose v hv hb using componentBound hh p z
  let f := weightAmp (labelWeight p) (amplitude h z)
  have hp (a) : (∫ k, conj (f k a) * f k a) = ((‖v a‖^2 : ℝ) : ℂ) := by
    refine Eq.trans ?_ ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (v a)).trans (Complex.ofReal_pow _ _).symm)
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv a] with k hk
    rw [hk,RCLike.inner_apply']
  change Real.sqrt (∫ k, ∑ a, conj (f k a) * f k a).re ≤ _
  rw [integral_finsetSum]
  · simp only [hp,Complex.re_sum,Complex.ofReal_re]
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,(Finset.sum_le_sum fun a _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hb a) 2).trans ?_⟩
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card ScalarModel.Component = 10 by decide,
      nsmul_eq_mul,show 8 * ‖fieldScale h‖ * ‖gauge p z‖ =
        4 * (‖fieldScale h‖ * (2 * ‖gauge p z‖)) by ring,mul_pow 4]
    gcongr
    norm_num
  intro a _
  have hLp := (weighted_amplitude_valid p hh z).1 a
  exact hLp.star.integrable_mul hLp

end QG.Approximation
