import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorOperator
import QG.Scalar.Scattering.Collision.Angular.SubleadingModeGram
import QG.Scalar.Scattering.Collision.Angular.SubleadingWeightProduct
import QG.Scalar.Scattering.Collision.Angular.SubleadingExitBounds

/-! The two running-charge factors can be removed from the tensor Gram
term uniformly in the incident axes, at a cost tending to zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private ae_regular_transfer from QG.Scalar.Scattering.Collision.Angular.SubleadingMollifier

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

def subleadingChargedGram (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ) :
    BoundedFibreKernel Angle := subleadingModeGram (subleadingTensorOperator c A hξ)

set_option maxHeartbeats 1000000 in
theorem subleadingChargedGram_bound (c : Constants) (A : CollisionData) :
    ∃ C ≥ (0 : ℝ), ∀ ξ (hξ : 0 < ξ), ∀ b a, ‖(subleadingChargedGram c A hξ).value b a‖ ≤ C :=
  let K := subleadingChargedGram c A zero_lt_one
  ⟨K.bound,K.bound_nonneg,fun _ hξ => (subleadingChargedGram c A hξ).entry_le⟩

private def spinGram (c : Constants) (b a l : Angle) : ℂ :=
  ∑ i, ∑ j, conj (subleadingTensorBorn c l b i j) * subleadingTensorBorn c l a i j

private theorem measurable_modeSum (F : Angle → Angle → Hel → Hel → ℂ)
    (hF : ∀ i j, Measurable (fun z : Angle × Angle => F z.1 z.2 i j)) (b a : Angle) :
    Measurable (fun l => ∑ i, ∑ j, conj (F l b i j) * F l a i j) := by
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have h (x : Angle) : Measurable (fun l => F l x i j) :=
    (hF i j).comp (measurable_id.prodMk measurable_const)
  exact (Complex.continuous_conj.measurable.comp (h b)).mul (h a)

private theorem measurable_spinGram (c : Constants) (b a : Angle) :
    Measurable (spinGram c b a) :=
  measurable_modeSum (subleadingTensorBorn c) (measurable_subleadingTensorBorn c) b a

private def spinPrice : ℝ := ∑ _ : Hel, ∑ _ : Hel, (2*Real.pi)*(2*Real.pi)

private theorem spinPrice_nonneg : 0 ≤ spinPrice :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private theorem spinGram_bound (c : Constants) (b a : Angle) :
    ∀ᵐ l ∂phaseTwo, ‖spinGram c b a l‖ ≤ spinPrice := by
  filter_upwards [ae_regular_transfer b,ae_regular_transfer a] with l hb ha
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (subleadingTensorBorn_bound c l b hb i j)
    (subleadingTensorBorn_bound c l a ha i j) (norm_nonneg _) (by positivity)

private theorem chargedGram_integral (c : Constants) (A : CollisionData) {ξ : ℝ}
    (hξ : 0 < ξ) (b a : Angle) :
    let w (x l : Angle) := subleadingTensorWeight A ξ (subleadingAngle l x)
    (subleadingChargedGram c A hξ).value b a =
      ∫ l, (w b l * w a l) • spinGram c b a l ∂phaseTwo := by
  intro w
  rw [subleadingChargedGram,subleadingModeGram_apply]
  apply integral_congr_ae
  filter_upwards with l
  simp only [spinGram, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change conj (w b l • subleadingTensorBorn c l b i j) *
    (w a l • subleadingTensorBorn c l a i j) = _
  simp only [Complex.real_smul, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  ring

theorem subleadingChargedGram_price (c : Constants) (A : CollisionData) :
    ∃ L : ℝ → ℝ, (∀ ξ > 0, 0 ≤ L ξ) ∧ Tendsto L (𝓝[>] 0) (𝓝 0) ∧
      ∀ (ξ : ℝ) (hξ : 0 < ξ) (b : Angle), ∀ᵐ a ∂phaseTwo,
        ‖(subleadingChargedGram c A hξ).value b a - subleadingTensorTarget b a‖ ≤ L ξ := by
  obtain ⟨L,hL,hl,hprod⟩ := exists_subleadingWeightProduct A
  refine ⟨fun ξ => L ξ * spinPrice, fun ξ hξ => mul_nonneg (hL _ hξ) spinPrice_nonneg,
    by simpa only [zero_mul] using hl.mul_const spinPrice, ?_⟩
  intro ξ hξ b
  filter_upwards [ae_regular_transfer b] with a ha
  let w (x l : Angle) := subleadingTensorWeight A ξ (subleadingAngle l x)
  let f (l : Angle) := w b l * w a l - 1
  let S := spinGram c b a
  have hf : Measurable f := by
    have h (x : Angle) : Measurable (w x) :=
      (measurable_subleadingTensorWeight A hξ).comp (by unfold subleadingAngle; fun_prop)
    exact ((h b).mul (h a)).sub measurable_const
  have hS : Integrable S phaseTwo := (integrable_const spinPrice).mono'
    (measurable_spinGram c b a).aestronglyMeasurable (spinGram_bound c b a)
  have hi : Integrable (fun l => |f l|) phaseTwo := (hprod ξ hξ b a).1
  have hb : ∀ᵐ l ∂phaseTwo, ‖f l • S l‖ ≤ |f l| * spinPrice := by
    filter_upwards [spinGram_bound c b a] with l h
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hsub : Integrable (fun l => f l • S l) phaseTwo :=
    (hi.mul_const spinPrice).mono' (hf.smul (measurable_spinGram c b a)).aestronglyMeasurable hb
  have hkernel : (subleadingChargedGram c A hξ).value b a =
      (∫ l, f l • S l ∂phaseTwo) + ∫ l, S l ∂phaseTwo := by
    rw [chargedGram_integral,← integral_add hsub hS]
    exact integral_congr_ae (.of_forall fun l => by
      dsimp only [f,w]
      rw [sub_smul, one_smul, sub_add_cancel])
  have he : (∫ l, S l ∂phaseTwo) = subleadingTensorTarget b a :=
    subleadingTensorBorn_square c b a ha
  rw [hkernel,← he,add_sub_cancel_right]
  refine (norm_integral_le_of_norm_le (hi.mul_const spinPrice) hb).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hprod ξ hξ b a).2 spinPrice_nonneg

end QG.Scalar.Scattering
