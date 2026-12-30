import QG.Scalar.Scattering.Collision.Angular.SubleadingRepresentation
import QG.Scalar.Scattering.Collision.Angular.AngularSchur

/-! Pairing the direct sum over the two outgoing polarization slots.
All products use the physical two-body angular measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel
open private BoundedFibreKernel.integrable_row from QG.Scalar.Scattering.Collision.Angular.AngularOperator

private local instance : IsFiniteMeasure phaseTwo := ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩
local notation "Kernel" => BoundedFibreKernel Angle

private def modeAdjoint (K : Kernel) : Kernel where
  value b a := conj (K.value a b)
  measurable := Complex.continuous_conj.measurable.comp (K.measurable.comp measurable_swap)
  bound := K.bound
  bound_nonneg := K.bound_nonneg
  entry_le b a := by rw [Complex.norm_conj]; exact K.entry_le a b

private def modeSum (K : Hel → Kernel) : Kernel where
  value b a := ∑ i, (K i).value b a
  measurable := Finset.measurable_sum _ fun i _ => (K i).measurable
  bound := ∑ i, (K i).bound
  bound_nonneg := Finset.sum_nonneg fun i _ => (K i).bound_nonneg
  entry_le b a := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (K i).entry_le b a)

private theorem modeSum_operator (K : Hel → Kernel) (u : Lp ℂ 2 phaseTwo) :
    (modeSum K).operator phaseTwo u = ∑ i, (K i).operator phaseTwo u := by
  have h (i : Hel) := (K i).operator_ae_eq phaseTwo u
  apply Lp.ext
  filter_upwards [(modeSum K).operator_ae_eq phaseTwo u, ae_all_iff.mpr h,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => (K i).operator phaseTwo u)] with b hb he hs
  rw [hb,hs]
  change (∫ a, (∑ i, (K i).value b a) * u a ∂phaseTwo) = ∑ i, (K i).operator phaseTwo u b
  simp_rw [Finset.sum_mul,he]
  exact integral_finsetSum _ fun i _ => BoundedFibreKernel.integrable_row phaseTwo (K i)
    ((Lp.memLp u).integrable (by norm_num)) b

def subleadingModeGram (K : Hel → Hel → Kernel) : Kernel :=
  modeSum fun i => modeSum fun j => (modeAdjoint (K i j)).comp phaseTwo (K i j)

private theorem mode_product_integrable (K : Kernel) (b a : Angle) :
    Integrable (fun l => conj (K.value l b) * K.value l a) phaseTwo := by
  have hm (x : Angle) : Measurable (fun l => K.value l x) :=
    K.measurable.comp (measurable_id.prodMk measurable_const)
  refine (integrable_const (K.bound*K.bound)).mono'
    (((Complex.continuous_conj.measurable.comp (hm b)).mul (hm a)).aestronglyMeasurable)
    (.of_forall fun l => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (K.entry_le _ _) (K.entry_le _ _) (norm_nonneg _) K.bound_nonneg

theorem subleadingModeGram_apply (K : Hel → Hel → Kernel) (b a : Angle) :
    (subleadingModeGram K).value b a =
      ∫ l, ∑ i, ∑ j, conj ((K i j).value l b) * (K i j).value l a ∂phaseTwo := by
  have h (i j : Hel) := mode_product_integrable (K i j) b a
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h i j)]
  dsimp only [subleadingModeGram,modeSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (integral_finsetSum _ fun j _ => h i j).symm

theorem subleadingPairing_lp (K : Kernel) (u v : Lp ℂ 2 phaseTwo)
    {f g : Angle → ℂ} (hu : ⇑u =ᵐ[phaseTwo] f) (hv : ⇑v =ᵐ[phaseTwo] g) :
    ⟪v,K.operator phaseTwo u⟫_ℂ = subleadingPairing K.value f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv,K.operator_ae_eq phaseTwo u] with b hv' h
  rw [RCLike.inner_apply', hv', h, K.act_congr_ae phaseTwo hu]
  simp only [BoundedFibreKernel.act, mul_assoc, integral_const_mul]

theorem subleadingModeGram_pairing (K : Hel → Hel → Kernel) (u v : Lp ℂ 2 phaseTwo)
    {f g : Angle → ℂ} (hu : ⇑u =ᵐ[phaseTwo] f) (hv : ⇑v =ᵐ[phaseTwo] g) :
    (∑ i, ∑ j, ⟪(K i j).operator phaseTwo v,(K i j).operator phaseTwo u⟫_ℂ) =
      subleadingPairing (subleadingModeGram K).value f g := by
  rw [← subleadingPairing_lp _ u v hu hv]
  simp only [subleadingModeGram,modeSum_operator,inner_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [BoundedFibreKernel.operator_comp, ContinuousLinearMap.comp_apply,
    ← BoundedFibreKernel.operator_adjoint phaseTwo (K i j) (modeAdjoint _) (fun _ _ => rfl),
    ContinuousLinearMap.adjoint_inner_right]

theorem subleadingPairing_le (K : Angle → Angle → ℂ) {C : ℝ}
    (hK : ∀ b, ∀ᵐ a ∂phaseTwo, ‖K b a‖ ≤ C) {u v : Angle → ℂ}
    (hu : Integrable u phaseTwo) (hv : Integrable v phaseTwo) :
    ‖subleadingPairing K u v‖ ≤ C * (∫ b, ‖v b‖ ∂phaseTwo) * (∫ a, ‖u a‖ ∂phaseTwo) := by
  let N := ∫ a, ‖u a‖ ∂phaseTwo
  refine (norm_integral_le_of_norm_le ((hv.norm.const_mul C).mul_const N) ?_).trans_eq ?_
  · filter_upwards with b
    refine (norm_integral_le_of_norm_le (hu.norm.const_mul (C*‖v b‖)) ?_).trans_eq
      (integral_const_mul _ _)
    filter_upwards [hK b] with a ha
    rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) (norm_nonneg _)
  · rw [integral_mul_const,integral_const_mul]

end QG.Scalar.Scattering
