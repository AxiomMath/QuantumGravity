import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreGram
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreEnergy

/-! Sum the physical spin entries in the exact removal pairing. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialTripleSpins trialTripleSpins_apply from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreEnergy
open private trialLocalPairFlip from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalGramPair
open private trialLocalFibreKernel_measurable trialLocalFibreKernel_bound
  from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreGram

private abbrev Legs := Space3 × Space3
local notation "μ" => trialLocalFibreMeasure

private theorem trialTripleSpinSum {E : Type*} [AddCommMonoid E] (f : Spins 3 → E) :
    (∑ z : Spins 3, f z) = ∑ a : Component, ∑ b : Component, ∑ d : Component, f ![a,b,d] := by
  have h := Fintype.sum_equiv trialTripleSpins (fun p => f (trialTripleSpins p)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  simpa only [Fintype.sum_prod_type, trialTripleSpins_apply] using h.symm

variable (c : Constants) {g θ θ' w : Space3 → ℝ}
    (hg : Measurable g) (hθm : Measurable θ) (hθ'm : Measurable θ') (hwm : Measurable w)
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    {R W : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hw : ∀ p, w p ∈ Icc 0 W) (P : Space3)

local notation "K" => trialLocalFibreKernel c g θ θ' w P

include hg hθm hθ'm hwm hθ hθ' hR hIn hw in
private theorem trialLocalFibreKernel_mul_integrable
    {u : Legs → Spins 3 → ℂ} (hu : ∀ d, Integrable (fun z => u z d) μ)
    (p : Legs) (a b f : Component) (d : Spins 3) :
    Integrable (fun k => K a b f d (p,k) * u k d) μ :=
  (hu d).bdd_mul
    ((trialLocalFibreKernel_measurable c hg hθm hθ'm hwm P a b f d).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun k => trialLocalFibreKernel_bound c hθ hθ' hR hIn hw P a b f d (p,k))

include hg hθm hθ'm hwm hθ hθ' hR hIn hw in
/-- The iterated physical removal equals the integral of its literal
three-spin matrix on the original conserving product measure. -/
theorem trialLocalTripleFibreRemoval_apply
    {u : Legs → Spins 3 → ℂ} (hu : ∀ d, Integrable (fun z => u z d) μ)
    (p : Legs) (a b f : Component) :
    trialLocalTripleFibreRemoval c g θ θ' w P u a p b f =
      ∑ d : Spins 3, ∫ k, K a b f d (p,k) * u k d ∂μ := by
  let H (d e : Component) (k : Legs) := K a b f ![a,d,e] (p,k) * u k ![a,d,e]
  have hi (d e : Component) : Integrable (H d e) ((volume : Measure Space3).prod volume) :=
    trialLocalFibreKernel_mul_integrable c hg hθm hθ'm hwm hθ hθ' hR hIn hw P hu p a b f _
  rw [trialTripleSpinSum, Finset.sum_eq_single a]
  · change _ = ∑ d : Component, ∑ e : Component, ∫ k, H d e k ∂μ
    simp_rw [show ∀ d e, (∫ k, H d e k ∂μ) = ∫ y : Space3, ∫ x : Space3, H d e (x,y) from
      fun d e => integral_prod_symm _ (hi d e)]
    unfold trialLocalTripleFibreRemoval trialLocalGramPair trialLocalPairFlip trialLocalPairFirst trialLocalGramLeg
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← integral_const_mul]
    have hint (d : Component) : Integrable (fun y : Space3 => ∫ x : Space3, H d e (x,y)) :=
      (hi d e).integral_prod_right
    rw [← integral_finsetSum _ (fun d _ => hint d)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp [H, trialLocalFibreKernel, trialLocalTripleRemovalKernel,
        trialLocalTripleInput, trialLocalTripleLegWeight, trialLocalTripleChart]
      ring
  · intro a' _ ha'
    have hne : a ≠ a' := Ne.symm ha'
    simp [trialLocalFibreKernel, trialLocalTripleRemovalKernel, hne]
  · simp

variable {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)

set_option maxHeartbeats 1200000 in
include hg hθm hθ'm hwm hθ hθ' hR hIn hw hD hSupp in
/-- The full conserving form is the pairing of the two localized removals,
with the same three spin sums and the output weight after localization. -/
theorem trialLocalTripleFibre_pairing
    {v u : Legs → Spins 3 → ℂ} (hvm : ∀ d, Measurable (fun z => v z d))
    (hum : ∀ d, Measurable (fun z => u z d))
    (hv : ∀ d, Integrable (fun z => v z d) μ) (hu : ∀ d, Integrable (fun z => u z d) μ) :
    (∑ a : Component, ∑ b : Component, ∑ f : Component,
      ∫ p, conj (trialLocalTripleFibreRemoval c g θ θ' w P v a p b f) *
        trialLocalTripleFibreRemoval c g θ θ' w P u a p b f ∂μ) =
    ∑ d : Spins 3, ∑ e : Spins 3, ∫ z,
      conj (v z.1 d) *
        trialLocalizedWeightedGuardCoeff c g θ θ' w
          (trialLocalTripleChart P z.1) (trialLocalTripleChart P z.2) d e *
        u z.2 e ∂(Measure.prod μ μ) := by
  let A (a b f : Component) (d : Spins 3) (p : Legs) :=
    ∫ k, K a b f d (p,k) * v k d ∂μ
  let B (a b f : Component) (e : Spins 3) (p : Legs) :=
    ∫ k, K a b f e (p,k) * u k e ∂μ
  let G (a b f : Component) (d e : Spins 3) (z : Legs × Legs) :=
    conj (v z.1 d) * (∫ p, conj (K a b f d (p,z.1)) * K a b f e (p,z.2) ∂μ) * u z.2 e
  let T (a b f : Component) (d e : Spins 3) (p : Legs) := conj (A a b f d p) * B a b f e p
  let : SFinite μ := inferInstanceAs (SFinite ((volume : Measure Space3).prod volume))
  have hG (a b f : Component) (d e : Spins 3) : Integrable (G a b f d e) (Measure.prod μ μ) ∧ Integrable (T a b f d e) μ ∧
      (∫ p, T a b f d e p ∂μ) = ∫ z, G a b f d e z ∂(Measure.prod μ μ) :=
    trialLocalFibreKernel_pairing c hg hθm hθ'm hwm hθ hθ' hD hSupp hR hIn hw P
      a b f d e (hvm d) (hum e) (hv d) (hu e)
  have hsum (a b f : Component) :
      (∫ p, conj (trialLocalTripleFibreRemoval c g θ θ' w P v a p b f) *
        trialLocalTripleFibreRemoval c g θ θ' w P u a p b f ∂μ) =
      ∑ d, ∑ e, ∫ z, G a b f d e z ∂(Measure.prod μ μ) := by
    simp_rw [trialLocalTripleFibreRemoval_apply c hg hθm hθ'm hwm hθ hθ' hR hIn hw P hv,
      trialLocalTripleFibreRemoval_apply c hg hθm hθ'm hwm hθ hθ' hR hIn hw P hu, _root_.map_sum,
      Finset.sum_mul, Finset.mul_sum]
    change (∫ p, ∑ d, ∑ e, T a b f d e p ∂μ) = _
    rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun e _ => (hG a b f d e).2.1))]
    apply Finset.sum_congr rfl
    intro d _
    rw [integral_finsetSum _ (fun e _ => (hG a b f d e).2.1)]
    exact Finset.sum_congr rfl (fun e _ => (hG a b f d e).2.2)
  simp_rw [hsum]
  have hcomm (H : Component → Spins 3 → ℂ) :
      (∑ a, ∑ d, H a d) = ∑ d, ∑ a, H a d := Finset.sum_comm
  simp_rw [hcomm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [trialLocalFibreGram_eq c hg hθm hθ'm hwm hθ hθ' hD hSupp hR hIn hw P,
    Finset.mul_sum, Finset.sum_mul]
  change _ = ∫ z, ∑ a, ∑ b, ∑ f, G a b f d e z ∂(Measure.prod μ μ)
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
    integrable_finsetSum _ (fun f _ => (hG a b f d e).1)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun f _ => (hG a b f d e).1))]
  exact Finset.sum_congr rfl (fun b _ => (integral_finsetSum _ (fun f _ => (hG a b f d e).1)).symm)

end QG.Scalar.Scattering
