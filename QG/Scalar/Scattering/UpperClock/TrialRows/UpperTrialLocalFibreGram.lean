import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialIntegralGram
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreRemoval

/-! The removal and the literal weighted six-leg density on a
conserving Cartesian fibre. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private trialLocalTripleLegWeight_bound from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibreRemoval

private abbrev Pair := Space3 × Space3
def trialLocalFibreMeasure : Measure Pair := (volume : Measure Space3).prod volume

def trialLocalFibreKernel (c : Constants) (g θ θ' w : Space3 → ℝ)
    (P : Space3) (a b f : Component) (d : Spins 3) (z : Pair × Pair) : ℂ :=
  trialLocalTripleRemovalKernel c g θ θ' w z.1.1 z.1.2 a b f (trialLocalTripleChart P z.2) d

private theorem trialLocalFibreKernel_measurable (c : Constants)
    {g θ θ' w : Space3 → ℝ} (hg : Measurable g) (hθ : Measurable θ)
    (hθ' : Measurable θ') (hw : Measurable w)
    (P : Space3) (a b f : Component) (d : Spins 3) :
    Measurable (trialLocalFibreKernel c g θ θ' w P a b f d) := by
  by_cases h : a = d 0
  · have hθw := (Complex.continuous_ofReal.measurable.comp
      (trialLocalTripleLegWeight_measurable c hθ P)).comp
        (measurable_snd : Measurable (Prod.snd : Pair × Pair → Pair))
    have hb := (trialLocalizedColumn_measurable hg hθ hθ' b (d 1)).comp
      (measurable_fst.fst.prodMk measurable_snd.fst : Measurable (fun z : Pair × Pair => (z.1.1,z.2.1)))
    have hf := (trialLocalizedColumn_measurable hg hθ hθ' f (d 2)).comp
      (measurable_fst.snd.prodMk measurable_snd.snd : Measurable (fun z : Pair × Pair => (z.1.2,z.2.2)))
    have hr := ((Complex.continuous_ofReal.measurable.comp Real.continuous_sqrt.measurable).comp hw).comp
      (measurable_fst.snd : Measurable (fun z : Pair × Pair => z.1.2))
    convert (hθw.mul hb).mul (hr.mul hf) using 1
    funext z
    simp only [trialLocalFibreKernel, trialLocalTripleRemovalKernel, ite_eq_left h]
    rfl
  · have he : trialLocalFibreKernel c g θ θ' w P a b f d = 0 := by
      funext z
      simp [trialLocalFibreKernel, trialLocalTripleRemovalKernel, h]
    rw [he]
    exact measurable_const

private def trialLocalFibreKernelCeiling (c : Constants) (g : Space3 → ℝ)
    (R W : ℝ) (P : Space3) : ℝ :=
  let C := 6 * trialFourierScale^2 * (∫ y, ‖g y‖)
  (Real.sqrt (c.hbar * (‖P‖ + 2*R)))^3 * C * (Real.sqrt W * C)

private theorem trialLocalFibreKernelCeiling_nonneg (c : Constants) (g : Space3 → ℝ)
    (R W : ℝ) (P : Space3) : 0 ≤ trialLocalFibreKernelCeiling c g R W P := by
  have : 0 ≤ (∫ y : Space3, ‖g y‖) := integral_nonneg fun _ => norm_nonneg _
  unfold trialLocalFibreKernelCeiling
  positivity

private theorem trialLocalFibreKernel_bound (c : Constants) {g θ θ' w : Space3 → ℝ}
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    {R W : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hw : ∀ p, w p ∈ Icc 0 W)
    (P : Space3) (a b f : Component) (d : Spins 3) (z : Pair × Pair) :
    ‖trialLocalFibreKernel c g θ θ' w P a b f d z‖ ≤ trialLocalFibreKernelCeiling c g R W P := by
  let K := trialLocalFibreKernel c g θ θ' w P a b f d z
  by_cases hz : K = 0
  · change ‖K‖ ≤ _
    rw [hz, norm_zero]
    exact trialLocalFibreKernelCeiling_nonneg c g R W P
  have ha : a = d 0 := by
    by_contra h
    exact hz (by simp [K, trialLocalFibreKernel, trialLocalTripleRemovalKernel, h])
  have h₁ : θ z.2.1 ≠ 0 := by
    intro h
    exact hz (by simp [K, trialLocalFibreKernel, trialLocalTripleRemovalKernel,
      trialLocalTripleChart, ha, trialLocalizedColumn_input_support g θ θ' b (d 1) h])
  have h₂ : θ z.2.2 ≠ 0 := by
    intro h
    exact hz (by simp [K, trialLocalFibreKernel, trialLocalTripleRemovalKernel,
      trialLocalTripleChart, ha, trialLocalizedColumn_input_support g θ θ' f (d 2) h])
  let C := 6 * trialFourierScale^2 * (∫ y, ‖g y‖)
  have hC : 0 ≤ C :=
    (norm_nonneg _).trans (trialLocalizedColumn_norm_le g hθ hθ' (d 1) b z.1.1 z.2.1)
  unfold trialLocalFibreKernel trialLocalTripleRemovalKernel
  rw [ite_eq_left ha]
  change ‖((trialLocalTripleLegWeight c θ P z.2 : ℝ) : ℂ) *
      trialLocalizedColumn g θ θ' b (d 1) z.1.1 z.2.1 *
      ((Real.sqrt (w z.1.2) : ℂ) * trialLocalizedColumn g θ θ' f (d 2) z.1.2 z.2.2)‖ ≤ _
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul
    (mul_le_mul (trialLocalTripleLegWeight_bound c hθ P hR z.2 (hIn _ h₁) (hIn _ h₂))
      (trialLocalizedColumn_norm_le g hθ hθ' (d 1) b z.1.1 z.2.1) (norm_nonneg _) (by positivity))
    (mul_le_mul (Real.sqrt_le_sqrt (hw _).2)
      (trialLocalizedColumn_norm_le g hθ hθ' (d 2) f z.1.2 z.2.2) (norm_nonneg _) (Real.sqrt_nonneg _))
    (by positivity) (by positivity)

private theorem trialLocalFibreKernel_zero {c : Constants} {g θ θ' w : Space3 → ℝ}
    {D : Set Space3} (hSupp : Function.support θ' ⊆ D) (P : Space3)
    (a b f : Component) (d : Spins 3) (p : Pair) (hp : p ∉ D ×ˢ D) (k : Pair) :
    trialLocalFibreKernel c g θ θ' w P a b f d (p,k) = 0 := by
  by_cases h₁ : p.1 ∈ D
  · have h₂ : θ' p.2 = 0 := by
      by_contra hn
      exact hp ⟨h₁,hSupp hn⟩
    simp [trialLocalFibreKernel, trialLocalTripleRemovalKernel, trialLocalTripleChart,
      trialLocalizedColumn_output_support g θ θ' f (d 2) h₂]
  · have h₀ : θ' p.1 = 0 := by
      by_contra hn
      exact h₁ (hSupp hn)
    simp [trialLocalFibreKernel, trialLocalTripleRemovalKernel, trialLocalTripleChart,
      trialLocalizedColumn_output_support g θ θ' b (d 1) h₀]

/-- For each physical spin entry, the three-leg removal pairing
integrates on the original conserving Cartesian fibre. -/
theorem trialLocalFibreKernel_pairing (c : Constants) {g θ θ' w : Space3 → ℝ}
    (hg : Measurable g) (hθm : Measurable θ) (hθ'm : Measurable θ') (hwm : Measurable w)
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R W : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hw : ∀ p, w p ∈ Icc 0 W) (P : Space3)
    (a b f : Component) (d e : Spins 3)
    {v u : Pair → ℂ} (hvm : Measurable v) (hum : Measurable u)
    (hv : Integrable v trialLocalFibreMeasure) (hu : Integrable u trialLocalFibreMeasure) :
    let A := trialLocalFibreKernel c g θ θ' w P a b f d
    let B := trialLocalFibreKernel c g θ θ' w P a b f e
    let G := fun z : Pair × Pair =>
      conj (v z.1) * (∫ p, conj (A (p,z.1)) * B (p,z.2) ∂trialLocalFibreMeasure) * u z.2
    let T := fun p => conj (∫ k, A (p,k) * v k ∂trialLocalFibreMeasure) *
      (∫ l, B (p,l) * u l ∂trialLocalFibreMeasure)
    Integrable G (trialLocalFibreMeasure.prod trialLocalFibreMeasure) ∧
      Integrable T trialLocalFibreMeasure ∧
      (∫ p, T p ∂trialLocalFibreMeasure) =
        ∫ z, G z ∂trialLocalFibreMeasure.prod trialLocalFibreMeasure := by
  intro A B G T
  let : SFinite trialLocalFibreMeasure := inferInstanceAs (SFinite ((volume : Measure Space3).prod volume))
  have hfinite : trialLocalFibreMeasure (D ×ˢ D) < ⊤ := by
    unfold trialLocalFibreMeasure
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hD.measure_lt_top hD.measure_lt_top
  exact trialIntegralGram_pairing
    (trialLocalFibreKernel_measurable c hg hθm hθ'm hwm P a b f d)
    (trialLocalFibreKernel_measurable c hg hθm hθ'm hwm P a b f e)
    (trialLocalFibreKernelCeiling_nonneg c g R W P)
    (trialLocalFibreKernel_bound c hθ hθ' hR hIn hw P a b f d)
    (trialLocalFibreKernel_bound c hθ hθ' hR hIn hw P a b f e)
    (hD.measurableSet.prod hD.measurableSet) hfinite
    (trialLocalFibreKernel_zero hSupp P a b f d) hvm hum hv hu

/-- The literal conserving density is the sum of the product-measure
Gram pairings of the original spin entries. -/
theorem trialLocalFibreGram_eq (c : Constants) {g θ θ' w : Space3 → ℝ}
    (hg : Measurable g) (hθm : Measurable θ) (hθ'm : Measurable θ') (hwm : Measurable w)
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R W : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hw : ∀ p, w p ∈ Icc 0 W) (P : Space3) (k l : Pair) (d e : Spins 3) :
    trialLocalizedWeightedGuardCoeff c g θ θ' w
      (trialLocalTripleChart P k) (trialLocalTripleChart P l) d e =
      ∑ a : Component, ∑ b : Component, ∑ f : Component,
        ∫ z, conj (trialLocalFibreKernel c g θ θ' w P a b f d (z,k)) *
          trialLocalFibreKernel c g θ θ' w P a b f e (z,l) ∂trialLocalFibreMeasure := by
  rw [trialLocalizedWeightedGuardCoeff_gram c g θ θ' (fun p => (hw p).1)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro f _
  let C := trialLocalFibreKernelCeiling c g R W P
  let A (z : Pair) := trialLocalFibreKernel c g θ θ' w P a b f d (z,k)
  let B (z : Pair) := trialLocalFibreKernel c g θ θ' w P a b f e (z,l)
  have hm : Measurable (fun z => conj (A z) * B z) :=
    (Complex.continuous_conj.measurable.comp
      ((trialLocalFibreKernel_measurable c hg hθm hθ'm hwm P a b f d).comp
        (measurable_id.prodMk measurable_const))).mul
      ((trialLocalFibreKernel_measurable c hg hθm hθ'm hwm P a b f e).comp
        (measurable_id.prodMk measurable_const))
  have hfin : trialLocalFibreMeasure (D ×ˢ D) < ⊤ := by
    unfold trialLocalFibreMeasure
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hD.measure_lt_top hD.measure_lt_top
  have hi : Integrable (fun z => conj (A z) * B z) trialLocalFibreMeasure := by
    let G := (D ×ˢ D).indicator (fun _ : Pair => C*C)
    have hG : Integrable G trialLocalFibreMeasure := by
      apply (integrable_indicator_iff (hD.measurableSet.prod hD.measurableSet)).mpr
      let : IsFiniteMeasure (trialLocalFibreMeasure.restrict (D ×ˢ D)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      exact integrable_const _
    apply hG.mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ D ×ˢ D
    · rw [show G z = C*C from indicator_of_mem hz _, norm_mul, Complex.norm_conj]
      exact mul_le_mul (trialLocalFibreKernel_bound c hθ hθ' hR hIn hw P a b f d (z,k))
        (trialLocalFibreKernel_bound c hθ hθ' hR hIn hw P a b f e (z,l))
        (norm_nonneg _) (trialLocalFibreKernelCeiling_nonneg c g R W P)
    · simp [A, trialLocalFibreKernel_zero hSupp P a b f d z hz k, G, hz]
  exact (integral_prod _ hi).symm

end QG.Scalar.Scattering
