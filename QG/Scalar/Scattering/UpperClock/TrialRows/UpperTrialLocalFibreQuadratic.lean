import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFibrePairing
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalPairL2

/-! The conserving Gram is positive with the operator bound paid by
the incoming energies on the original two-leg fibre. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

private abbrev Legs := Space3 × Space3
local notation "μ" => trialLocalFibreMeasure

variable (c : Constants) {g θ θ' w : Space3 → ℝ}
    (hg : Measurable g) (hG : ∀ x, |g x| ≤ 1)
    (hθm : Measurable θ) (hθ'm : Measurable θ') (hwm : Measurable w)
    (hθ : ∀ k, θ k ∈ Icc 0 1) (hθ' : ∀ k, θ' k ∈ Icc 0 1)
    (hgi : Integrable g)
    {D : Set Space3} (hD : IsCompact D) (hSupp : Function.support θ' ⊆ D)
    {R W : ℝ} (hR : 0 ≤ R) (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (hw : ∀ p, w p ∈ Icc 0 W) (P : Space3)

local notation "F" => trialLocalTripleFibreRemoval c g θ θ' w P

include hg hθm hθ'm hwm in
private theorem trialLocalTripleFibreRemoval_measurable
    {u : Legs → Spins 3 → ℂ} (hum : ∀ d, Measurable (fun z => u z d))
    (a b f : Component) : Measurable (fun p => F u a p b f) := by
  have hu (b f : Component) : Measurable (fun z => trialLocalTripleInput c θ P u a z b f) :=
    (Complex.continuous_ofReal.measurable.comp (trialLocalTripleLegWeight_measurable c hθm P)).mul
      (hum ![a,b,f])
  exact ((Complex.continuous_ofReal.measurable.comp Real.continuous_sqrt.measurable).comp
    (hwm.comp measurable_snd)).mul (trialLocalGramPair_measurable hg hθm hθ'm hu b f)

include hg hθm hθ'm hwm hθ hθ' hD hSupp hR hIn hw in
private theorem trialLocalTripleFibre_quadratic_of_removal
    {u : Legs → Spins 3 → ℂ} (hum : ∀ d, Measurable (fun z => u z d))
    (hu₁ : ∀ d, Integrable (fun z => u z d) μ)
    (hLoc : (∑ a, trialLocalPairEnergy (F u a)) ≤
      ENNReal.ofReal W * ∑ a, trialLocalPairEnergy (trialLocalTripleInput c θ P u a))
    (hfin : (∫⁻ z, ENNReal.ofReal (∏ i, c.hbar * ‖trialLocalTripleChart P z i‖) *
          (∑ d, ‖u z d‖ₑ ^ (2 : ℕ)) ∂μ) < ⊤) :
    let J := ∑ d : Spins 3, ∑ e : Spins 3, ∫ z, conj (u z.1 d) *
      trialLocalizedWeightedGuardCoeff c g θ θ' w
        (trialLocalTripleChart P z.1) (trialLocalTripleChart P z.2) d e *
      u z.2 e ∂(Measure.prod μ μ)
    J.im = 0 ∧ 0 ≤ J.re ∧ ENNReal.ofReal J.re ≤
      ENNReal.ofReal W * ∫⁻ z, ENNReal.ofReal (∏ i, c.hbar * ‖trialLocalTripleChart P z i‖) *
        (∑ d, ‖u z d‖ₑ ^ (2 : ℕ)) ∂μ := by
  intro J
  let : SFinite μ := inferInstanceAs (SFinite ((volume : Measure Space3).prod volume))
  let dE (a b f : Component) (p : Legs) := ‖F u a p b f‖^2
  have hm (a b f : Component) : Measurable (dE a b f) :=
    (trialLocalTripleFibreRemoval_measurable c hg hθm hθ'm hwm P hum a b f).norm.pow_const _
  have hRaw :=
    trialLocalTripleInput_energy_le c hθm hθ P u hum
  have hEfin : (∑ a, trialLocalPairEnergy (F u a)) < ⊤ :=
    hLoc.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hRaw.trans_lt hfin))
  have he (a b f : Component) (p : Legs) :
      ENNReal.ofReal (dE a b f p) = ‖F u a p b f‖ₑ ^ (2 : ℕ) := by
    dsimp [dE]
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hi (a b f : Component) : Integrable (dE a b f) μ := by
    refine ⟨(hm a b f).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    apply lt_of_le_of_lt _ hEfin
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a))
    apply lintegral_mono
    intro p
    change ‖dE a b f p‖ₑ ≤ _
    rw [Real.enorm_of_nonneg (show 0 ≤ dE a b f p from sq_nonneg _), he]
    exact (Finset.single_le_sum (f := fun j => ‖F u a p b j‖ₑ ^ (2 : ℕ))
      (fun _ _ => bot_le) (Finset.mem_univ f)).trans
      (Finset.single_le_sum (f := fun i => ∑ j : Component, ‖F u a p i j‖ₑ ^ (2 : ℕ))
        (fun _ _ => bot_le) (Finset.mem_univ b))
  have hJ : J = ((∑ a : Component, ∑ b : Component, ∑ f : Component,
      ∫ p, dE a b f p ∂μ) : ℝ) := by
    dsimp only [J]
    rw [← trialLocalTripleFibre_pairing c hg hθm hθ'm hwm hθ hθ' hR hIn hw P hD hSupp hum hum hu₁ hu₁]
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.ofReal_sum, integral_complex_ofReal, dE]
  have hpos (a b f : Component) : 0 ≤ ∫ p, dE a b f p ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  rw [hJ, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
    Finset.sum_nonneg (fun f _ => hpos a b f))), ?_⟩
  have hE (a : Component) :
      ENNReal.ofReal (∑ b : Component, ∑ f : Component, ∫ p, dE a b f p ∂μ) =
        trialLocalPairEnergy (F u a) := by
    unfold trialLocalPairEnergy
    change _ = ∫⁻ p, _ ∂μ
    rw [lintegral_finsetSum _ (fun b _ => Finset.measurable_sum _ (fun f _ =>
        ((trialLocalTripleFibreRemoval_measurable c hg hθm hθ'm hwm P hum a b f).enorm.pow_const 2))),
      ENNReal.ofReal_sum_of_nonneg (fun b _ => Finset.sum_nonneg (fun f _ => hpos a b f))]
    apply Finset.sum_congr rfl
    intro b _
    rw [lintegral_finsetSum _ (fun f _ =>
        (trialLocalTripleFibreRemoval_measurable c hg hθm hθ'm hwm P hum a b f).enorm.pow_const 2),
      ENNReal.ofReal_sum_of_nonneg (fun f _ => hpos a b f)]
    apply Finset.sum_congr rfl
    intro f _
    rw [ofReal_integral_eq_lintegral_ofReal (hi a b f) (Eventually.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr (he a b f)
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
    Finset.sum_nonneg (fun f _ => hpos a b f)))]
  simp_rw [hE]
  exact hLoc.trans (mul_le_mul' le_rfl hRaw)

include hg hG hθm hθ'm hwm hθ hθ' hgi hD hSupp hR hIn hw in
/-- The full six-leg diagonal on each original conserving plane is
real and nonnegative, with the reserve entering only after localization. -/
theorem trialLocalTripleFibre_quadratic
    {u : Legs → Spins 3 → ℂ} (hum : ∀ d, Measurable (fun z => u z d))
    (hu₁ : ∀ d, Integrable (fun z => u z d) μ)
    {B S : ℝ} (hB : 0 ≤ B) (hu : ∀ z d, ‖u z d‖ ≤ B)
    (hS : 0 ≤ S) (hSu : ∀ z d, u z d ≠ 0 → ‖z.1‖ ≤ S ∧ ‖z.2‖ ≤ S)
    (hfin : (∫⁻ z, ENNReal.ofReal (∏ i, c.hbar * ‖trialLocalTripleChart P z i‖) *
          (∑ d, ‖u z d‖ₑ ^ (2 : ℕ)) ∂μ) < ⊤) :
    let J := ∑ d : Spins 3, ∑ e : Spins 3, ∫ z, conj (u z.1 d) *
      trialLocalizedWeightedGuardCoeff c g θ θ' w
        (trialLocalTripleChart P z.1) (trialLocalTripleChart P z.2) d e *
      u z.2 e ∂(Measure.prod μ μ)
    J.im = 0 ∧ 0 ≤ J.re ∧ ENNReal.ofReal J.re ≤
      ENNReal.ofReal W * ∫⁻ z, ENNReal.ofReal (∏ i, c.hbar * ‖trialLocalTripleChart P z i‖) *
        (∑ d, ‖u z d‖ₑ ^ (2 : ℕ)) ∂μ :=
  trialLocalTripleFibre_quadratic_of_removal c hg hθm hθ'm hwm hθ hθ' hD hSupp hR hIn hw P
    hum hu₁ (trialLocalTripleFibreRemoval_energy_le c hg hG hθm hθ hθ'm hθ' hgi hw P u hum
      hB hu hS hSu) hfin

include hg hG hθm hθ'm hwm hθ hθ' hgi hD hSupp hR hIn hw in
/-- The conserving Gram estimate needs only integrable measured
amplitudes and finite raw weighted energy. The Fourier contractions
are applied to their L² sections. -/
theorem trialLocalTripleFibre_quadratic_integrable
    {u : Legs → Spins 3 → ℂ} (hum : ∀ d, Measurable (fun z => u z d))
    (hu₁ : ∀ d, Integrable (fun z => u z d) μ)
    (hfin : (∫⁻ z, ENNReal.ofReal (∏ i, c.hbar * ‖trialLocalTripleChart P z i‖) *
          (∑ d, ‖u z d‖ₑ ^ (2 : ℕ)) ∂μ) < ⊤) :
    let J := ∑ d : Spins 3, ∑ e : Spins 3, ∫ z, conj (u z.1 d) *
      trialLocalizedWeightedGuardCoeff c g θ θ' w
        (trialLocalTripleChart P z.1) (trialLocalTripleChart P z.2) d e *
      u z.2 e ∂(Measure.prod μ μ)
    J.im = 0 ∧ 0 ≤ J.re ∧ ENNReal.ofReal J.re ≤
      ENNReal.ofReal W * ∫⁻ z, ENNReal.ofReal (∏ i, c.hbar * ‖trialLocalTripleChart P z i‖) *
        (∑ d, ‖u z d‖ₑ ^ (2 : ℕ)) ∂μ := by
  apply trialLocalTripleFibre_quadratic_of_removal c hg hθm hθ'm hwm hθ hθ' hD hSupp hR hIn hw P
    hum hu₁ _ hfin
  have hRaw := (trialLocalTripleInput_energy_le c hθm hθ P u hum).trans_lt hfin
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let f := trialLocalTripleInput c θ P u a
  have hf (b d : Component) : Measurable (fun z => f z b d) :=
    (Complex.continuous_ofReal.measurable.comp (trialLocalTripleLegWeight_measurable c hθm P)).mul
      (hum ![a,b,d])
  have hF : trialLocalPairEnergy f < ⊤ := (Finset.single_le_sum (fun _ _ => bot_le)
    (Finset.mem_univ a)).trans_lt hRaw
  change trialLocalPairEnergy (fun z b d => (Real.sqrt (w z.2) : ℂ) *
    trialLocalGramPair g θ θ' f z b d) ≤ ENNReal.ofReal W * trialLocalPairEnergy f
  refine (trialLocalPairEnergy_weighted_le _ (trialLocalGramPair_measurable hg hθm hθ'm hf) hw).trans ?_
  exact mul_le_mul' le_rfl (trialLocalGramPair_energy_le_L2 hg hG hθm hθ hθ'm hθ' hgi
    (isCompact_closedBall 0 R) (fun k hk => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hIn k hk) f hf hF)

end QG.Scalar.Scattering
