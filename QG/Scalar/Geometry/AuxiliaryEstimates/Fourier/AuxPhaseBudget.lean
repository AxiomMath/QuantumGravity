import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPhaseWeak
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxPeriodicSolve

/-! A fixed envelope order pays for differentiation of the physical phase
trace. The constant in the conversion may depend on the carrier frequency. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Scalar.Geometry

theorem phaseFrequencyIntegrable_of_modeNorm {s : ℕ} {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) (h : modeSourceNorm s 1 f < ∞) :
    Integrable (fun p : PhaseFrequency => f p.1 p.2) phaseFrequencyMeasure := by
  have h₀ := (modeSourceNorm_order_mono (Nat.zero_le s) 1 f).trans_lt h
  simpa only [weightedMode, auxModeWeight, pow_zero, Complex.ofReal_one, one_mul]
    using modeIntegrable_phaseFrequency hf h₀

theorem phasewise_fixedPoint_weakFlux_of_modeNorm {s : ℕ} (hs : 1 ≤ s)
    {c : Constants} {Q : ℝ} (t : ℝ)
    {b : AuxiliarySlot → ModeDensity} {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    (h : ∀ j l, b j l =ᵐ[volume] residualInverseModes c Q G F j l)
    (j : AuxiliarySlot) {g : Function3} (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g)
    (hF : ∀ i l, Measurable ((flatFluxModes c Q b + F) i j l))
    (hMass : ∀ i, modeSourceNorm s 1 ((flatFluxModes c Q b + F) i j) < ∞) :
    let integrand := fun x => g x * (evalMode Q (G j) t x).re +
      ∑ i, partialD g i x * (evalMode Q ((flatFluxModes c Q b + F) i j) t x).re
    Integrable integrand ∧ (∫ x, integrand x) = 0 :=
  phasewise_fixedPoint_weakFlux t h j hg hgK hF
    (fun i => phaseFrequencyIntegrable_of_modeNorm (hF i) (hMass i))
    (fun i => phaseFrequency_firstMoment Q (hF i) ((modeSourceNorm_order_mono hs 1 _).trans_lt (hMass i)))

private theorem fluxMode_norm_le_mass (F : FluxModes) (i : Axis) (j : AuxiliarySlot)
    (l : ℤ) (k : Space3) : ‖F i j l k‖ ≤ ‖fluxSourceMass F l k‖ := by
  let B (a : Axis) := ‖F a (false, none) l k‖ + (∑ m : Axis, ‖F a (false, some m) l k‖) +
    ‖F a (true, none) l k‖ + (∑ m : Axis, ‖F a (true, some m) l k‖)
  have hB (a) : 0 ≤ B a := by dsimp only [B]; positivity
  have hs : ‖fluxSourceMass F l k‖ = ∑ a, B a := by
    simp only [fluxSourceMass, tupleSourceMass, symbolTupleOf, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_eq_abs, B]
    exact abs_of_nonneg (Finset.sum_nonneg fun a _ => hB a)
  rw [hs]
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => hB a) (Finset.mem_univ i))
  dsimp only [B]
  rcases j with ⟨(_ | _), (_ | j)⟩
  · linarith only [Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => norm_nonneg (F i (false, some a) l k)),
      norm_nonneg (F i (true, none) l k),
      Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => norm_nonneg (F i (true, some a) l k))]
  · have hj : ‖F i (false, some j) l k‖ ≤ ∑ a : Axis, ‖F i (false, some a) l k‖ :=
      Finset.single_le_sum (fun a _ => norm_nonneg (F i (false, some a) l k)) (Finset.mem_univ j)
    calc
      _ ≤ ∑ a : Axis, ‖F i (false, some a) l k‖ := hj
      _ ≤ ‖F i (false, none) l k‖ + (∑ a : Axis, ‖F i (false, some a) l k‖) :=
        le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ _ := le_add_of_nonneg_right (norm_nonneg _) |>.trans (le_add_of_nonneg_right (by positivity))
  · have h₀ : 0 ≤ (∑ a : Axis, ‖F i (false, some a) l k‖) := by positivity
    have h₁ : 0 ≤ (∑ a : Axis, ‖F i (true, some a) l k‖) := by positivity
    linarith only [norm_nonneg (F i (false, none) l k), h₀, h₁]
  · have hj : ‖F i (true, some j) l k‖ ≤ ∑ a : Axis, ‖F i (true, some a) l k‖ :=
      Finset.single_le_sum (fun a _ => norm_nonneg (F i (true, some a) l k)) (Finset.mem_univ j)
    refine hj.trans (le_add_of_nonneg_left ?_)
    positivity

theorem modeSourceNorm_fluxMode_le {s : ℕ} {p : ℝ≥0∞} {F : FluxModes}
    (hF : ∀ i j l, Measurable (F i j l)) (i : Axis) (j : AuxiliarySlot) :
    modeSourceNorm s p (F i j) ≤ modeSourceNorm s p (fluxSourceMass F) := by
  apply ENNReal.tsum_le_tsum
  intro l
  refine eLpNorm_mono (weightedMode_measurable (hF i j l).aestronglyMeasurable) fun k => ?_
  rw [norm_weightedMode, norm_weightedMode]
  exact mul_le_mul_of_nonneg_left (fluxMode_norm_le_mass F i j l k) (auxModeWeight_nonneg s l k)

theorem phasewise_graphFixedPoint_weakFlux {s : ℕ} (hs : 1 ≤ s)
    {c : Constants} {Q : ℝ} (t : ℝ) {z : AuxiliaryModeGraph Q}
    {G : AuxiliarySlot → ModeDensity} {F : FluxModes}
    (h : ∀ j l, graphDensity s (z j) l =ᵐ[volume] residualInverseModes c Q G F j l)
    (j : AuxiliarySlot) {g : Function3} (hg : ContDiff ℝ 1 g) (hgK : HasCompactSupport g)
    (hF : ∀ i j l, Measurable (F i j l))
    (hMass : modeSourceNorm s 1 (fluxSourceMass F) < ∞) :
    let b := fun j => graphDensity s (z j)
    let integrand := fun x => g x * (evalMode Q (G j) t x).re +
      ∑ i, partialD g i x * (evalMode Q ((flatFluxModes c Q b + F) i j) t x).re
    Integrable integrand ∧ (∫ x, integrand x) = 0 := by
  refine phasewise_fixedPoint_weakFlux_of_modeNorm hs t h j hg hgK ?_ ?_
  · intro i l
    exact ((flatFluxModes_graph_mass s c z i j).1 l).add (hF i j l)
  · intro i
    exact (modeSourceNorm_add_le s le_rfl _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(flatFluxModes_graph_mass s c z i j).2, (modeSourceNorm_fluxMode_le hF i j).trans_lt hMass⟩)

theorem reconstructedAux_slot_evalMode (Q t : ℝ) (b : AuxiliarySlot → ModeDensity)
    (j : AuxiliarySlot) (x : Space3) :
    auxiliarySlot (reconstructedAux Q b t) j x = (evalMode Q (b j) t x).re := by
  rcases j with ⟨(_ | _), (_ | j)⟩ <;>
    simp only [auxiliarySlot, reconstructedAux, reconstructedModeField, evalMode, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem reconstructedAux_graph_slot_contDiff (Q t : ℝ) {s : ℕ} (hs : 1 ≤ s)
    (z : AuxiliaryModeGraph Q) (j : AuxiliarySlot) :
    ContDiff ℝ 1 (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j) := by
  let b := graphDensity s (z j)
  have hM := graphDensity_measurable s (z j)
  have hMass : modeSourceNorm s 1 b < ∞ :=
    (affineAuxJetMode_norm_le s z (.inl j)).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)
  have hInt := phaseFrequencyIntegrable_of_modeNorm hM hMass
  have hMom := phaseFrequency_firstMoment Q hM ((modeSourceNorm_order_mono hs 1 b).trans_lt hMass)
  have he : auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j =
      Complex.reCLM ∘ evalMode Q b t :=
    funext fun x => reconstructedAux_slot_evalMode Q t _ j x
  rw [he]
  exact Complex.reCLM.contDiff.comp (contDiff_one_evalMode Q t hM hInt hMom)

theorem reconstructedAux_graph_slot_partialD (Q t : ℝ) {s : ℕ} (hs : 1 ≤ s)
    (z : AuxiliaryModeGraph Q) (j : AuxiliarySlot) (i : Axis) (x : Space3) :
    partialD (auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j) i x =
      (evalMode Q (affineAuxJetMode s z (.inr (j,i))) t x).re := by
  let b := graphDensity s (z j)
  have hM := graphDensity_measurable s (z j)
  have hMass : modeSourceNorm s 1 b < ∞ :=
    (affineAuxJetMode_norm_le s z (.inl j)).trans_lt (ENNReal.mul_lt_top (by norm_num) enorm_lt_top)
  have hInt := phaseFrequencyIntegrable_of_modeNorm hM hMass
  have hMom := phaseFrequency_firstMoment Q hM ((modeSourceNorm_order_mono hs 1 b).trans_lt hMass)
  have he : auxiliarySlot (reconstructedAux Q (fun j => graphDensity s (z j)) t) j =
      Complex.reCLM ∘ evalMode Q b t :=
    funext fun x => reconstructedAux_slot_evalMode Q t _ j x
  rw [he]
  have hdiff := (contDiff_one_evalMode Q t hM hInt hMom).differentiable one_ne_zero x
  change fderiv ℝ (Complex.reCLM ∘ evalMode Q b t) x (axis i) = _
  rw [fderiv_comp x Complex.reCLM.differentiableAt hdiff, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, fderiv_evalMode_apply_axis Q t x i hM hInt hMom]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
