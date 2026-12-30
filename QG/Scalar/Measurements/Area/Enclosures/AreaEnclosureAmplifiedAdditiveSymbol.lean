import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedOrbit
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalOccupationMoment

/-! The additive frequency determined by the literal amplified spectrum in a fixed occupation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private amplifiedWeight_log from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAmplifiedLogLaw

variable {H : Hilbert} {hbar : ℝ}

/-- The shift by the explicit amplifier is taken in the specified original occupation. -/
def amplifiedAdditiveFrequency (n : ℕ) (w : ℝ) : ℝ :=
  max 0 (4 * Real.log w - 2 * (n : ℝ) * Real.log 3)

theorem amplifiedAdditiveFrequency_measurable (n : ℕ) : Measurable (amplifiedAdditiveFrequency n) := by
  unfold amplifiedAdditiveFrequency
  fun_prop

/-- The maximal positive additive root on the supplied amplified Fock spectrum. -/
def amplifiedAdditiveRoot (W : Spectrum H) (n : ℕ) : PartialOp H :=
  W.mult (fun w => (Real.sqrt (amplifiedAdditiveFrequency n w) : ℂ))

theorem amplifiedAdditiveRoot_symbol_measurable (n : ℕ) :
    Measurable (fun w => (Real.sqrt (amplifiedAdditiveFrequency n w) : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (amplifiedAdditiveFrequency_measurable n))

/-- On the underlying product variables the additive symbol is exactly the sum of positive frequencies. -/
theorem amplifiedAdditiveFrequency_product (n : ℕ) (k : Fin n → ℝ) :
    amplifiedAdditiveFrequency n (∏ j, amplifiedWeight (k j)) = ∑ j, max 0 (k j) := by
  have hlog : Real.log (∏ j, amplifiedWeight (k j)) =
      (n : ℝ) * (Real.log 3 / 2) + (∑ j, max 0 (k j)) / 4 := by
    rw [Real.log_prod (fun j _ => (zero_lt_one.trans_le (amplifiedWeight_ge_one (k j))).ne')]
    simp_rw [amplifiedWeight_log, Finset.sum_add_distrib, ← Finset.sum_div]
    simp [div_eq_mul_inv, mul_assoc]
  rw [amplifiedAdditiveFrequency, hlog, show
    4 * ((n : ℝ) * (Real.log 3 / 2) + (∑ j, max 0 (k j)) / 4) -
      2 * (n : ℝ) * Real.log 3 = ∑ j, max 0 (k j) by ring]
  exact max_eq_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)

theorem amplifiedLogSpectrum_lower (KR : Spectrum areaEnclosureScreenHilbert) (a : dialScreen) :
    ∀ᵐ k ∂(amplifiedLogSpectrum KR).law a, Real.log 3 / 2 ≤ k := by
  change ∀ᵐ k ∂Measure.map (Real.log ∘ amplifiedWeight) (KR.law a), Real.log 3 / 2 ≤ k
  rw [MeasureTheory.ae_map_iff (Real.measurable_log.comp amplifiedWeight_measurable).aemeasurable
    (measurableSet_Ici (a := Real.log 3 / 2))]
  exact ae_of_all _ fun k => by
    simp only [Function.comp_apply, amplifiedWeight_log]
    linarith [le_max_left 0 k]

/-- The original factorial-normalized amplified law puts the logarithm
in the sum of the one-particle bounds on every compact logarithmic band. -/
theorem amplifiedOccupation_logSupport (F : Fock H hbar)
    (KR : Spectrum areaEnclosureScreenHilbert) (W : Spectrum H) (hW : W.nonnegative)
    (hGraph : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ⊆
      (W.operator.graph : Set (H.E × H.E)))
    (n m : ℕ) (a : dialScreen)
    (ha : ∀ᵐ k ∂(amplifiedLogSpectrum KR).law a, k ∈ band freq m) :
    ∀ᵐ w ∂W.law (screenExpOccupation F n a),
      0 < w ∧ |Real.log w| ≤ (n : ℝ) * m ∧
        (n : ℝ) * (Real.log 3 / 2) ≤ Real.log w := by
  let L := amplifiedLogSpectrum KR
  have hLaw := coherentWeight_occupationLaw F L W hW
    (by rwa [amplifiedLogSpectrum_weight KR]) n a
  rw [hLaw]
  apply Measure.ae_smul_measure
  have hExp : Measurable (fun k : Fin n → ℝ => Real.exp (∑ j, k j)) := by fun_prop
  rw [MeasureTheory.ae_map_iff hExp.aemeasurable (by
    exact (measurableSet_lt measurable_const measurable_id).inter
      ((measurableSet_le Real.measurable_log.abs measurable_const).inter
        (measurableSet_le measurable_const Real.measurable_log)))]
  let := L.finite a
  have hCoord : ∀ᵐ k ∂Measure.pi (fun _ : Fin n => L.law a), ∀ j : Fin n,
      |k j| ≤ (m : ℝ) ∧ Real.log 3 / 2 ≤ k j :=
    eventually_all.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => L.law a) (i := j)).eventually
        ((ha.and (amplifiedLogSpectrum_lower KR a)).mono fun k hk => by
          simpa only [band, mem_ofPred_eq, freq, Complex.norm_real, Real.norm_eq_abs] using hk)
  filter_upwards [hCoord] with k hk
  simp only [Real.log_exp]
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · calc
      |∑ j, k j| ≤ ∑ j, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (m : ℝ) := Finset.sum_le_sum fun j _ => (hk j).1
      _ = _ := by simp
  · calc
      _ = ∑ _j : Fin n, Real.log 3 / 2 := by simp
      _ ≤ ∑ j, k j := Finset.sum_le_sum fun j _ => (hk j).2

end QG.Scalar.Laboratory.Enlargement
