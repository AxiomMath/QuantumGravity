import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContact

/-! Plancherel for the removed momentum with the full spectator measure. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

/-- Integrate the translated annihilation estimate over arbitrary spectators.
The removed momentum can first be restricted to the support of the mode. -/
theorem relativeEntry_countContact_spectators {f : Space3 → ℂ} {u : X × Space3 → ℂ}
    (hf : MemLp f 2 volume) (hu : MemLp u 2 (μ.prod volume)) {M : ℝ}
    (hSup : ∀ᵐ k ∂volume, ‖f k‖ ≤ M) :
    let a (p : X × Space3) :=
      regularRemovedFourier (fun k => conj (f k) * u (p.1, k)) p.2
    MemLp a 2 (μ.prod volume) ∧
      (∫ p, ‖a p‖ ^ 2 ∂μ.prod volume) ≤ (2 * Real.pi) ^ 3 * M ^ 2 *
        (∫ p, ‖u p‖ ^ 2 ∂μ.prod volume) := by
  let a (p : X × Space3) :=
    regularRemovedFourier (fun k => conj (f k) * u (p.1, k)) p.2
  let C := (2 * Real.pi) ^ 3 * M ^ 2
  have hU := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hrows : ∀ᵐ x ∂μ, MemLp (fun k => u (x, k)) 2 volume := by
    filter_upwards [hu.aestronglyMeasurable.prodMk_left, hU.prod_right_ae] with x hx hi
    exact (memLp_two_iff_integrable_sq_norm hx).mpr hi
  let G (p : (X × Space3) × Space3) :=
    cis (-⟪p.2, p.1.2⟫_ℝ) * (conj (f p.2) * u (p.1.1, p.2))
  have hG : AEStronglyMeasurable G ((μ.prod volume).prod volume) := by
    have hφ : Measurable fun p : (X × Space3) × Space3 => -⟪p.2, p.1.2⟫_ℝ :=
      (measurable_snd.inner (measurable_snd.comp measurable_fst)).neg
    have hphase : Measurable fun p : (X × Space3) × Space3 => cis (-⟪p.2, p.1.2⟫_ℝ) :=
      Complex.continuous_exp.measurable.comp
      ((measurable_const (a := Complex.I)).mul (Complex.continuous_ofReal.measurable.comp hφ))
    exact hphase.aestronglyMeasurable.mul
      ((hf.star.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).mul
        (hu.aestronglyMeasurable.comp_quasiMeasurePreserving
          (MeasureTheory.QuasiMeasurePreserving.prodMap
            (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure Space3)))
            (Measure.QuasiMeasurePreserving.id (volume : Measure Space3)))))
  have ha : AEStronglyMeasurable a (μ.prod volume) := hG.integral_prod_right'
  have hrowbound : ∀ᵐ x ∂μ, Integrable (fun y => ‖a (x, y)‖ ^ 2) volume ∧
      (∫ y, ‖a (x, y)‖ ^ 2) ≤ C * ∫ k, ‖u (x, k)‖ ^ 2 := by
    filter_upwards [hrows] with x hx
    obtain ⟨ha, hb⟩ := relativeEntry_countContact_bessel hf hx hSup
    exact ⟨ha.integrable_norm_pow (by decide), hb⟩
  have hInt : Integrable (fun x => ∫ y, ‖‖a (x, y)‖ ^ 2‖) μ := by
    simp only [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))]
    apply (hU.integral_prod_left.const_mul C).mono' (ha.norm.pow 2).integral_prod_right'
    filter_upwards [hrowbound] with x hx
    change ‖∫ y, ‖a (x, y)‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hx.2
  have haInt : Integrable (fun p => ‖a p‖ ^ 2) (μ.prod volume) :=
    (integrable_prod_iff (ha.norm.pow 2)).mpr ⟨hrowbound.mono fun _ h => h.1, hInt⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm ha).mpr haInt, ?_⟩
  change (∫ p, ‖a p‖ ^ 2 ∂μ.prod volume) ≤ C * (∫ p, ‖u p‖ ^ 2 ∂μ.prod volume)
  rw [integral_prod _ haInt, integral_prod _ hU, ← integral_const_mul]
  exact integral_mono_ae haInt.integral_prod_left (hU.integral_prod_left.const_mul C)
    (hrowbound.mono fun _ h => h.2)

end QG.Scalar.Fields
