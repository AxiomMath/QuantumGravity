import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairProfile

/-! Spatial square integrability with the full untouched spectator measure. -/

noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

private theorem regularPairPhase_measurable' {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) : Measurable fun x => cis (f x) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf))

/-- The position column is jointly square integrable in position and spectators.
The same bound applies on any σ-finite spectator measure. -/
theorem regularPairPosition_spectators_sq {K : Modes 2 → ℂ} {u : Modes 2 × X → ℂ}
    (hK : MemLp K 2 (dm 2)) (hu : MemLp u 2 ((dm 2).prod μ)) {C : ℝ} (hC : 0 ≤ C)
    (hKrow : ∀ᵐ P ∂volume, MemLp (fun z => K (regularPairChart (P, z))) 2
      regularPairFibreMeasure ∧
      (∫ z, ‖K (regularPairChart (P, z))‖ ^ 2 ∂regularPairFibreMeasure) ≤ C ^ 2) :
    let f (p : X × Space3) := regularPairPosition K (fun a => u (a, p.1)) p.2
    MemLp f 2 (μ.prod volume) ∧
      (∫ p, ‖f p‖ ^ 2 ∂μ.prod volume) ≤
        (2 * Real.pi) ^ 3 * C ^ 2 * ∫ a, ‖u a‖ ^ 2 ∂(dm 2).prod μ := by
  let f (p : X × Space3) := regularPairPosition K (fun a => u (a, p.1)) p.2
  let D := (2 * Real.pi) ^ 3 * C ^ 2
  let U : X × Modes 2 → ℂ := u ∘ Prod.swap
  have hU : MemLp U 2 (μ.prod (dm 2)) := hu.comp_measurePreserving Measure.measurePreserving_swap
  have hUsq := hU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hrows : ∀ᵐ x ∂μ, MemLp (fun a => U (x, a)) 2 (dm 2) := by
    filter_upwards [hU.aestronglyMeasurable.prodMk_left, hUsq.prod_right_ae] with x hx hi
    exact (memLp_two_iff_integrable_sq_norm hx).mpr hi
  let G (p : (X × Space3) × Modes 2) :=
    cis (-⟪p.2.1 0 + p.2.1 1, p.1.2⟫_ℝ) * (K p.2 * U (p.1.1, p.2))
  have hG : AEStronglyMeasurable G ((μ.prod volume).prod (dm 2)) := by
    have hmomentum (i : Fin 2) : Measurable (fun p : (X × Space3) × Modes 2 => p.2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    have hy : Measurable (fun p : (X × Space3) × Modes 2 => p.1.2) :=
      measurable_snd.comp measurable_fst
    have hφ := regularPairPhase_measurable'
      (((hmomentum 0).add (hmomentum 1)).inner hy).neg
    exact hφ.aestronglyMeasurable.mul
      ((hK.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (hU.aestronglyMeasurable.comp_quasiMeasurePreserving (MeasureTheory.QuasiMeasurePreserving.prodMap
          (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure Space3)))
          (Measure.QuasiMeasurePreserving.id (dm 2)))))
  have hf : AEStronglyMeasurable f (μ.prod volume) :=
    hG.integral_prod_right'
  have hrowbound : ∀ᵐ x ∂μ, Integrable (fun y => ‖f (x, y)‖ ^ 2) volume ∧
      (∫ y, ‖f (x, y)‖ ^ 2) ≤ D * ∫ a, ‖U (x, a)‖ ^ 2 ∂dm 2 := by
    filter_upwards [hrows] with x hx
    have hh := regularPairPosition_sq hK hx hC hKrow
    exact ⟨hh.1.integrable_norm_pow (by decide), hh.2⟩
  have hInt : Integrable (fun x => ∫ y, ‖‖f (x, y)‖ ^ 2‖) μ := by
    simp only [Real.norm_of_nonneg (sq_nonneg (_ : ℝ))]
    apply (hUsq.integral_prod_left.const_mul D).mono' (hf.norm.pow 2).integral_prod_right'
    filter_upwards [hrowbound] with x hx
    change ‖∫ y, ‖f (x, y)‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hx.2
  have hfInt : Integrable (fun p => ‖f p‖ ^ 2) (μ.prod volume) :=
    (integrable_prod_iff (hf.norm.pow 2)).mpr ⟨hrowbound.mono fun _ h => h.1, hInt⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hf).mpr hfInt, ?_⟩
  rw [integral_prod _ hfInt]
  calc
    _ ≤ ∫ x, D * ∫ a, ‖U (x, a)‖ ^ 2 ∂dm 2 ∂μ := by
      refine integral_mono_ae hfInt.integral_prod_left (hUsq.integral_prod_left.const_mul D) ?_
      exact hrowbound.mono fun _ h => h.2
    _ = _ := by
      rw [integral_const_mul, ← integral_prod _ hUsq]
      have hswap : MeasurePreserving (MeasurableEquiv.prodComm : X × Modes 2 ≃ᵐ Modes 2 × X)
          (μ.prod (dm 2)) ((dm 2).prod μ) := Measure.measurePreserving_swap
      exact congrArg (D * ·) (hswap.integral_comp' (fun a : Modes 2 × X => ‖u a‖ ^ 2))

end QG.Scalar.Fields
