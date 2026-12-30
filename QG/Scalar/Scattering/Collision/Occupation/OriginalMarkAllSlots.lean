import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkRelabel

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private theorem preserve_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X → Y} (he : MeasurePreserving e μ ν)
    {w : Y → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving e (μ.withDensity (w ∘ e)) (ν.withDensity w) := by
  refine ⟨he.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf he.measurable]
  change (∫⁻ x, (f ∘ e) x ∂μ.withDensity (w ∘ e)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hw.comp he.measurable) (hf.comp he.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hw hf]
  exact he.lintegral_comp (hw.mul hf)

private theorem jac_perm (c : Constants) {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Shell n) :
    jac c (q ∘ σ) = jac c q := by
  unfold jac
  exact Equiv.prod_comp σ (fun i => Real.sqrt ((2 * Real.pi)^3 * 2 * ‖q i‖ / c.hbar^3))

/-- The two weighted Cartesian estimates hold with the same constants in
every marked slot. -/
theorem exists_originalMark_all_slot_cartesian_marginal_bounds (A : CollisionData) (c : Constants)
    (hA : A.ratio = ratio) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧ ∀ a : Fin 3,
      (∀ i j : Axis, ((conservingMeasure 2 3).withDensity
          (fun z => ENNReal.ofReal ((originalMark A c z.1 z.2 a i j)^2) * ‖jac c z.1‖ₑ ^ 2)).map
          (fun z => c.hbar⁻¹ • z.1) ≤ C • volume) ∧
      (((conservingMeasure 2 3).restrict (pairTripleBranchAt a)).withDensity
        (fun z => ‖jac c z.2‖ₑ ^ 2)).map (fun z => c.hbar⁻¹ • z.2) ≤ D • volume := by
  obtain ⟨C, D, hC, hD, hL, hR⟩ := exists_originalMark_cartesian_marginal_bounds A c hA
  refine ⟨C, D, hC, hD, fun a => ?_⟩
  let μ := conservingMeasure 2 3
  let σ := markedOutputPermutation a
  let η (q : Shell 3) := q ∘ σ
  let θ (q : Shell 3) := q ∘ σ.symm
  let e (z : Shell 2 × Shell 3) := (z.1, η z.2)
  let l (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.1
  let r (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.2
  have he : MeasurePreserving e μ μ :=
    conservation_permute_preserving (conservingMeasure_spec 2 3) (Equiv.refl (Fin 2)) σ
  have hθ : MeasurePreserving θ volume volume := by
    have h := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => Space3) σ
    have heq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => Space3) σ) = θ := by
      funext q i
      have H := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 3 => Space3) σ q (σ.symm i)
      rwa [Equiv.apply_symm_apply] at H
    rwa [heq] at h
  have hl : Measurable l := (measurable_const_smul _).comp measurable_fst
  have hr : Measurable r := (measurable_const_smul _).comp measurable_snd
  constructor
  · intro i j
    let w (z : Shell 2 × Shell 3) := ENNReal.ofReal ((originalMark A c z.1 z.2 2 i j)^2) * ‖jac c z.1‖ₑ^2
    have hw : Measurable w := by
      have hm := measurable_originalMark A c 2 i j
      unfold w jac
      fun_prop
    let wt (z : Shell 2 × Shell 3) := ENNReal.ofReal ((originalMark A c z.1 z.2 a i j)^2) * ‖jac c z.1‖ₑ^2
    have hwt : wt = w ∘ e := by
      funext z
      simp only [wt, w, e, η, σ, Function.comp_apply, originalMark_cyclic_slot]
    change (μ.withDensity wt).map l ≤ _
    rw [hwt, ← show l ∘ e = l from rfl, ← Measure.map_map hl he.measurable,
      (preserve_withDensity he hw).map_eq]
    exact hL i j
  · let w (z : Shell 2 × Shell 3) := ‖jac c z.2‖ₑ^2
    have hw : Measurable w := by unfold w jac; fun_prop
    have hwe : w ∘ e = w := by
      funext z
      simp only [w, e, η, Function.comp_apply, jac_perm]
    have he' : MeasurePreserving e (μ.restrict (pairTripleBranchAt a))
        (μ.restrict pairTripleBranch) := by
      refine ⟨he.measurable, ?_⟩
      change (μ.restrict (e ⁻¹' pairTripleBranch)).map e = _
      rw [← Measure.restrict_map he.measurable isOpen_pairTripleBranch.measurableSet, he.map_eq]
    have hE : MeasurePreserving e ((μ.restrict (pairTripleBranchAt a)).withDensity w)
        ((μ.restrict pairTripleBranch).withDensity w) := by
      simpa only [hwe] using preserve_withDensity he' hw
    have hcomp : θ ∘ r ∘ e = r := by
      funext z
      funext j
      simp only [θ, r, e, η, Function.comp_apply, Pi.smul_apply, Equiv.apply_symm_apply]
    change ((μ.restrict (pairTripleBranchAt a)).withDensity w).map r ≤ _
    rw [← hcomp, ← Measure.map_map hθ.measurable (hr.comp he.measurable),
      ← Measure.map_map hr he.measurable, hE.map_eq]
    refine (Measure.map_mono hR hθ.measurable).trans_eq ?_
    rw [Measure.map_smul _ hθ.measurable.aemeasurable, hθ.map_eq]

end QG.Scalar.Scattering
