import QG.Scalar.Geometry.MassVariation.MassRayNoEscape

/-! Bounded weak auxiliary curves converge uniformly in the selected
primal slots once their escaping translated profiles vanish. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

open private dirichletWord_value from QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance
open private locally_uniform_of_tendsto_eval from QG.Scalar.Geometry.MassVariation.MassRayTranslatedCompactness
open private scalarValue_lipschitz_uniform from QG.Scalar.Geometry.MassVariation.MassRayJointContinuity

/-- No nonzero escaping primal profile gives global uniform convergence
of the original weakly continuous auxiliary curve, including all first
three spatial derivatives. The classification only concerns profiles
whose centers actually diverge. -/
theorem strongAuxiliary_uniform_primal_of_translated_limits
    {I : Set ℝ} {a : ℝ} (hI : I ∈ 𝓝 a) {B : ℝ}
    (u : ℝ → AuxiliarySlot → ScalarCompletion 6) (hB : ∀ t ∈ I, ‖u t‖ ≤ B)
    (hWeak : ∀ q (ℓ : ScalarCompletion 6 →L[ℝ] ℝ), ContinuousOn (fun t => ℓ (u t q)) I)
    (hVacuum : ∀ (t : ℕ → ℝ) (shift : ℕ → Space3) (V : AuxiliarySlot → ScalarCompletion 6),
      (∀ n, t n ∈ I) → Tendsto t atTop (𝓝 a) → Tendsto shift atTop (Bornology.cobounded Space3) →
      (∀ (q : AuxiliarySlot) (l : List Axis), l.length ≤ 3 → ∀ K : Set Space3, IsCompact K →
        TendstoUniformlyOn (fun n => spatialDerivative
          (dirichletValue 4 (strongAuxiliaryShift (shift n) (u (t n)) q)) l)
          (spatialDerivative (dirichletValue 4 (V q)) l) atTop K) →
      ∀ k : Option Axis, dirichletValue 4 (V (false,k)) = 0) :
    ∀ (k : Option Axis) (l : List Axis), l.length ≤ 3 → ∀ ε > (0 : ℝ),
      ∀ᶠ t in 𝓝 a, ∀ x, ‖spatialDerivative (dirichletValue 4 (u t (false,k))) l x -
        spatialDerivative (dirichletValue 4 (u a (false,k))) l x‖ < ε := by
  intro k l hl ε hε
  let q : AuxiliarySlot := (false,k)
  let G (t : ℝ) := spatialDerivative (dirichletValue 4 (u t q)) l
  change ∀ᶠ t in 𝓝 a, ∀ x, ‖G t x - G a x‖ < ε
  by_contra hBad
  have hFreq : ∃ᶠ t in 𝓝 a, ∃ x, ε ≤ ‖G t x - G a x‖ := by
    simpa only [Filter.Frequently, not_exists, not_le] using hBad
  obtain ⟨t,ht,hBadSeq⟩ := exists_seq_forall_of_frequently (hFreq.and_eventually hI)
  let W : ScalarCompletion 6 →L[ℝ] ScalarCompletion 2 := dirichletWord l 2 (by omega)
  let E (x : Space3) : ScalarCompletion 6 →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ x ∘L dirichletValue 0 ∘L W
  have hEval (t : ℝ) (x : Space3) : E x (u t q) = G t x :=
    congrFun (dirichletWord_value l (m := 0) (n := 4) (by omega) (u t q)) x
  have ht₁ (n : ℕ) : t n ∈ I := (hBadSeq n).2
  have hPt (x : Space3) : Tendsto (fun n => G (t n) x) atTop (𝓝 (G a x)) := by
    have ha := mem_of_mem_nhds hI
    have hh := ((hWeak q (E x) a ha).continuousAt hI).tendsto.comp ht
    change Tendsto (fun n => E x (u (t n) q)) atTop (𝓝 (E x (u a q))) at hh
    simpa only [hEval] using hh
  have hM : 0 ≤ B := (norm_nonneg (u (t 0))).trans (hB _ (ht₁ 0))
  let D := dirichletForget (le_refl 2) ∘L W
  obtain ⟨C,hC⟩ := scalarValue_lipschitz_uniform (mul_nonneg (norm_nonneg D) hM)
  have hLip (n : ℕ) : LipschitzWith C (G (t n)) := by
    have hNorm : ‖D (u (t n) q)‖ ≤ ‖D‖ * B := ((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (u (t n)) q).trans (hB _ (ht₁ n))) (norm_nonneg D)))
    have he : G (t n) = fun x => scalarValue x (D (u (t n) q)) :=
      (dirichletWord_value l (m := 0) (n := 4) (by omega) (u (t n) q)).symm
    rw [he]
    exact hC _ hNorm
  obtain ⟨shift,hs,V,j,hj,hLarge,hLimit⟩ := strongAuxiliary_subsequence_of_nonuniform_value
    (fun n => u (t n)) (u a) (fun n => hB _ (ht₁ n)) hε q l hl
    (fun K hK => locally_uniform_of_tendsto_eval hLip hPt K hK) (fun n => (hBadSeq n).1)
  have hZero := hVacuum (t ∘ j) (shift ∘ j) V (fun n => ht₁ (j n)) (ht.comp hj.tendsto_atTop)
    (hs.comp hj.tendsto_atTop) hLimit k
  change dirichletValue 4 (V q) = 0 at hZero
  rw [hZero, show (⇑(0 : BoundedField) : Function3) = 0 from rfl, spatialDerivative_zero] at hLarge
  exact (not_le_of_gt hε) (by simpa only [Pi.zero_apply, norm_zero] using hLarge)

end QG.Scalar.Geometry.Dirichlet
