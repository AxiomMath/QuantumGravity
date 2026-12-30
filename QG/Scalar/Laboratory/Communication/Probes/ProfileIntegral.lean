import QG.ScalarModel.ResolvedStress
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integration of jointly continuous trilinear profile tests over a
common compact spacetime support. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3 Test)

set_option autoImplicit false

/-- Integrating a continuous trilinear kernel with a common compact support
gives a jointly continuous trilinear map. -/
theorem profile_integral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : ℝ × Space3 → Test →ₗ[ℝ] Test →ₗ[ℝ] Test →ₗ[ℝ] E)
    (hc : Continuous (fun q : (Test × Test × Test) × (ℝ × Space3) =>
      K q.2 q.1.1 q.1.2.1 q.1.2.2))
    {C : Set (ℝ × Space3)} (hC : IsCompact C)
    (hz : ∀ p ∉ C, ∀ u v w, K p u v w = 0) :
    ∃ L : Test →ₗ[ℝ] Test →ₗ[ℝ] Test →ₗ[ℝ] E,
      Continuous (fun q : Test × Test × Test => L q.1 q.2.1 q.2.2) ∧
      ∀ u v w, L u v w = ∫ p : ℝ × Space3, K p u v w := by
  let I (u v w : Test) : E := ∫ p : ℝ × Space3, K p u v w
  have hI (u v w : Test) : Integrable (fun p : ℝ × Space3 => K p u v w) := by
    have hSlice : Continuous (fun p : ℝ × Space3 => K p u v w) :=
      hc.comp (continuous_const.prodMk continuous_id :
        Continuous (fun p : ℝ × Space3 => ((u, v, w), p)))
    apply hSlice.integrable_of_hasCompactSupport
    exact exists_compact_iff_hasCompactSupport.mp ⟨C, hC, fun p hp => hz p hp u v w⟩
  let last (u v : Test) : Test →ₗ[ℝ] E :=
    { toFun := I u v
      map_add' := fun w w' => by
        simp only [I, map_add, integral_add (hI u v w) (hI u v w')]
      map_smul' := fun t w => by
        simp only [I, map_smul, RingHom.id_apply, integral_smul] }
  let second (u : Test) : Test →ₗ[ℝ] Test →ₗ[ℝ] E :=
    { toFun := last u
      map_add' := fun v v' => LinearMap.ext fun w => by
        change I u (v + v') w = I u v w + I u v' w
        simp only [I, map_add, LinearMap.add_apply, integral_add (hI u v w) (hI u v' w)]
      map_smul' := fun t v => LinearMap.ext fun w => by
        change I u (t • v) w = t • I u v w
        simp only [I, map_smul, LinearMap.smul_apply, integral_smul] }
  let L : Test →ₗ[ℝ] Test →ₗ[ℝ] Test →ₗ[ℝ] E :=
    { toFun := second
      map_add' := fun u u' => LinearMap.ext fun v => LinearMap.ext fun w => by
        change I (u + u') v w = I u v w + I u' v w
        simp only [I, map_add, LinearMap.add_apply, integral_add (hI u v w) (hI u' v w)]
      map_smul' := fun t u => LinearMap.ext fun v => LinearMap.ext fun w => by
        change I (t • u) v w = t • I u v w
        simp only [I, map_smul, LinearMap.smul_apply, integral_smul] }
  refine ⟨L, ?_, fun _ _ _ => rfl⟩
  change Continuous (fun q : Test × Test × Test => ∫ p : ℝ × Space3, K p q.1 q.2.1 q.2.2)
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support
    (f := fun (q : Test × Test × Test) p => K p q.1 q.2.1 q.2.2)
    hC hc.continuousOn (fun q p _ hp => hz p hp q.1 q.2.1 q.2.2)

end QG.Scalar.Measurements.Laboratory
