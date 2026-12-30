import QG.Scalar.Geometry.Dirichlet.EllipticTestFourier
import QG.Scalar.Geometry.Dirichlet.DirichletInverse

/-! Recovering the weak auxiliary equations from their differentiated tests. -/

noncomputable section
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

/-- Apply the scalar Schwartz operator to each of the eight test components. -/
def ellipticAux (a : TestAux) : TestAux :=
  ((ellipticTest a.1.1, fun i => ellipticTest (a.1.2 i)),
    ellipticTest a.2.1, fun i => ellipticTest (a.2.2 i))

theorem ellipticAux_surjective : Function.Surjective ellipticAux := by
  intro a
  obtain ⟨u, hu⟩ := ellipticTest_surjective a.1.1
  obtain ⟨n, hn⟩ := ellipticTest_surjective a.2.1
  choose Y hY using fun i => ellipticTest_surjective (a.1.2 i)
  choose V hV using fun i => ellipticTest_surjective (a.2.2 i)
  exact ⟨((u, Y), n, V), Prod.ext (Prod.ext hu (funext hY)) (Prod.ext hn (funext hV))⟩

theorem ellipticAux_signed (a : TestAux) :
    (∑ i : Orders 2, (-1 : ℝ) ^ (List.ofFn i.2).length •
      differentiate (List.ofFn i.2) (differentiate (List.ofFn i.2) a)) = ellipticAux a := by
  apply Prod.ext <;> apply Prod.ext
  · simpa only [Prod.fst_sum, Prod.smul_fst, differentiate_apply, ellipticAux]
      using ellipticTest_signed a.1.1
  · funext i
    simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Finset.sum_apply, Pi.smul_apply, differentiate_apply, vectorTestD,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ellipticAux] using ellipticTest_signed (a.1.2 i)
  · simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      differentiate_apply, ellipticAux] using ellipticTest_signed a.2.1
  · funext i
    simpa only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
      differentiate_apply, vectorTestD, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ellipticAux]
      using ellipticTest_signed (a.2.2 i)

/-- A weak residual vanishes if its signed differentiated tests vanish.
The signs are the ones obtained by moving each derivative off the residual
and onto the test function. -/
theorem weakResidual_eq_zero_iff (load : TestAux →ₗ[ℝ] ℝ) :
    load = 0 ↔ ∀ a : TestAux, (∑ i : Orders 2, (-1 : ℝ) ^ (List.ofFn i.2).length *
      load (differentiate (List.ofFn i.2) (differentiate (List.ofFn i.2) a))) = 0 := by
  have he (a : TestAux) : (∑ i : Orders 2, (-1 : ℝ) ^ (List.ofFn i.2).length *
      load (differentiate (List.ofFn i.2) (differentiate (List.ofFn i.2) a))) =
      load (ellipticAux a) := by
    rw [← ellipticAux_signed a, map_sum]
    simp only [map_smul, smul_eq_mul]
  simp_rw [he]
  constructor
  · intro h a
    rw [h, LinearMap.zero_apply]
  · intro h
    apply LinearMap.ext
    intro a
    obtain ⟨b, rfl⟩ := ellipticAux_surjective a
    exact h b

end QG.Scalar.Geometry.Dirichlet
