import QG.Scalar.Geometry.Dirichlet.ResidualLinear
import QG.Scalar.Geometry.Dirichlet.DirichletRiesz

/-! Injectivity of the physical constraint derivative on conformal and
longitudinal Dirichlet corrections near the vacuum. -/

noncomputable section
open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000

local instance auxiliaryNormed : NormedAddCommGroup (Auxiliary 2) := inferInstance
local instance auxiliarySpace : NormedSpace ℝ (Auxiliary 2) := inferInstance
local instance dualNormed : NormedAddCommGroup (Auxiliary 2 →L[ℝ] ℝ) := inferInstance
local instance dualSpace : NormedSpace ℝ (Auxiliary 2 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 2400000

private def readConstraint (c : Constants) :
    (Auxiliary 2 →L[ℝ] ℝ) →L[ℝ] Potential 2 :=
  ContinuousLinearMap.fst ℝ (Potential 2) (Potential 2) ∘L flatInverse c 2

private theorem readConstraint_zero (c : Constants) (L : Auxiliary 2 →L[ℝ] ℝ)
    (h : ∀ a : TestAux, compactAux a → a.1 = 0 → L (includeAux 2 a) = 0) :
    readConstraint c L = 0 := by
  let P := representFunctional 2 L
  let f : Auxiliary 2 →L[ℝ] Auxiliary 2 :=
    ContinuousLinearMap.inr ℝ (Potential 2) (Potential 2) ∘L
      ContinuousLinearMap.snd ℝ (Potential 2) (Potential 2)
  have hf (a : TestAux) (ha : compactAux a) :
      f (includeAux 2 a) = includeAux 2 (0, a.2) := by
    simp only [f, includeAux_apply, Prod.fst_zero, Prod.snd_zero, map_zero]
    rfl
  have hK (a : TestAux) (ha : compactAux a) : compactAux (0, a.2) := by
    intro g hg
    simp only [testAux, auxFields, Prod.fst_zero, Prod.snd_zero,
      List.mem_append, List.mem_cons, List.mem_ofFn', Set.mem_range, Pi.zero_apply,
      List.not_mem_nil, or_false, FunLike.coe_zero] at hg
    rcases hg with ((rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩
    · exact ha _ (by simp [testAux, auxFields])
    · exact ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩
    · apply ha
      simp only [testAux, auxFields, List.mem_append, List.mem_cons, List.mem_ofFn',
        Set.mem_range, List.not_mem_nil, or_false]
      exact Or.inr ⟨j,rfl⟩
  have hz : ∀ a : Auxiliary 2, L (f a) = 0 := by
    intro a
    refine (dense_includeCompactAux 2).induction_on a
      (isClosed_eq (L.continuous.comp f.continuous) continuous_const) ?_
    intro b
    rw [hf b.val b.property]
    exact h _ (hK b.val b.property) rfl
  have hu : P.2.1 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have he := (pairing_represent L (0, P.2.1, 0)).trans (hz (0, P.2.1, 0))
    simpa only [P, pairing, Prod.fst_zero, Prod.snd_zero, inner_zero_right,
      zero_add, add_zero] using he
  have hv : P.2.2 = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have he := (pairing_represent L (0, 0, P.2.2)).trans (hz (0, 0, P.2.2))
    simpa only [P, pairing, Prod.fst_zero, Prod.snd_zero, inner_zero_right,
      zero_add, add_zero] using he
  change ((flatOperator c 2).symm P).1 = 0
  rw [flatOperator_inverse, hu, hv]
  simp

private theorem continuousAt_comp_fixed {A B C D X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace X] {f : X → B →L[ℝ] C} {x : X} (h : ContinuousAt f x)
    (L : C →L[ℝ] D) (R : A →L[ℝ] B) :
    ContinuousAt (fun z => (L ∘L f z) ∘L R) x :=
  (continuousAt_const.clm_comp h).clm_comp continuousAt_const

/-- The potential block is injective on the same order-two Dirichlet norms
for all base points in one neighborhood of the vacuum. Vanishing only
against compact lapse and shift tests is sufficient. -/
theorem constraintTangentInverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : Constants) (F : X × Auxiliary 2 → Auxiliary 2 →L[ℝ] ℝ)
    (hAn : AnalyticAt ℝ F 0)
    (hFlat : ∀ x : X, ∀ a b : TestAux,
      fderiv ℝ F 0 (x, includeAux 2 a) (includeAux 2 b) =
        ∑ i : Orders 2, hilbertForm c (differentiate (List.ofFn i.2) a)
          (differentiate (List.ofFn i.2) b)) :
    ∃ r > 0, ∀ z : X × Auxiliary 2, ‖z‖ < r → ∀ u : Potential 2,
      (∀ a : TestAux, compactAux a → a.1 = 0 →
        fderiv ℝ F z (0, u, 0) (includeAux 2 a) = 0) → u = 0 := by
  let E := readConstraint c
  let e : Potential 2 →L[ℝ] X × Auxiliary 2 :=
    ContinuousLinearMap.inr ℝ X (Auxiliary 2) ∘L
      ContinuousLinearMap.inl ℝ (Potential 2) (Potential 2)
  let D := fun z => (E ∘L fderiv ℝ F z) ∘L e
  have hD : D 0 = ContinuousLinearMap.id ℝ (Potential 2) := by
    apply ContinuousLinearMap.ext
    intro u
    have H (a : Auxiliary 2) : flatInverse c 2 (fderiv ℝ F 0 ((0 : X), a)) = a := by
      refine (dense_aux 2).induction_on a (isClosed_eq (by fun_prop) continuous_id) ?_
      intro b
      exact (flatInverse_iff c _ _).mpr fun q =>
        (hFlat 0 b q).trans (flatOperator_test c 2 b q).symm
    change (flatInverse c 2 (fderiv ℝ F 0 ((0 : X), u, 0))).1 = u
    rw [H]
  have hCont : ContinuousAt D 0 := by
    have hC : ContDiffAt ℝ 1 F 0 := hAn.contDiffAt
    have hc : ContinuousAt (fderiv ℝ F) 0 := hC.continuousAt_fderiv one_ne_zero
    exact continuousAt_comp_fixed (A := Potential 2) (B := X × Auxiliary 2)
      (C := Auxiliary 2 →L[ℝ] ℝ) (D := Potential 2) hc E e
  have hNear : ∀ᶠ z in 𝓝 (0 : X × Auxiliary 2), ‖D z - D 0‖ < 1 := by
    have hBall : ∀ᶠ z in 𝓝 (0 : X × Auxiliary 2), D z ∈ Metric.ball (D 0) 1 :=
      hCont.tendsto.eventually (Metric.ball_mem_nhds (D 0) zero_lt_one)
    exact hBall.mono fun z hz => (dist_eq_norm (D z) (D 0)) ▸ hz
  obtain ⟨r, hr, hn⟩ := Metric.eventually_nhds_iff.mp hNear
  refine ⟨r, hr, fun z hz u hu => ?_⟩
  have hZero : D z u = 0 := readConstraint_zero c _ hu
  have hApply : (D z - D 0) u = -u := by
    simp only [sub_apply, hZero, hD, ContinuousLinearMap.id_apply, zero_sub]
  have hNorm := (D z - D 0).le_opNorm u
  rw [hApply, norm_neg] at hNorm
  have hSmall := hn (y := z) (by rwa [dist_zero_right])
  by_contra hne
  have hlt := mul_lt_mul_of_pos_right hSmall (norm_pos_iff.mpr hne)
  rw [one_mul] at hlt
  exact (not_lt_of_ge hNorm) hlt

end QG.Scalar.Geometry.Dirichlet
