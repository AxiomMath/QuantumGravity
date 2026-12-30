import QG.Scalar.Geometry.Dirichlet.DirichletRiesz
import QG.Geometry.Constraints.AnalyticSolve
import QG.Geometry.Constraints.BranchRadius

/-! Local inversion on the completed spaces using only test identities
for the vacuum derivative. The free part of that derivative vanishes by
the transverse and trace conditions in the application. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry
namespace Dirichlet
open ScalarModel QG.Geometry

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem analytic_zero_graph {F : X × Y → Z} (A : Z →L[ℝ] Y)
    (hA : ∀ u, A u = 0 ↔ u = 0)
    (ha : AnalyticAt ℝ F 0) (h0 : F 0 = 0)
    (hd : ∀ p, A (fderiv ℝ F 0 p) = p.2) :
    ∃ w : X → Y, w 0 = 0 ∧ AnalyticAt ℝ w 0 ∧ HasFDerivAt w (0 : X →L[ℝ] Y) 0 ∧
      (∀ᶠ x in 𝓝 0, F (x, w x) = 0) ∧
      ∀ᶠ p : X × Y in 𝓝 0, F p = 0 → p.2 = w p.1 := by
  let G := fun p : X × Y => p.2 - A (F p)
  have hg : AnalyticAt ℝ G 0 := analyticAt_snd.sub ((A.analyticAt _).comp ha)
  have hz : G 0 = 0 := by simp [G, h0]
  have he : A.comp (fderiv ℝ F 0) = ContinuousLinearMap.snd ℝ X Y :=
    ContinuousLinearMap.ext hd
  have hgd : HasFDerivAt G (0 : X × Y →L[ℝ] Y) 0 := by
    have h := (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.sub
      (A.hasFDerivAt.comp 0 ha.differentiableAt.hasFDerivAt)
    rwa [he, sub_self] at h
  obtain ⟨w, hw, han, heq, hu⟩ := analytic_fixed_point hg hz hgd
  have hfix (p : X × Y) : G p = p.2 ↔ F p = 0 := by
    rw [← hA, show G p = p.2 - A (F p) from rfl, sub_eq_self]
  refine ⟨w, hw, han, ?_, heq.mono fun x h => (hfix _).mp h, ?_⟩
  · let P := fun z => (z, w z)
    have hP : AnalyticAt ℝ P 0 := analyticAt_id.prod han
    have hP₀ : P 0 = 0 := Prod.ext rfl hw
    rw [← hP₀] at hgd
    have h := hgd.comp 0 hP.differentiableAt.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h
    exact h.congr_of_eventuallyEq (show G ∘ P =ᶠ[𝓝 0] w from heq).symm
  · exact hu.mono fun p h hp => h ((hfix p).mpr hp)

omit [CompleteSpace X] [NormedSpace ℝ Z] in
private theorem graph_radius {F : X × Y → Z} {w : X → Y}
    (h0 : w 0 = 0) (ha : AnalyticAt ℝ w 0) (hd : HasFDerivAt w (0 : X →L[ℝ] Y) 0)
    (hs : ∀ᶠ x in 𝓝 0, F (x, w x) = 0)
    (hu : ∀ᶠ p : X × Y in 𝓝 0, F p = 0 → p.2 = w p.1) :
    ∃ r > (0 : ℝ), ∃ d > (0 : ℝ), ∃ K > (0 : ℝ), ∀ x, ‖x‖ < r →
      AnalyticAt ℝ w x ∧ ‖w x‖ < d ∧ ‖w x‖ ≤ K * ‖x‖ ^ 2 ∧
      ∀ a, ‖a‖ < d → (F (x, a) = 0 ↔ a = w x) := by
  obtain ⟨d, hd', huniq⟩ := Metric.eventually_nhds_iff.mp hu
  obtain ⟨K, hK, hb⟩ := (analytic_quadratic ha h0 hd).exists_pos
  have hw : ∀ᶠ x in 𝓝 0, ‖w x‖ < d :=
    ha.continuousAt.norm.tendsto.eventually_lt_const (by simpa [h0] using hd')
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (hw.and (hb.bound.and hs)))
  refine ⟨min r d, lt_min hr hd', d, hd', K, hK, fun x hx => ?_⟩
  obtain ⟨hrx, hdx⟩ := lt_min_iff.mp hx
  obtain ⟨ha', hw', hb', hs'⟩ := h (y := x) (by rwa [dist_zero_right])
  refine ⟨ha', hw', by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb', fun a had => ?_⟩
  have hda : dist (x,a) 0 < d := by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hdx, had⟩
  exact ⟨huniq hda, fun he => he.symm ▸ hs'⟩

variable {s : ℕ}

/-- Solving a differentiated stationary equation with the canonical vacuum
derivative. Its linearization need only be checked on the dense Schwartz
tests on both sides. The same positive uniqueness radius works for all x. -/
theorem solve_near_vacuum (c : Constants)
    (F : X × Auxiliary s → Auxiliary s →L[ℝ] ℝ)
    (ha : AnalyticAt ℝ F 0) (h0 : F 0 = 0)
    (hd : ∀ x : X, ∀ a b : TestAux,
      fderiv ℝ F 0 (x, includeAux s a) (includeAux s b) =
        ∑ i : Orders s, hilbertForm c (differentiate (List.ofFn i.2) a)
          (differentiate (List.ofFn i.2) b)) :
    ∃ w : X → Auxiliary s, w 0 = 0 ∧ HasFDerivAt w (0 : X →L[ℝ] Auxiliary s) 0 ∧
      ∃ r > (0 : ℝ), ∃ d > (0 : ℝ), ∃ K > (0 : ℝ), ∀ x, ‖x‖ < r →
        AnalyticAt ℝ w x ∧ ‖w x‖ < d ∧ ‖w x‖ ≤ K * ‖x‖ ^ 2 ∧
        ∀ a, ‖a‖ < d → (F (x, a) = 0 ↔ a = w x) := by
  have hd' (p : X × Auxiliary s) : flatInverse c s (fderiv ℝ F 0 p) = p.2 := by
    obtain ⟨x, a⟩ := p
    let G := fun u : Auxiliary s => flatInverse c s (fderiv ℝ F 0 (x, u))
    have hg : Continuous G := by unfold G; fun_prop
    have he : G = id := by
      apply (dense_aux s).equalizer hg continuous_id
      funext u
      exact (flatInverse_iff c _ _).mpr fun b =>
        (hd x u b).trans (flatOperator_test c s u b).symm
    exact congrFun he a
  obtain ⟨w, hw, han, hflat, hs, hu⟩ :=
    analytic_zero_graph (flatInverse c s) (flatInverse_zero_iff c) ha h0 hd'
  exact ⟨w, hw, hflat, graph_radius hw han hflat hs hu⟩

end Dirichlet
end QG.Scalar.Geometry
