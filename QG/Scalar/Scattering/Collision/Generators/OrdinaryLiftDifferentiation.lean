import QG.Scalar.Scattering.Collision.Generators.OrdinaryLiftBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Differentiation under the actual finite lift given local integrable domination. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem regularity_of_derivative_family {U : Set ℝ} (hU : IsOpen U)
    (G : ℕ → ℝ → ℂ) (k : ℕ)
    (hc : ∀ j ≤ k, ContinuousOn (G j) U)
    (hd : ∀ j < k, ∀ t ∈ U, HasDerivAt (G j) (G (j+1) t) t) :
    ContDiffOn ℝ k (G 0) U ∧
      ∀ j ≤ k, Set.EqOn (iteratedDeriv j (G 0)) (G j) U := by
  have hs (l j : ℕ) (hj : j + l ≤ k) : ContDiffOn ℝ l (G j) U := by
    induction l generalizing j with
    | zero =>
      simpa only [Nat.cast_zero, contDiffOn_zero] using hc j (by omega)
    | succ l ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
      refine ⟨fun t ht => (hd j (by omega) t ht).differentiableAt.differentiableWithinAt,
        fun he => by simp at he, ?_⟩
      refine (ih (j+1) (by omega)).congr ?_
      intro t ht
      exact (hd j (by omega) t ht).deriv
  refine ⟨hs k 0 (by omega), ?_⟩
  intro j hj
  induction j with
  | zero => simp [Set.EqOn, iteratedDeriv_zero]
  | succ j ih =>
    intro t ht
    rw [iteratedDeriv_succ]
    have hf : iteratedDeriv j (G 0) =ᶠ[𝓝 t] G j :=
      Filter.mem_of_superset (hU.mem_nhds ht) (fun y hy => ih (by omega) hy)
    exact hf.deriv_eq.trans (hd j (by omega) t ht).deriv

private theorem hasDerivAt_integral_product {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {ν : Measure Y} {μ : Measure Z} [SFinite ν] [SFinite μ]
    {V : Set ℝ} (hV : IsOpen V) {t : ℝ} (ht : t ∈ V) (F F' : ℝ → Y × Z → ℂ)
    (B : Y × Z → ℝ) (hB : Integrable B (ν.prod μ))
    (hMeas : ∀ y ∈ V, AEStronglyMeasurable (F y) (ν.prod μ))
    (hMeas' : AEStronglyMeasurable (F' t) (ν.prod μ))
    (hBound : ∀ᵐ a ∂ν.prod μ, ∀ y ∈ V, ‖F y a‖ ≤ B a)
    (hBound' : ∀ᵐ a ∂ν.prod μ, ∀ y ∈ V, ‖F' y a‖ ≤ B a)
    (hDeriv : ∀ᵐ a ∂ν.prod μ, ∀ y ∈ V, HasDerivAt (fun b => F b a) (F' y a) y) :
    HasDerivAt (fun y => ∫ a, ∫ z, F y (a,z) ∂μ ∂ν) (∫ a, ∫ z, F' t (a,z) ∂μ ∂ν) t := by
  have hInt (y : ℝ) (hy : y ∈ V) : Integrable (F y) (ν.prod μ) :=
    hB.mono' (hMeas y hy) (hBound.mono fun a ha => ha y hy)
  obtain ⟨hInt', h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (hV.mem_nhds ht) (Filter.mem_of_superset (hV.mem_nhds ht) hMeas)
    (hInt t ht) hMeas' hBound' hB hDeriv
  rw [integral_prod _ hInt'] at h
  refine h.congr_of_eventuallyEq (Filter.mem_of_superset (hV.mem_nhds ht) ?_)
  intro y hy
  exact (integral_prod (F y) (hInt y hy)).symm

/-- A local integrable bound for all derivatives of the contracted
integrands lets every derivative pass through the two packet integrals
and the actual finite occupation sum. -/
theorem liftElement_contDiffOn_of_dominated {V : Set ℝ} (hV : IsOpen V)
    (p : Packets x) (M : ℕ → ℝ → BlockLaw) (N k : ℕ) (u v : x.H.E)
    (hDom : ∀ r s n : ℕ, 2 ≤ r → 2 ≤ s → ∀ b : Spins n,
      let μ := (volume : Measure (Shell n)).prod (p.measure r s)
      let F := fun j t (a : Shell n × (Shell r × Shell s)) =>
        contraction (M j t r s) (spectator x u a.1 b) (spectator x v a.1 b) a.2
      ∃ B : Shell n × (Shell r × Shell s) → ℝ, Integrable B μ ∧
        (∀ j ≤ k, ∀ t ∈ V, AEStronglyMeasurable (F j t) μ) ∧
        (∀ j ≤ k, ∀ᵐ a ∂μ, ∀ t ∈ V, ‖F j t a‖ ≤ B a) ∧
        (∀ j ≤ k, ∀ᵐ a ∂μ, ContinuousOn (fun t => F j t a) V) ∧
        (∀ j < k, ∀ᵐ a ∂μ, ∀ t ∈ V, HasDerivAt (fun y => F j y a) (F (j+1) t a) t)) :
    ContDiffOn ℝ k (fun t => liftElement p (M 0 t) N u v) V ∧
      ∀ j ≤ k, Set.EqOn (iteratedDeriv j (fun t => liftElement p (M 0 t) N u v))
        (fun t => liftElement p (M j t) N u v) V := by
  apply regularity_of_derivative_family hV (fun j t => liftElement p (M j t) N u v) k
  · intro j hj
    unfold liftElement
    refine continuousOn_finsetSum _ (fun a _ => continuousOn_finsetSum _ (fun b _ =>
      continuousOn_finsetSum _ (fun n _ => ?_)))
    by_cases h : 2 ≤ a-n ∧ 2 ≤ b-n
    · have : SigmaFinite (p.measure (a-n) (b-n)) := conservation_sigmaFinite (p.coarea _ _ h.1 h.2)
      simp only [lifted, ite_eq_left h]
      refine continuousOn_const.mul (continuousOn_finsetSum _ (fun i _ => ?_))
      obtain ⟨B, hB, hM, hBound, hCont, _⟩ := hDom (a-n) (b-n) n h.1 h.2 i
      let F (t : ℝ) (z : Shell n × (Shell (a-n) × Shell (b-n))) :=
        contraction (M j t (a-n) (b-n)) (spectator x u z.1 i) (spectator x v z.1 i) z.2
      refine (continuousOn_of_dominated (F := F) (hM j hj)
        (fun t ht => (hBound j hj).mono (fun z hz => hz t ht)) hB (hCont j hj)).congr ?_
      intro t ht
      exact (integral_prod _ (hB.mono' (hM j hj t ht) ((hBound j hj).mono
        (fun z hz => hz t ht)))).symm
    · simpa only [lifted, ite_eq_right h] using (continuousOn_const (c := (0 : ℂ)))
  · intro j hj t ht
    unfold liftElement
    refine (HasDerivAt.fun_sum (fun a _ => HasDerivAt.fun_sum (fun b _ =>
      HasDerivAt.fun_sum (fun n _ => ?_))))
    by_cases h : 2 ≤ a-n ∧ 2 ≤ b-n
    · have : SigmaFinite (p.measure (a-n) (b-n)) := conservation_sigmaFinite (p.coarea _ _ h.1 h.2)
      simp only [lifted, ite_eq_left h]
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum (fun i _ => ?_))
      obtain ⟨B, hB, hM, hBound, _, hDiff⟩ := hDom (a-n) (b-n) n h.1 h.2 i
      exact hasDerivAt_integral_product hV ht _ _ B hB (hM j hj.le)
        (hM (j+1) (by omega) t ht) (hBound j hj.le) (hBound (j+1) (by omega)) (hDiff j hj)
    · simpa only [lifted, ite_eq_right h] using hasDerivAt_const t (0 : ℂ)

end QG.Scalar.Scattering
