import QG.Oscillator.WallFamily
import QG.Geometry.Constraints.SchwartzGerm
import QG.Geometry.Hamiltonian.SolvedPlanes

/-! Solved jets and actual ground choices for moving finite frames.
All operators use the same Lebesgue coordinates throughout the family. -/

noncomputable section
open MeasureTheory
namespace QG.Oscillator
open ScalarModel QG.Geometry

variable {c : Constants} {g s d : ℕ} {X : Type*} [TopologicalSpace X]
    {B : X → Resolution g s}

private theorem continuous_lift_frame (hB : ∀ i, Continuous fun x => (B x).frame i)
    (v : Phase (g+s)) : Continuous fun x => liftLinear (B x) v := by
  change Continuous fun x => liftLabel (B x) v
  exact (continuous_finsetSum Finset.univ fun i _ =>
    (continuous_const (y := v.1 i)).smul (hB i)).prodMk
    (continuous_finsetSum Finset.univ fun i _ => (continuous_const (y := v.2 i)).smul (hB i))

/-- A fixed arity cutoff includes all earlier arities at the current Taylor orders.
The frames may vary in the full Schwartz topology. -/
theorem jet_family (C : Chart c) (b : Series) (d : ℕ)
    (hB : ∀ i, Continuous fun x => (B x).frame i) :
    SymbolFamily (fun x => symbol (jetList C b (B x) d)) := by
  obtain ⟨_,hg⟩ := (series_germ_eventually C b d).exists
  let F (x : X) (y : Phase (g+s)) := b.germ C d (liftLinear (B x) y)
  have layer (k : ℕ) : SymbolFamily (fun x => symbol (homogeneous (F x) k)) := by
    obtain ⟨A,hA⟩ := hg.mixed k
    let v (a : Fin k → Variable (g+s)) (i : Fin k) := phaseBasis (a i)
    let p (a : Fin k → Variable (g+s)) : PhasePoly (g+s) :=
      ((List.ofFn a).map MvPolynomial.X).prod
    let t (a : Fin k → Variable (g+s)) (x : X) :=
      iteratedFDeriv ℝ k (F x) 0 (v a) / (k.factorial : ℝ)
    have ht (a) : Continuous (t a) := by
      have he (x) : t a x = A (fun i => liftLinear (B x) (v a i)) / (k.factorial : ℝ) :=
        congrArg (· / (k.factorial : ℝ)) (hA (liftLinear (B x)) (v a))
      rw [funext he]
      exact (A.cont.comp (continuous_pi fun i => continuous_lift_frame hB (v a i))).div_const _
    have he : (fun x => symbol (homogeneous (F x) k)) =
        fun x => ∑ a, (t a x : ℂ) • p a := by
      funext x
      simp only [symbol, homogeneous, List.map_map, Function.comp_apply, Finset.sum_map_toList,
        MvPolynomial.smul_eq_C_mul, p, t, v]
    rw [he]
    exact SymbolFamily.sum _ (fun a x => (t a x : ℂ) • p a)
      (fun a _ => .term _ (Complex.continuous_ofReal.comp (ht a)))
  suffices ∀ k, SymbolFamily (fun x => symbol (taylorList (F x) k)) from this (d+1)
  intro k
  induction k with
  | zero => exact .const _
  | succ k ih =>
    have he (x) : symbol (taylorList (F x) (k+1)) =
        symbol (taylorList (F x) k) + symbol (homogeneous (F x) k) := by
      simp only [taylorList, symbol, List.map_append, List.sum_append]
    simp_rw [he]
    exact ih.add (layer k)

/-- At fixed even degree, vary the frame and wall strength together. A measurable
reference may vanish or become orthogonal to the minimizing space. -/
theorem solved_family [MeasurableSpace X] [OpensMeasurableSpace X] {H : Hilbert}
    (C : Chart c) (b : Series) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) (hn : 0 < g+s) (hd : Even d)
    (hB : ∀ i, Continuous fun x => (B x).frame i)
    {w : X → Wall} (hw : Continuous w) {r : X → H.E} (hr : StronglyMeasurable r) :
    ∃ A : X → ScalarModel.Oscillator H c.hbar g s,
      (∀ x, FiniteModel c.quantum (B x) U b d (w x) (jetList C b (B x) d) (r x) (A x) ∧
        ChosenGround c.quantum U (r x) (A x) ∧ FiniteLaw C b d (w x) (A x)) ∧
      Continuous (fun x => ScalarModel.resolvent (A x)) ∧ Measurable (fun x => (A x).bottom) ∧
      StronglyMeasurable (fun x => (A x).dyn.S.vacuum) := by
  choose A hA hground using fun x => selected_model c.quantum (B x) U hn b hd (w x)
    (jetList C b (B x) d) (fun _ h => jetList_degree h) (r x)
  have hq := jet_family C b d hB
  have ht : Continuous (fun x => (w x).val * b.wall d) :=
    (continuous_subtype_val.comp hw).mul continuous_const
  have hl (x) := (hA x).wall
  exact ⟨A,fun x => ⟨hA x,hground x,(hA x).law (chart_jets C b (B x) d)⟩,
    continuous_wall_resolvent hl hq ht,measurable_wall_ground hl hq ht hr hground⟩

end QG.Oscillator
