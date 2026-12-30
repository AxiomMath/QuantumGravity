import QG.Approximation.Symbols.ReadPhase
import QG.Approximation.Symbols.Reflection
import QG.Geometry.Constraints.SchwartzGerm

/-! The total jet on each shaped prefix. Evaluating on phases avoids differentiating the
dependence of a chosen basis on the shape parameters. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s a b d : ℕ} {c : Constants}

theorem symbol_re (p : SymbolPoly (g+s)) (m : Variable (g+s) →₀ ℕ) :
    (((symbol p).coeff m).re : ℂ) = (symbol p).coeff m := by
  have he : MvPolynomial.map (starRingEnd ℂ) (symbol p) = symbol p := by
    induction p with
    | nil => simp [symbol]
    | cons a p ih =>
      rw [symbol_cons,map_add,ih,map_mul,map_C,map_list_prod]
      simp [List.map_map,Function.comp_def]
  apply Complex.conj_eq_iff_re.mp
  simpa only [coeff_map] using congrArg (fun A : PhasePoly (g+s) => A.coeff m) he

theorem WeightedAxes.act_part (P : WeightedAxes) (e : Parity) (θ : Box a b)
    (z : Variable (g+s) → ℂ) (f : ℂ → ℝ) (hf : ∀ u, f (-u) = -f u) :
    e.act (part (P.frameAt g s θ) f z) =
      part (P.frameAt g s θ) f (fun i => signs g s e i * z i) := by
  rw [← P.part_sum,← P.part_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,P.act_slot,signs_coord,Parity.sign]
  rw [smul_smul]
  split <;> simp [hf]

theorem WeightedAxes.pure_part (P : WeightedAxes) {q : Bool} {θ η : Box a b}
    (h : sameShape q θ η) (z : Variable (g+s) → ℂ) (f : ℂ → ℝ) (hf : f 0 = 0) :
    part (P.frameAt g s θ) f (fun i => keep g s q i * z i) =
      part (P.frameAt g s η) f (fun i => keep g s q i * z i) := by
  rw [← P.part_sum,← P.part_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [keep_coord]
  split
  · rename_i hi
    rw [P.same_slot i (hi.symm ▸ h)]
  rw [zero_mul,hf,zero_smul,zero_smul]

variable (P : WeightedAxes) (C : Chart c) (β : Series) (g s : ℕ)

def jetSymbol (d : ℕ) (θ : Box a b) : PhasePoly (g+s) :=
  symbol (jetList C β (P.frameAt g s θ) d)

theorem jetSymbol_degree (d : ℕ) (θ : Box a b) :
    (jetSymbol P C β g s d θ).totalDegree ≤ d :=
  symbol_degree fun _ h => jetList_degree h

theorem jetSymbol_even (d : ℕ) (θ : Box a b)
    (h : PlaneBounds C (liftLinear (P.frameAt g s θ))) (e : Parity) :
    diagonalMap (signs g s e) (jetSymbol P C β g s d θ) = jetSymbol P C β g s d θ := by
  have hj := jetList_spec (analytic_data h β) d
  apply MvPolynomial.funext
  intro z
  rw [diagonal_eval,jetSymbol,eval_symbol,eval_symbol]
  exact (e.jet hj hj (P.act_part e θ z _ Complex.neg_re) (P.act_part e θ z _ Complex.neg_im)).symm

theorem jetSymbol_pure (d : ℕ) (θ η : Box a b) (q : Bool) (hq : sameShape q θ η)
    (h : ∀ θ : Box a b, PlaneBounds C (liftLinear (P.frameAt g s θ))) :
    diagonalMap (keep g s q) (jetSymbol P C β g s d θ) =
      diagonalMap (keep g s q) (jetSymbol P C β g s d η) := by
  have hj θ := jetList_spec (analytic_data (h θ) β) d
  apply MvPolynomial.funext
  intro z
  rw [diagonal_eval,diagonal_eval,jetSymbol,jetSymbol,eval_symbol,eval_symbol]
  exact jet_restrict (hj θ) (hj η) (P.pure_part hq z _ rfl) (P.pure_part hq z _ rfl)

theorem jetSymbol_family (d : ℕ)
    (h : ∀ θ : Box a b, PlaneBounds C (liftLinear (P.frameAt g s θ))) :
    SymbolFamily (jetSymbol (a := a) (b := b) P C β g s d) := by
  apply family_real (jetSymbol_degree P C β g s d)
  intro x
  have he (θ : Box a b) :
      eval (realPoint x) (jetSymbol P C β g s d θ) =
      ((∑ k ∈ Finset.range (d+1), rayCoeff k (fun t : ℝ =>
        β.germ C d (t • liftLabel (P.frameAt g s θ) x))) : ℝ) := by
    rw [jetSymbol,eval_symbol,jetList_spec (analytic_data (h θ) β) d x]
    have hl (t : ℝ) : liftLabel (P.frameAt g s θ) (t • x) =
        t • liftLabel (P.frameAt g s θ) x := map_smul (liftLinear _) _ _
    simp only [hl,rayCoeff]
  simp_rw [he]
  exact Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
    (series_ray_continuous C β d k).comp (P.continuous_lift x))

end QG.Approximation
