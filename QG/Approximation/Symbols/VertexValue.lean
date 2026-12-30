import QG.Approximation.Symbols.ReadPhase
import QG.Approximation.Symbols.OrderedList

/-! Identify the ordered table with the true first variation of each allowed contraction after the shaped phase substitution. -/

noncomputable section
open Filter Set MvPolynomial MeasureTheory
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {d g s a b : ℕ} (P : WeightedAxes) {c : Constants} {C : Chart c}

def vertices (c : Constants) (hd : 2 ≤ d) (g s a b : ℕ) :=
  leadingTable P.direction c hd a b (modeColumns g s P.modes)

theorem vertex_value (hd : 2 ≤ d) (ν : Contraction d) (θ : Box a b) (x : Phase (g+s)) :
    eval (realPoint x) (collected (vertices P c hd g s a b ν) θ) =
      (flatIntegral c ν hd (fun _ => liftLabel (P.frameAt g s θ) x) : ℂ) := by
  have h := (flatIntegral c ν hd).map_sum (α := fun _ => Slot g s)
    (fun _ i => phaseCoord x i.coord • P.slot θ i)
  simp only [P.phase_sum,ContinuousMultilinearMap.map_smul_univ,smul_eq_mul] at h
  rw [h,Complex.ofReal_sum,collected_eq,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul,eval_C,map_list_prod,List.map_map,letters,List.map_ofFn,List.prod_ofFn,
    Complex.ofReal_mul,Complex.ofReal_prod,mul_comm]
  simp only [Function.comp_apply,eval_X,realPoint_coord]
  rfl

theorem block_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : E →ₗ[ℝ] Label} (H : PlaneBounds C L)
    (hd : 2 ≤ d) (l : Correction d) (x : E) :
    iteratedFDeriv ℝ d (blockValue C L l) 0 (fun _ => x) / (d.factorial : ℝ) =
      (l.map (fun p => p.1 * flatIntegral c p.2 hd (fun _ => L x))).sum := by
  induction l with
  | nil =>
    change iteratedFDeriv ℝ d (fun _ : E => (0:ℝ)) 0 (fun _ => x) / _ = 0
    rw [iteratedFDeriv_fun_zero]
    simp
  | cons p l ih =>
    let f := fun y => ∫ t, p.2.density C (L y) t
    have hf : AnalyticAt ℝ f 0 := (H.integral p.2 hd).2
    have hu : AnalyticAt ℝ (p.1 • f) 0 := (analyticAt_const (v := p.1)).fun_smul hf
    have he : iteratedFDeriv ℝ d f 0 (fun _ => x) / (d.factorial : ℝ) =
        flatIntegral c p.2 hd (fun _ => L x) := by
      rw [← iteratedDeriv_ray hf]
      exact H.diagonal_coefficient p.2 hd x
    change iteratedFDeriv ℝ d (p.1 • f + blockValue C L l) 0 _ / _ = _
    rw [iteratedFDeriv_add_apply hu.contDiffAt (H.block_analytic l (fun _ _ => hd)).contDiffAt,
      iteratedFDeriv_const_smul_apply hf.contDiffAt,add_apply,
      smul_apply,smul_eq_mul,add_div,mul_div_assoc,ih,he]
    rfl

theorem correction_value (hd : 2 ≤ d) (l : Correction d) (θ : Box a b)
    (H : PlaneBounds C (liftLinear (P.frameAt g s θ))) (x : Phase (g+s)) :
    eval (realPoint x) (collected (evaluation (vertices P c hd g s a b) l) θ) =
      ((iteratedFDeriv ℝ d (blockValue C (liftLinear (P.frameAt g s θ)) l) 0
        (fun _ => x) / (d.factorial : ℝ) : ℝ) : ℂ) := by
  rw [block_diagonal H hd]
  induction l with
  | nil => simp [evaluation,collected_zero]
  | cons p l ih =>
    let u := vertices P c hd g s a b
    change eval _ (collected (p.1 • u p.2 + evaluation u l) θ) = _
    rw [collected_add,collected_smul,map_add,smul_eq_C_mul,map_mul,eval_C]
    unfold u
    rw [vertex_value,ih,List.map_cons,List.sum_cons,Complex.ofReal_add,Complex.ofReal_mul]
    rfl

end QG.Approximation
