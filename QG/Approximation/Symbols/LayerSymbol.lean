import QG.Approximation.Symbols.JetFrame
import QG.Approximation.Symbols.BoxPolynomial
import QG.Approximation.Symbols.VertexValue
import QG.Cutoffs.Entire

/-! A triangular identity for the solved coefficients. At order d we subtract the full solved layer of the previous series, including all the higher variations of its earlier arities. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s a b d : ℕ} {c : Constants} (P : WeightedAxes) (C : Chart c) (β : Series)

def layerSymbol (g s d : ℕ) (θ : Box a b) :=
  symbol (Cutoffs.restriction C β (P.frameAt g s θ) d)

theorem layer_homogeneous (d : ℕ) (θ : Box a b) :
    (layerSymbol P C β g s d θ).IsHomogeneous d :=
  HomogeneousList.symbol_homogeneous (p := Cutoffs.restriction C β (P.frameAt g s θ) d)
    (fun _ h => homogeneous_degree _ h)

theorem jetSymbol_succ (d : ℕ) (θ : Box a b)
    (H : PlaneBounds C (liftLinear (P.frameAt g s θ))) :
    jetSymbol P C β g s (d+1) θ =
      jetSymbol P C β g s d θ + layerSymbol P C β g s (d+1) θ := by
  unfold jetSymbol
  rw [jetList_succ H,symbol_append]
  rfl

theorem component_jet (d : ℕ) (θ : Box a b) (H : PlaneBounds C (liftLinear (P.frameAt g s θ))) :
    homogeneousComponent d (jetSymbol P C β g s d θ) = layerSymbol P C β g s d θ := by
  cases d with
  | zero => exact homogeneousComponent_eq_self (layer_homogeneous P C β _ θ)
  | succ d =>
    rw [jetSymbol_succ P C β d θ H,map_add,
      homogeneousComponent_eq_zero _ _ (Nat.lt_succ_of_le (jetSymbol_degree P C β g s d θ)),
      zero_add,homogeneousComponent_eq_self (layer_homogeneous P C β _ θ)]

theorem jetSymbol_agree {β' : Series} (h : AgreesThrough d β'.coeff β.coeff) (θ : Box a b) :
    jetSymbol P C β' g s d θ = jetSymbol P C β g s d θ := by
  unfold jetSymbol jetList
  rw [germ_prefix h]

theorem layer_agree {β' : Series} (h : AgreesThrough d β'.coeff β.coeff) (θ : Box a b) :
    layerSymbol P C β' g s d θ = layerSymbol P C β g s d θ := by
  unfold layerSymbol Cutoffs.restriction
  rw [germ_prefix h]

theorem layer_update {β' : Series} (hd : 2 ≤ d+1) (h : AgreesThrough d β'.coeff β.coeff)
    (ho : β.coeff (d+1) = []) (θ : Box a b)
    (H : PlaneBounds C (liftLinear (P.frameAt g s θ))) :
    layerSymbol P C β' g s (d+1) θ = layerSymbol P C β g s (d+1) θ +
      collected (evaluation (vertices P c hd g s a b) (β'.coeff (d+1))) θ := by
  let B := P.frameAt g s θ
  let L := liftLinear B
  let l := β'.coeff (d+1)
  let u := fun x => β.germ C (d+1) (L x)
  let v := fun x => β'.germ C (d+1) (L x)
  have step (b : Series) : (fun x => b.germ C (d+1) (L x)) =
      (fun x => b.germ C d (L x)) + blockValue C L (b.coeff (d+1)) := by
    funext x
    rw [Pi.add_apply,Series.germ,Finset.sum_range_succ,← add_assoc]
    rfl
  have he : v = u + blockValue C L l := by
    unfold v u
    rw [step,step β,germ_prefix h,ho]
    rw [show blockValue C L ([] : Correction (d+1)) = 0 from rfl,add_zero]
  have hu : AnalyticAt ℝ u 0 := H.restriction β _
  have hv : AnalyticAt ℝ v 0 := H.restriction β' _
  apply phase_ext
  intro x
  change eval (realPoint x) (symbol (homogeneous v (d+1))) =
    eval _ (symbol (homogeneous u (d+1)) + _)
  rw [map_add,eval_symbol,eval_symbol,homogeneous_real hv,homogeneous_real hu,
    iteratedDeriv_ray hv,iteratedDeriv_ray hu,correction_value P hd _ θ H,he,
    iteratedFDeriv_add_apply hu.contDiffAt (H.block_analytic l (fun _ _ => hd)).contDiffAt,
    add_apply,add_div,Complex.ofReal_add]

end QG.Approximation
