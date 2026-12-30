import QG.Cutoffs.PaddedFloor
import QG.Cutoffs.UniformJets
import QG.Cutoffs.BoxOutputs
import QG.Cutoffs.RadialData
import QG.Geometry.Hamiltonian.SolvedPlanes

/-! The finite inputs to the all-site comparison. Use the cheap representatives of the
solved homogeneous layers. Only their values and polynomial actions have to coincide with
the Taylor lists. -/

noncomputable section
open Filter
open scoped InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Construction Oscillator QG.Geometry QG.Approximation

variable {c : Constants} {p : Plan c} {q : Degrees} {r : References p}

structure PaddedData (p : Plan c) (q : Degrees) (r : References p) : Prop where
  stages : PaddedStages p q r
  wall : WallFits q r p.series.wall
  prices : BlockPrices p q

namespace PaddedData

variable (D : PaddedData p q r)

def visits : Visits p := D.stages.visits D.wall

def layers : ∀ a, Layers p a :=
  (D.stages.layers (fun _ => plane_bounds p.chart _) D.prices).choose

def direct : RadialData p := ⟨D.visits,D.layers⟩

theorem ground (a : Site) :
    let L := D.direct.regulator.law a none
    L.bottom ∈ Set.Icc (r a).κ (r a).limit ∧ L.dyn.simple ∧
    7 / 8 ≤ ‖groundProjection L.dyn (refVector r a)‖ ^ 2 ∧
    0 < (⟪refVector r a,L.dyn.S.vacuum⟫_ℂ).re ∧
    ∀ v y, Graph L.dyn.energy.operator v y → ⟪v,L.dyn.S.vacuum⟫_ℂ = 0 →
      (7 * (r a).Δ / 8) * ‖v‖ ^ 2 ≤ (⟪v,y⟫_ℂ).re := by
  have ht := (D.direct.limits a).1
  refine ⟨⟨bottom_floor ht,ht.cap⟩,ht.simple,ht.projectionBound,?_,fun _ _ => ht.separated⟩
  have he := ht.phase (D.direct.model a).phase
  exact lt_of_lt_of_eq (norm_pos_iff.mpr ht.projectionNe)
    ((congrArg Complex.re he).trans (Complex.ofReal_re _)).symm

variable (A : Counts) {j : ℕ}

def family (θ : Shape j × Shape j) : Expansion (A.g+A.s) :=
  (D.layers (boxSite A.hg A.hs θ)).series

theorem uniformPrices (j : ℕ) : UniformPrices q (D.family A (j := j)) := by
  have hp := (D.stages.layers (fun _ => plane_bounds p.chart _) D.prices).choose_spec
  have hJ (i : ℕ) : i+1 ≤ q.J i := by
    induction i with
    | zero => exact (show 1 ≤ 4 by decide).trans q.first
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (q.increasing (Nat.lt_succ_self _)))
  filter_upwards [eventually_ge_atTop (max A.index j)] with i hi θ
  refine le_trans (Finset.sum_le_sum ?_) ((sum_dyadic (q.J i) (q.J (i+1)+1)).trans
    (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (hJ i)))
  intro d hd
  let a := boxSite A.hg A.hs θ
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (price_factorial c.quantum (p.coordinates a) d)
    (coeffNorm_nonneg _)).trans (hp i d (q.mem_block.mp hd).1 a (le_of_max_le_left hi)
      ((boxSite_mem _ _ θ).mono (Nat.le_succ_of_le (le_of_max_le_right hi))))

theorem derivatives (j k : ℕ) (R : ℝ) (hR : 0 < R) :
    TendstoUniformly (fun d (z : (Shape j × Shape j) ×
      ↥(Metric.closedBall (0 : ComplexPoint (A.g+A.s)) R)) =>
      iteratedFDeriv ℂ k (polynomialValue
        (jetList p.chart p.series (p.basis (boxSite A.hg A.hs z.1)) d)) z.2)
      (fun z => iteratedFDeriv ℂ k (D.family A z.1).series.sum z.2) atTop := by
  have he (d) (θ : Shape j × Shape j) : polynomialValue ((D.family A θ).jet d) =
      polynomialValue (jetList p.chart p.series (p.basis (boxSite A.hg A.hs θ)) d) :=
    jet_unique ((D.layers (boxSite A.hg A.hs θ)).jets d) (jetList_spec (p.analytic _) d)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp
    ((D.uniformPrices A j).derivatives k R hR) ε hε] with d hd z
  have ht := hd z
  rw [he] at ht
  exact ht

end PaddedData
end QG.Cutoffs
