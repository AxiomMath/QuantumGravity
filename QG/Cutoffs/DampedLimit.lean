import QG.Cutoffs.RightLimit
import QG.Cutoffs.RootLimits
import QG.Cutoffs.OrderDerivative

/-! Positive right exponent, with free strength, all graph orders
and compact sets of labels, directions, real increments and dates.
Split off half the exponent only after bounding the full word. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator

variable {c : Constants} {p : Plan c} {n : ℕ} {K : Set (Sample n)}
    {H : Hilbert} {ι : Type} {l : Filter ι} {X : ι → Products H} {Y : Products H}

theorem uniformOpImages (L : Terms n)
    (h : ∀ w, TendstoUniformlyOn (fun i => X i n w) (Y n w) l K) :
    TendstoUniformlyOn (fun i => combineOp (X i) L) (combineOp Y L) l K := by
  induction L with
  | nil =>
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => .of_forall fun i z _ => ?_
    simpa [combineOp] using hε
  | cons a L ih =>
    rcases a with ⟨d,w⟩
    have he (V : Products H) : combineOp V ((d,w) :: L) =
        fun z => d • V n w z + combineOp V L z := by funext; simp [combineOp]
    simp only [he]
    exact ((uniformContinuous_const_smul d).comp_tendstoUniformlyOn (h w)).add ih

namespace RadialData

variable (I : RadialData p) (a : Site) (β : Decay) (k : ℕ)

theorem dampedLimit (w : Mixed n) (hK : IsCompact K) :
    TendstoUniformlyOn (fun m => I.visits.damped a m β k n w)
      (I.damped a β k n w) (degreeTail a p.series) K := by
  let _ := degreeNonempty a p.series
  let γ : Decay := ⟨β.val / 2,half_pos β.property⟩
  have hlt : γ.val < β.val := half_lt_self β.property
  obtain ⟨C,_,hc⟩ := I.visits.dampedNorm (I.layers a) γ k w hK
  have h := compactRightUniform (T := I.damped a γ k n w)
    (A := fun m => I.visits.damped a m γ k n w)
    (rootInputCompact c.quantum (p.coordinates a) (sub_pos.mpr hlt)) hK hc
    (fun v => I.dampedStrong a γ k v w hK)
  rw [show I.damped a β k n w = fun z => I.damped a γ k n w z *
    rootInput c.quantum (p.coordinates a) (β.val - γ.val) from
      funext fun z => I.factor a k w z γ β hlt.le]
  refine h.congr ?_
  filter_upwards [evenTail a p.series] with m hm z _
  exact (I.visits.rightFactor a hm m.2 k w z γ β hlt.le).symm

theorem dampedContinuous (w : Mixed n) (hK : IsCompact K) :
    ContinuousOn (I.damped a β k n w) K := by
  let _ := degreeNonempty a p.series
  exact (I.dampedLimit a β k w hK).continuousOn
    ((evenTail a p.series).mono fun m he => I.visits.dampedContinuous a he m.2 β k w K hK).frequently

theorem exponential (w : Pattern n) (d : List (Fin n)) (hK : IsCompact K) :
    let T := numberOp c.quantum (p.coordinates a) k
    let R := rootInput c.quantum (p.coordinates a) β.val
    let L := derivatives c.hbar w d
    let W := fun m => combineOp (I.visits.damped a m β k) L
    let V := combineOp (I.damped a β k) L
    (∀ᶠ m in degreeTail a p.series, ∀ z,
      After (I.regulator.law a (some m)).dyn T R w d z (W m z)) ∧
    (∀ z, After (I.regulator.law a none).dyn T R w d z (V z)) ∧
    TendstoUniformlyOn W V (degreeTail a p.series) K := by
  refine ⟨?_,fun z => afterOfRuns (I.smoothedRuns a β) (oscillatorHalfStep _)
    (I.dampedGraph a β k) w d z,uniformOpImages _ (fun u => I.dampedLimit a β k u hK)⟩
  filter_upwards [I.finiteEq a,evenTail a p.series] with m hm he z
  rw [hm]
  exact afterOfRuns (I.visits.dampedRuns a he m.2 β) (oscillatorHalfStep _)
    (I.visits.dampedGraph a he m.2 β k) w d z

theorem exponentialDerivative (i : Fin n) (w : Pattern n) (d : List (Fin n)) (z : Sample n) (s : ℝ) :
    HasDerivAt (fun u => combineOp (I.damped a β k) (derivatives c.hbar w d) (along z i u))
      (combineOp (I.damped a β k) (derivatives c.hbar w (i::d)) (along z i s)) s :=
  operatorDerivative (I.smoothedRuns a β) (oscillatorHalfStep _)
    (numberOp_closed _ _ _) (I.dampedGraph a β k n) (fun v _ hK => I.dampedContinuous a β k v hK)
    i w d z s

end RadialData
end QG.Cutoffs
