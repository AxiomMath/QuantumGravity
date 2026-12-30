import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterArealTarget
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphLow
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterResidualError

/-! A single summable forcing bound before choosing how shallow to take the graph. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {U I : Set ℝ} {P : SeedDiamondRawInputs e z τ b}

theorem seedMasterGraphTriangle_compact {s : ℝ} (hs : 0 ≤ s) (R : ℝ) :
    IsCompact (seedMasterGraphTriangle s R) := by
  have hClosed : IsClosed (seedMasterGraphTriangle s R) :=
    (isClosed_Icc.preimage continuous_snd).inter ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst (continuous_const.mul (continuous_const.sub continuous_snd))))
  apply (isCompact_Icc (a := (0:ℝ)) (b := s*R) |>.prod
    (isCompact_Icc (a := (0:ℝ)) (b := R))).of_isClosed_subset hClosed
  intro q hq
  exact ⟨⟨hq.2.1,hq.2.2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hq.1.1) hs)⟩,hq.1⟩

/-- All target costs are chosen on the original closed triangle. A mode
absent from the prescribed list costs zero, including at the axis. -/
theorem seedMaster_graphTarget (G : SeedMasterGraph P U I) (positive : Bool)
    (f : ModeIndex → ℝ → ℝ) (hFinite : (Function.support f).Finite)
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hsupp : ∀ j, tsupport (f j) ⊆ Ioo 0 P.rim) :
    let T (j : ModeIndex) (p : QuotientPoint) := f j p.2
    let K := 32*G.M^2
    ∃ H : ModeIndex → ℝ, (∀ j, 0 ≤ H j) ∧ Summable H ∧
      ∀ j, ∀ p ∈ seedMasterGraphTriangle G.s P.rim,
        4*K*((T j p)^2+(radialSliceDeriv (T j) p)^2)+
          2*(seedMasterResidual G.d P.fields.k (seedMasterAngular positive j) (T j) p)^2 ≤ H j := by
  intro T K
  classical
  let A := seedMasterGraphTriangle G.s P.rim
  have hA := seedMasterGraphTriangle_compact G.slope.le P.rim
  have h₁ (p : QuotientPoint) (hp : p ∈ A) : ContDiffAt ℝ 1 G.d p :=
    (G.smooth.of_le (by simp)).contDiffAt ((P.open_u.prod P.open_s).mem_nhds (G.sub (G.inside hp)))
  have h₂ (p : QuotientPoint) (hp : p ∈ A) : ContDiffAt ℝ 1 P.fields.k p :=
    (P.fields.smooth.1.of_le (by simp)).contDiffAt
      ((P.open_u.prod P.open_s).mem_nhds (G.sub (G.inside hp)))
  have hT (j : ModeIndex) := seedMaster_arealTargetLift (f j) (hf j) (hsupp j)
  choose H hH hz hCost using fun j : ModeIndex => seedMasterResidualError_compact A hA G.d
    P.fields.k (seedMasterAngular positive j) K (zero_le_one.trans G.one_le) (T j)
    h₁ h₂ (hT j).1 (hT j).2.1
  refine ⟨H,hH,?_,hCost⟩
  have hSub : Function.support H ⊆ Function.support f := by
    intro j hj h
    exact hj (hz j (by funext p; exact congrFun h p.2))
  exact summable_of_ne_finset_zero (s := (hFinite.subset hSub).toFinset)
    (fun j hj => by simpa [Function.mem_support] using hj)

end QG.Scalar.Measurements.Stations
