import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadGrowth
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadCutPrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadGalerkin

/-! Two-date unitary evolution of the leading velocity. On the common
core a finite loss is allowed in the velocity itself. Only the paired
powers need an estimate at the same order. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert} {J : Spectrum H}

local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
local notation "Auto" => Unitary H H

open private graphBound_of_strong_limit from QG.Scalar.Fields.Transfers.MovingGalerkin
open private movingCut_width from QG.Scalar.Fields.Transfers.MovingEvolutionDerivative

/-- Prices on one fixed joint space, before taking any moving limit. -/
structure BroadVelocity (J : Spectrum H)
    (T : ℝ → Module.End ℂ (movingEnergyCore J)) : Prop where
  skew : ∀ s (u v : movingEnergyCore J), ⟪(T s u).1,v.1⟫_ℂ = -⟪u.1,(T s v).1⟫_ℂ
  continuous : ∀ v : movingEnergyCore J, Continuous (fun s => (T s v).1)
  bound : ∃ (k : ℕ) (K : ℝ), 0 ≤ K ∧ (∀ s, movingCoreBound (T s) 0 k K) ∧
    ∀ s, movingCoreBound (T s) 1 k K
  form : ∀ p : ℕ, 1 ≤ p → ∃ M ≥ (0:ℝ), ∀ s, BroadForm J J p (T s) M

/-- Graph propagation can be tested separately on a commuting marginal.
Here the form bound is needed only along the segment being traversed. -/
def BroadPropagation (J : Spectrum H) (T : ℝ → Module.End ℂ (movingEnergyCore J))
    (U : ℝ → ℝ → Unitary H H) : Prop :=
  ∀ (E : Spectrum H), E.nonnegative → BroadMarginal J E →
  ∀ (p : ℕ) (r t M : ℝ), (∀ s ∈ uIcc r t, BroadForm J E p (T s) M) →
    ∀ v y, Graph (E.power p) v y →
      E.graphBound p (U r t v) ((Real.exp (M * |t-r|) + 2) * ‖y‖)

theorem BroadVelocity.core {T : ℝ → EndJ} (h : BroadVelocity J T) (hJ : J.nonnegative)
    {U : ℝ → ℝ → Auto} (hU : BroadPropagation J T U)
    (r t : ℝ) (v : Core) : U r t v.1 ∈ Core := by
  apply (Submodule.mem_iInf _).mpr
  intro p
  cases p with
  | zero =>
    rw [Nat.cast_zero]
    exact ((powerZero _ _ _).mpr (rfl : U r t v.1 = U r t v.1)).1
  | succ p =>
    obtain ⟨M,_,hM⟩ := h.form _ (Nat.succ_pos p)
    obtain ⟨_,hw,_⟩ := hU J hJ (broad_marginal_self J) _ r t M (fun s _ => hM s)
      _ _ (movingCorePower_graph J (p+1) v)
    exact hw.1

theorem broad_evolution (hJ : J.nonnegative) {T : ℝ → EndJ} (h : BroadVelocity J T) :
    ∃ U : ℝ → ℝ → Auto,
      (∀ r v, U r r v = v) ∧ (∀ r s t v, U s t (U r s v) = U r t v) ∧
      BroadPropagation J T U ∧
      ∀ (r t : ℝ) (v : Core), ∃ w : Core, U r t v.1 = w.1 ∧
        HasDerivAt (fun s => U r s v.1) (T t w).1 t := by
  obtain ⟨k,K,hK,h0,h1⟩ := h.bound
  obtain ⟨A,hA,hc,hB,hEq⟩ := broad_compression hJ h.skew h.continuous hK h0
  let V (n : ℕ) := strongCutEvolution (A n) (hA n) (hc n) (hB n)
  have hProp (n : ℕ) : BroadPropagation J T (V n) := by
    intro E hE hm p r t M hM v y hy
    exact broad_compressed_growth hJ hE hm n p (hEq n)
      (strongCutEvolution_at (A n) (hA n) (hc n) (hB n) r)
      (fun s => strongCutEvolution_deriv (A n) (hA n) (hc n) (hB n) r s) hM hy
  have hPrice := broad_cut_price hJ hK h0 h1 (A := A) (by
    intro n s v w he
    rw [hEq, show broadCutCore hJ n v.1 = w from Subtype.ext he])
  have hDiff : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s (v : Core),
      ‖A n s v.1 - (T s v).1‖ ≤ ε*‖movingCorePower J (k+1) v‖ := by
    intro ε hε
    obtain ⟨N,hN⟩ := exists_nat_gt (2*K/ε)
    filter_upwards [eventually_ge_atTop N] with n hn s v
    refine (hPrice n s v).2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 1+n),mul_comm ε,← div_le_iff₀ hε]
    exact (hN.le.trans (Nat.cast_le.mpr hn)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨M,hM,hForm⟩ := h.form (k+1) (Nat.succ_pos k)
  obtain ⟨U,hU⟩ := broad_galerkin hJ A hA hc hB hDiff (by
    intro r t
    refine ⟨Real.exp (M*|t-r|)+2,by positivity,?_⟩
    intro n s hs v
    let w : Core := ⟨_,h.core hJ (hProp n) r s v⟩
    refine ⟨w,rfl,?_⟩
    obtain ⟨z,hz,hNorm⟩ := hProp n J hJ (broad_marginal_self J) (k+1) r s M
      (fun a _ => hForm a) _ _ (movingCorePower_graph J (k+1) v)
    rw [graphUnique (movingCorePower_graph J (k+1) w) hz]
    exact hNorm.trans (mul_le_mul_of_nonneg_right (add_le_add_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (movingCut_width hs) hM)) _) (norm_nonneg _)))
  have hLimit : BroadPropagation J T U := by
    intro E hE hm p r t C hC v y hy
    exact graphBound_of_strong_limit hE (hU.1 r t v) (by positivity)
      (fun n => hProp n E hE hm p r t C hC v y hy)
  have hd := broad_galerkin_deriv A hA hc hB hDiff h.continuous
    (fun v => ⟨_,mul_nonneg hK (norm_nonneg _),fun n s => (hPrice n s v).1⟩) hU
  refine ⟨U,hU.2.1,hU.2.2,hLimit,?_⟩
  intro r t v
  let w : Core := ⟨_,h.core hJ hLimit r t v⟩
  exact ⟨w,rfl,(hd t w).congr_of_eventuallyEq
    (.of_forall fun s => (hU.2.2 r t s v.1).symm)⟩

end QG.Scalar.Dynamics.Radiation
