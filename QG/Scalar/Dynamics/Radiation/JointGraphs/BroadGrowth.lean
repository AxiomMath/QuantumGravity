import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadCompression
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadProjectionGrowth

/-! Graph prices of a sharp joint compression, tested either in the joint
spectrum or in the free-energy marginal. -/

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

/-- The cut has the same upper bound on the selected marginal and
reduces its shifted powers. -/
def BroadMarginal (J E : Spectrum H) : Prop :=
  ∀ n : ℕ, let P := J.P (Iic (n:ℝ))
    (∀ v, E.P (Iic (n:ℝ)) (P v) = P v) ∧
    ∀ (m : ℕ) {v y}, Graph (E.power m) v y → Graph (E.power m) (P v) (P y)

theorem broad_marginal_self (J : Spectrum H) : BroadMarginal J J := by
  intro n P
  exact ⟨fun v => DFunLike.congr_fun (broad_cut_star J n).1 v,
    fun m _ _ => projectionGraph measurableSet_Iic (powerMeas m)⟩

/-- Test the uncut velocity at each column of bounded joint energy. -/
def BroadForm (J E : Spectrum H) (p : ℕ) (T : Module.End ℂ (movingEnergyCore J)) (M : ℝ) :
    Prop :=
  ∀ (n : ℕ) (v : movingEnergyCore J), J.P (Iic (n:ℝ)) v.1 = v.1 →
    ∀ y z, Graph (E.power p) v.1 y → Graph (E.power ((p:ℝ)+p)) v.1 z →
      |(⟪z,(T v).1⟫_ℂ).re| ≤ M * ‖y‖^2

theorem broad_compressed_growth {E : Spectrum H} (hJ : J.nonnegative)
    (hE : E.nonnegative) (hm : BroadMarginal J E) (n p : ℕ)
    {A : ℝ → Op H} {T : ℝ → EndJ} {V : ℝ → Auto}
    (hA : ∀ s v, A s v = J.P (Iic (n:ℝ)) (T s (broadCutCore hJ n v)).1)
    {r t M : ℝ} (h0 : ∀ v, V r v = v)
    (hd : ∀ s v, HasDerivAt (fun u => V u v) (A s (V s v)) s)
    (hForm : ∀ s ∈ uIcc r t, BroadForm J E p (T s) M)
    {v y : H.E} (hy : Graph (E.power p) v y) :
    E.graphBound p (V t v) ((Real.exp (M * |t-r|) + 2) * ‖y‖) := by
  let P := J.P (Iic (n:ℝ))
  have hp := broad_cut_star J n
  have hFix (u : H.E) : P (P u) = P u := DFunLike.congr_fun hp.1 u
  have hP (s : ℝ) : P (A s (V s v)) = A s (V s v) := by rw [hA]; exact hFix _
  obtain ⟨hCap,hComm⟩ := hm n
  refine broad_projection_growth hE (Nat.cast_nonneg n) p P hp hCap (hComm p)
    (v := fun s => V s v) (fun s => ⟨hP s,hd s v⟩) ?_ (by rwa [h0])
  intro s hs y' z hy' hz
  have hZ : P z = z := by
    rw [← Nat.cast_add] at hz
    have hg := hComm (p+p) hz
    change Graph _ (P (P (V s v))) (P z) at hg
    rw [hFix] at hg
    exact graphUnique hg hz
  rw [hA]
  have hSA : IsSelfAdjoint P := hp.2
  rw [← P.adjoint_inner_left, hSA.adjoint_eq, hZ]
  exact hForm s hs n (broadCutCore hJ n (V s v)) (hFix _) y' z hy' hz

end QG.Scalar.Dynamics.Radiation
