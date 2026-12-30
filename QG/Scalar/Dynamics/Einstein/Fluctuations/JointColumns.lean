import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountEntrance
import QG.Spectral.Core

/-! Joint control before dilation, in the sense of `sp:II:dy:transport`. Each fixed order
has its own threshold and arbitrarily small loss. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Recognition QG.Spectral

set_option autoImplicit false

variable {H : Hilbert} {L : ℕ → ℝ} {E : Spectrum H} {v u : ℕ → H.E}

def JointColumn (E : Spectrum H) (L : ℕ → ℝ) (v : ℕ → H.E) : Prop :=
  ∀ m : ℕ, ∀ p > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
    E.graphBound m (v n) (C * L n ^ p)

theorem JointColumn.vacuum (S : Sectors H) (h : ℝ) (hL : Tendsto L atTop atTop) :
    JointColumn (S.jointEnergy h 1) L (fun _ => S.vac) := by
  intro m p hp
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [hL.eventually (eventually_ge_atTop 1)] with n hn
  exact ⟨_, relativeEntry_vacuum_joint_graph S h m, by
    rw [S.vac_norm, one_mul]
    exact Real.one_le_rpow hn hp.le⟩

theorem JointColumn.sub (hu : JointColumn E L u) (hv : JointColumn E L v) :
    JointColumn E L (fun n => u n - v n) := by
  intro m p hp
  obtain ⟨A, hA, h₁⟩ := hu m p hp
  obtain ⟨B, hB, h₂⟩ := hv m p hp
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  filter_upwards [h₁, h₂] with n hn hn'
  obtain ⟨a, ha, hea⟩ := hn
  obtain ⟨b, hb, heb⟩ := hn'
  exact ⟨a-b, graphSub ha hb, by rw [add_mul]; exact (norm_sub_le _ _).trans (add_le_add hea heb)⟩

theorem JointColumn.smul (hv : JointColumn E L v) {q : ℕ → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (hq : ∀ᶠ n in atTop, ‖q n‖ ≤ K) :
    JointColumn E L (fun n => q n • v n) := by
  intro m p hp
  obtain ⟨A, hA, h⟩ := hv m p hp
  refine ⟨K*A, mul_nonneg hK hA, ?_⟩
  filter_upwards [h, hq] with n hn hn'
  obtain ⟨a, ha, he⟩ := hn
  refine ⟨q n • a, graphMem.mpr ((E.power _).graph.smul_mem (q n) (graphMem.mp ha)), ?_⟩
  rw [norm_smul, mul_assoc]
  exact mul_le_mul hn' he (norm_nonneg _) hK

end QG.Scalar.Dynamics.Einstein
