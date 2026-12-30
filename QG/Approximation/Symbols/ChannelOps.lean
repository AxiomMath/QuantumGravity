import QG.Approximation.Symbols.Columns
import QG.Approximation.Symbols.Amplitudes
import QG.Approximation.Symbols.Exterior

/-! Channel formulas in the original columns. The shape parameter is selected per field, with independent bounds for the two species. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

variable {g s a b : ℕ}

def fieldBox (a b : ℕ) : SourceTensor → ℕ
  | .ricci | .curvature => a
  | .gradient | .velocity => b

def fieldShape (j : SourceTensor) (θ : Box a b) : Shape (fieldBox a b j) :=
  match j with
  | .ricci | .curvature => θ.1
  | .gradient | .velocity => θ.2

def jacobian (D : Direction) (θ : Parameter) (k : Space3) :=
  Real.sqrt |(fderiv ℝ (D.flow.change θ.val) k).det|

theorem channel_change (D : Direction) (θ : Box a b) (j : SourceTensor) (v : Label)
    (k : Space3) :
    let u := parameter (fieldShape j θ)
    let T := D.action.change (boxParameters θ)
    channel j (T v.1,T v.2) k = jacobian D u k • channel j v (D.flow.change u.val k) := by
  have ht (u : Parameter) (f : Test) :
      analyze (D.action.scalar u f) k = jacobian D u k • analyze f (D.flow.change u.val k) := by
    change analyze (D.forward_spec.onTest D.backward_spec _ f) k = _
    rw [SpatialChange.analyze_onTest,SpatialChange.pull_apply]
    rfl
  funext r t
  cases j
  · exact ht (parameter θ.1) (v.1.1.val r t)
  · exact ht (parameter θ.1) (v.2.1.val r t)
  · exact ht (parameter θ.2) v.2.2
  · exact ht (parameter θ.2) v.1.2

def unshaped (p : Columns g s) (j : SourceTensor) (i : Slot g s) (k : Space3) :=
  channel j (i.source p) k

theorem read_channel (D : Direction) (θ : Box a b) (j : SourceTensor) (i : Slot g s)
    (p : Columns g s) (k : Space3) :
    let u := parameter (fieldShape j θ)
    channel j (Slot.read D p θ i) k = jacobian D u k • unshaped p j i (D.flow.change u.val k) :=
  channel_change D θ j (i.source p) k

theorem unshaped_add (p q : Columns g s) (j : SourceTensor) (i : Slot g s) (k : Space3) :
    unshaped (p+q) j i k = unshaped p j i k + unshaped q j i k := by
  have h : i.source (p+q) = i.source p + i.source q := by
    cases i <;> simp [Slot.source]
  unfold unshaped
  rw [h]
  funext r t
  cases j <;> simp [channel]

def truncated (R : ℝ) (p : Columns g s) : Columns g s :=
  (fun i => bandTT R (p.1 i),fun i => band R (p.2 i))

theorem truncated_limit (p : Columns g s) : Tendsto (fun R => truncated R p) atTop (𝓝 p) :=
  (tendsto_pi_nhds.mpr fun i => bandTT_limit (p.1 i)).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => band_limit (p.2 i))

theorem unshaped_truncated {R : ℝ} (hR : 0 < R) (p : Columns g s)
    (j : SourceTensor) (i : Slot g s) (k : Space3) (hk : 2*R ≤ ‖k‖) :
    unshaped (truncated R p) j i k = 0 := by
  have he (f : Test) : analyze (band R f) k = 0 := by
    rw [band_analyze,window_apply,taper_outside hR hk,zero_smul]
  funext r t
  cases j <;> cases i <;>
    simp [unshaped,channel,Slot.source,truncated,tensorSlot,scalarSlot,bandTT,he]

end QG.Approximation
