import QG.Scalar.Dynamics.Radiation.Shifts.ShiftCrossing
import QG.Scalar.Dynamics.Radiation.Shifts.ShiftTagged

/-! Ordinary blocks between successive changes of representation. Both
the hard patch and the exterior tensor test persist through each block. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 4096

variable {c : Constants}
    {U V : ℝ → ℝ → Unitary completedHilbert completedHilbert}

theorem ShiftShellMotion.refl (c : Constants) :
    ShiftShellMotion c (fun _ _ => LinearIsometryEquiv.refl ℂ completedHilbert.E) := by
  refine ⟨0,?_,?_⟩
  · intro C C₀ ρ ρ' θ θ' δ α β η hC _ _ hρ _ _ hθ _ _ _ _ _ _ hη
    refine ⟨C,le_rfl,fun {N} _ => ⟨0,le_rfl,?_⟩⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with d hd L t _ _ _ _
    rw [zero_mul]
    constructor
    · intro v hv
      have hLoss : (if d ≤ L^8 then ρ else 0) ≤ (if d ≤ L^8 then ρ' else 0) :=
        by split <;> first | exact hρ.le | exact le_rfl
      exact ⟨v,le_rfl,by simp,shiftOuterFilling_widen hd (zero_le_one.trans hC)
        (zero_le_one.trans hC) hLoss hθ.le (by linarith) (by linarith) hv,fun _ _ _ hp => hp⟩
    · intro v hv
      exact ⟨v,le_rfl,by simp,shiftOuterHard_weaken hd hθ.le hv,fun _ _ _ hp => hp⟩
  · intro C C₀ θ θ' δ N _ _ _ hθ _ _ _
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with d hd L t _ _ _ _ P _ v hv
    exact ⟨v,le_rfl,by simp,⟨shiftOuterHard_weaken hd hθ.le hv.1,hv.2⟩,fun _ _ _ hp => hp⟩


/-- The remaining shell comparison accepts any incoming ordinary shell
motion. A placement can intervene between two of these motions because
it fixes each approximating column away from the low faces. -/
def ShiftRows.Trailing (R : ShiftRows c)
    (W : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∀ U, ShiftShellMotion c U → R.Cross (fun L t => (U L t).trans (W L t))

def ShiftRows.OnShell (R : ShiftRows c)
    (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ∀ W, R.Trailing W → R.Trailing (fun L t => (U L t).trans (W L t))

variable {R : ShiftRows c}

theorem shift_trans_assoc (U V W : ℝ → ℝ → Unitary completedHilbert completedHilbert) :
    (fun L t => ((U L t).trans (V L t)).trans (W L t)) =
    (fun L t => (U L t).trans ((V L t).trans (W L t))) :=
  funext fun L => funext fun t => (LinearIsometryEquiv.trans_assoc (U L t) (V L t) (W L t)).symm

theorem shift_refl_trans (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) :
    (fun L t => (LinearIsometryEquiv.refl ℂ completedHilbert.E).trans (U L t)) = U :=
  funext fun L => funext fun t => LinearIsometryEquiv.refl_trans (U L t)

theorem shift_trans_refl (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) :
    (fun L t => (U L t).trans (LinearIsometryEquiv.refl ℂ completedHilbert.E)) = U :=
  funext fun L => funext fun t => LinearIsometryEquiv.trans_refl (U L t)

theorem ShiftRows.OnShell.trans (h : R.OnShell U) (g : R.OnShell V) :
    R.OnShell (fun L t => (U L t).trans (V L t)) :=
  by
    intro W hW
    rw [shift_trans_assoc U V W]
    exact h _ (g W hW)

theorem ShiftShellMotion.onShell (h : ShiftShellMotion c U) : R.OnShell U :=
  by
    intro W hW V hV
    rw [← shift_trans_assoc V U W]
    exact hW _ (hV.trans h)

/-- Ordinary price and the two geometrical descriptions through any placements. -/
def ShiftBlock (R : ShiftRows c)
    (U : ℝ → ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  ShiftNormalCost (base c) U ∧ R.OnShell U

theorem ShiftBlock.trans (h : ShiftBlock R U) (g : ShiftBlock R V) :
    ShiftBlock R (fun L t => (U L t).trans (V L t)) :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem ShiftBlock.cross (h : ShiftBlock R U)
    (hs : ∀ V, ShiftShellMotion c V → R.Cross V) : R.Cross U := by
  have hId : R.Trailing (fun _ _ => LinearIsometryEquiv.refl ℂ completedHilbert.E) := by
    intro V hV
    rw [shift_trans_refl V]
    exact hs V hV
  have hEnd := h.2 _ hId
  rw [shift_trans_refl U] at hEnd
  have hStart := hEnd _ (ShiftShellMotion.refl c)
  rw [shift_refl_trans U] at hStart
  exact hStart

theorem ShiftBlock.refl (R : ShiftRows c) :
    ShiftBlock R (fun _ _ => LinearIsometryEquiv.refl ℂ completedHilbert.E) := by
  refine ⟨?_,(ShiftShellMotion.refl c).onShell⟩
  · intro δ N hδ _
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL t A T _ hA hT v hv
    have hB := one_le_mul_of_one_le_of_one_le hL hT
    have hA₀ := (show 0 ≤ 1+L*t^2 by positivity [zero_le_one.trans hL]).trans hA
    refine ⟨v,ShiftCap.mono (c := c) hv (le_mul_of_one_le_left hA₀ (Real.one_le_rpow hB hδ.le)),
      le_rfl,?_⟩
    change ‖v-v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hB) _) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
