import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockMotion

/-! A block of waits and ordinary changes between two marked
corrections. The shell comparison may drop the radial interaction
and the square comparison may also drop the occupied carrier. -/

noncomputable section
open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {U V W : ProbeFamily}

theorem CappedMotion.trans (hU : CappedMotion c U) (hV : CappedMotion c V) :
    CappedMotion c (fun a => (U a).trans (V a)) := by
  intro K hK
  obtain ⟨D,hD,step⟩ := hU K hK
  obtain ⟨F,hF,step'⟩ := hV D (hK.trans hD)
  refine ⟨F,hD.trans hF,?_⟩
  intro N hN
  filter_upwards [step (N+1) (by positivity),step' (N+1) (by positivity),
    eventually_ge_atTop (2:ℝ)] with d h h' hd a v hv hv'
  obtain ⟨u,hu,hu',huN,h₁⟩ := h a v hv hv'
  obtain ⟨w,hw,hw',hwN,h₂⟩ := h' a u hu hu'
  refine ⟨w,hw,hw',hwN.trans huN,?_⟩
  rw [LinearIsometryEquiv.trans_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V a u) _).trans ?_
  rw [← map_sub,(V a).norm_map]
  have hd₁ : 1 ≤ d := by linarith
  have hd₀ := zero_le_one.trans hd₁
  refine (add_le_add h₁ (h₂.trans (mul_le_mul_of_nonneg_left huN (by positivity)))).trans ?_
  rw [← add_mul,← two_mul]
  exact mul_le_mul_of_nonneg_right (shift_absorb_dyad hd₁ hd) (norm_nonneg _)

namespace ShiftRows

variable {R : ShiftRows c}

theorem Near.refl (R : ShiftRows c) (U : ProbeFamily) :
    R.Near U U := by
  intro p _ N _
  refine Eventually.of_forall fun j _ _ _ v _ _ => ?_
  rw [sub_self,norm_zero]
  exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (r_one_le j)) _) (norm_nonneg _)

theorem Near.trans (h : R.Near U V) (h' : R.Near V W) : R.Near U W := by
  intro p hp N hN
  filter_upwards [h p hp (N+1) (by positivity),h' p hp (N+1) (by positivity),
    eventually_ge_atTop 1] with j hj hj' h₁ a ht K v hv hRow
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V a v) _).trans
    ((add_le_add (hj a ht K v hv hRow) (hj' a ht K v hv hRow)).trans ?_)
  rw [← add_mul, ← two_mul]
  have h₂ : 2 ≤ r j :=
    (by norm_num : (2:ℝ) ≤ 2^1).trans (pow_le_pow_right₀ (by norm_num) h₁)
  exact mul_le_mul_of_nonneg_right (shift_absorb_dyad (r_one_le j) h₂) (norm_nonneg _)

theorem Near.post (h : R.Near U V) (W : ProbeFamily) :
    R.Near (fun a => (U a).trans (W a)) (fun a => (V a).trans (W a)) := by
  intro p hp N hN
  filter_upwards [h p hp N hN] with j hj a ht K v hv hRow
  simp only [LinearIsometryEquiv.trans_apply,← map_sub,(W a).norm_map]
  exact hj a ht K v hv hRow

/-- The two auxiliary maps are tested after every preceding shell
motion. This permits joining adjacent blocks when the identity
summand of a marked change is used. -/
def PricedFamily (R : ShiftRows c) (U : ProbeFamily) : Prop :=
  ∃ W V, ShellFamily c W ∧ CappedMotion c V ∧
    ∀ X : ProbeFamily, ShellFamily c X →
      R.Near (fun a => (X a).trans (U a)) (fun a => (X a).trans (W a)) ∧
      R.Near (fun a => (X a).trans (W a)) (fun a => (X a).trans (V a))

theorem PricedFamily.trans (h : R.PricedFamily U) (g : R.PricedFamily V) :
    R.PricedFamily (fun a => (U a).trans (V a)) := by
  obtain ⟨A,B,hA,hB,h⟩ := h
  obtain ⟨D,F,hD,hF,g⟩ := g
  refine ⟨_,_,hA.trans hD,hB.trans hF,fun X hX => ?_⟩
  obtain ⟨h₁,h₂⟩ := h X hX
  obtain ⟨g₁,g₂⟩ := g _ (hX.trans hA)
  exact ⟨(h₁.post V).trans g₁,g₂.trans (h₂.post F)⟩

def PricedBlock (R : ShiftRows c) (X : ℝ → Unitary completedHilbert completedHilbert) : Prop :=
  R.PricedFamily (fun a => X a.L)

theorem PricedBlock.trans {X Y : ℝ → Unitary completedHilbert completedHilbert}
    (h : R.PricedBlock X) (g : R.PricedBlock Y) :
    R.PricedBlock (fun L => (X L).trans (Y L)) :=
  PricedFamily.trans h g

end ShiftRows
end QG.Scalar.Dynamics.Radiation
