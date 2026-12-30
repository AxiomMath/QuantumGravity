import QG.Scalar.Integration.Propagation.RegisteredFamilyPowers
import QG.Scalar.Integration.Placement.RegisteredVacancyGuards

/-! Support and unchanged columns shared by the four physical colours
and the conversion. The two consecutive colours use the same first edge. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false

/-- The band price is in laboratory energy, before either registration. -/
structure OuterBands (c : Constants) (B K : ℝ)
    (V : Unitary completedHilbert completedHilbert) : Prop where
  positive : 0 < K
  low : ∀ v, boundedEnergy (base c) (B / 2) v → V v = v ∧ V.symm v = v
  transfer : ∀ d > (0 : ℝ), ∀ v, boundedEnergy (base c) d v →
    boundedEnergy (base c) (K * d) (V v) ∧ boundedEnergy (base c) (K * d) (V.symm v)
  four : ∀ v, finiteCount (base c) 4 v → V v = v ∧ V.symm v = v
  high : ∀ v, HighLegs c v → V v = v ∧ V.symm v = v

namespace OuterBands

variable {c : Constants} {B K L : ℝ} {U V : Unitary completedHilbert completedHilbert}

theorem colours (h : OuterBands c B K U) (g : OuterBands c B L V) :
    OuterBands c B (K * L) (U.trans V) := by
  have fixed {v : completedHilbert.E} (hu : U v = v ∧ U.symm v = v)
      (hw : V v = v ∧ V.symm v = v) :
      (U.trans V) v = v ∧ (U.trans V).symm v = v :=
    ⟨(congrArg V hu.1).trans hw.1, (congrArg U.symm hw.2).trans hu.2⟩
  refine ⟨mul_pos h.positive g.positive, fun v hv => fixed (h.low v hv) (g.low v hv), ?_,
    fun v hv => fixed (h.four v hv) (g.four v hv),
    fun v hv => fixed (h.high v hv) (g.high v hv)⟩
  · intro d hd v hv
    have h₁ := g.transfer _ (mul_pos h.positive hd) _ (h.transfer d hd v hv).1
    have h₂ := h.transfer _ (mul_pos g.positive hd) _ (g.transfer d hd v hv).2
    rw [mul_assoc]
    exact ⟨by rw [mul_left_comm]; exact h₁.1, h₂.2⟩

private theorem growth {V : Unitary completedHilbert completedHilbert} (hK : 0 < K)
    (h : ∀ d > (0 : ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (K * d) (V v)) :
    CutGrowth (base c).F.energy (unitaryOp V) 1 := by
  refine ⟨K + 1, by linarith, ?_⟩
  intro b hb v hv
  have hv' : boundedEnergy (base c) b v :=
    boundedEnergy_mono (show b - 1 ≤ b by linarith) hv
  rw [Real.rpow_one]
  exact boundedEnergy_mono (by linarith : K * b ≤ (K + 1) * b - 1)
    (h b (zero_lt_one.trans_le hb) v hv')

/-- The conversion only uses a count cutoff inside the exterior
energy windows. Their joint exclusion gives both polynomial graphs. -/
theorem joint (h : OuterBands c B K U) {m : ℕ} {C : ℝ} (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hFix : ∀ v, ExcessCount (base c) m C v → U v = v) :
    JointOrders (base c).F U := by
  have hF := growth (c := c) (V := U) h.positive
    (fun d hd v hv => (h.transfer d hd v hv).1)
  have hI := growth (c := c) (V := U.symm) h.positive
    (fun d hd v hv => (h.transfer d hd v hv).2)
  exact ⟨hF.number (by norm_num) hm hC hFix, hI.number (by norm_num) hm hC
    (fun v hv => U.symm_apply_eq.mpr (hFix v hv).symm)⟩

end OuterBands

end QG.Scalar.Integration.RegisteredSplitting
