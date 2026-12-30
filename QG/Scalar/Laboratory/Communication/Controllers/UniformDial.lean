import QG.Scalar.Laboratory.Communication.Controllers.DialRange
import QG.Scalar.Laboratory.Communication.Offers.ScaledBank
import QG.Scalar.Laboratory.Communication.Offers.ScaledStockCap
import QG.Scalar.Laboratory.Communication.Controllers.MovedLipschitz
import QG.Scalar.Laboratory.Communication.Controllers.TranslationBound
import QG.Scalar.Laboratory.Communication.Controllers.RotationBound
import QG.Scalar.Laboratory.Communication.Controllers.RotationDomain
import QG.Scalar.Laboratory.Dials.LabDialPacketEnergy

/-! A single bound on the position increments of a fixed dilated dial.
The physical translation scale cancels the shrinking energy cap. -/

noncomputable section
open Set
open scoped NNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Recognition QG.Scalar.Laboratory.LabTriangle QG.Scalar.Laboratory.LabTriangle.RotationPlanes

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {r : ℕ} {d : Op x.H}

theorem scaled_dial_range (hF : x.F = S.fock c.hbar)
    {D L : ℝ} (hL : 0 < L) (hr : range d ⊆ range (x.F.energy.P (Iic D))) :
    range (carry (S.scaling L) d) ⊆ range (x.F.energy.P (Iic (D / L))) := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := hr (mem_range_self ((S.scaling L).symm v))
  exact ⟨S.scaling L w, by rw [ScaledStockCap.energyCutoff_scaling S hF hL, hw, carryApply]⟩

/-- The constant is chosen independently of the packet width and the dyad. -/
theorem uniform_dialAt_lipschitz (hF : x.F = S.fock c.hbar)
    {B : Canonical.Timing.DialBank x r} (hd : Canonical.Timing.conjugateRows B d) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ (j : ℕ) (X Y : Forty),
      let D := carry (S.scaling (physicalS j)) d
      ‖dialAt x j D (X+Y) - dialAt x j D X‖ ≤ L₀ * ‖Y‖ := by
  obtain ⟨hFinite, hPacket, _⟩ := conjugateRows_finitePacket_range B hd
  obtain ⟨G, hGraph⟩ := dial_rotation_graphs_of_finitePacket_range hFinite hPacket
  obtain ⟨K, hK⟩ := cutoff_gram_lipschitz
  obtain ⟨P, hP⟩ := pose_matrix_lipschitzOn
  obtain ⟨A⟩ := localBound_nonempty
  obtain ⟨M, W, hM, hW, _, _, hRows⟩ := QG.Scalar.Laboratory.labDialBank_columnEnergyCutoff B
  let E := M + c.hbar * W
  have hE : 0 ≤ E := add_nonneg hM (mul_nonneg c.quantum.le hW)
  have hr : range d ⊆ range (x.F.energy.P (Iic E)) :=
    QG.Scalar.Laboratory.labConjugateRows_energyCutoff_range B hd hRows
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let R : ℝ≥0 := ⟨A.constant * (G : ℝ) + 2 * ‖d‖ / A.radius,
    add_nonneg (mul_nonneg A.constant_nonneg G.coe_nonneg)
      (div_nonneg (by positivity) A.radius_pos.le)⟩
  have hq := c.quantum
  refine ⟨(K : ℝ)*‖d‖ + 2*((R : ℝ)*P + E*‖d‖*c.length/c.hbar), by positivity, ?_⟩
  intro j X Y
  let D := carry (S.scaling (physicalS j)) d
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hs : IsSelfAdjoint D := (ScaledBank.conjugateRows_bank S hF hS B hd).1
  have hn : ‖D‖ ≤ ‖d‖ := carryBound _ _
  have he : D = pullOp (x.F.scaling (physicalS j)).symm d := by
    rw [hF]
    exact ContinuousLinearMap.ext fun v => carryApply _ _ v
  let T : ℝ≥0 := ⟨E * ‖D‖ / (physicalS j * c.hbar), by positivity⟩
  have hRot := dial_rotation_le_of_graph (d := D) (G := G) (N := ‖d‖₊) A hn (by
    rw [he]
    exact dial_rotation_graphs_scaling hGraph hS)
  have hTr := dial_translation_le_of_inverseScale_cutoff hS hE (scaled_dial_range hF hS hr)
  refine (dialAt_add_sub_le (d := D) (T := T) (R := R) (fun Z _ => hTr Z)
    hRot hK hP j hs X Y).trans ?_
  have hScale : (T : ℝ) * |physicalS j * c.length| = E * ‖D‖ * c.length / c.hbar := by
    rw [abs_of_pos (mul_pos hS hLength)]
    change E * ‖D‖ / (physicalS j * c.hbar) * _ = _
    field_simp
  rw [hScale]
  gcongr

end QG.Scalar.Measurements.Laboratory
