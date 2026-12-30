import QG.Scalar.Laboratory.Controls.LabFrameInsertion
import QG.ScalarModel.Laboratory

/-! The forty-carrier cancellation in physical momentum and its low support guard. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab QG.Canonical.InstalledSupply

variable {c : Constants} {j m : ℕ}

/-- The full three-dimensional displacement on a scalar packet support, in units of
`c.length`. This uses the shifted Fourier support before taking any radial projection. -/
theorem packetAmp_vector_displacement (E : Envelopes) (i : Fin 40) {R : ℝ}
    (hR : ∀ u ∈ tsupport (envelopeTransform (E.F i)), ‖u‖ ≤ R)
    {k : Space3} (hk : k ∈ tsupport (packetAmp c E j i)) :
    ‖c.length • k - (side i * bandSlot j i) • axis 2‖ ≤ R / (E.ξ * physicalS j) := by
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hs := hR _ (packetAmp_support E j i hk)
  unfold packetShift at hs
  rw [show (physicalS j * c.length) • k -
      (physicalS j * side i * bandSlot j i) • axis 2 =
      physicalS j • (c.length • k - (side i * bandSlot j i) • axis 2) by
    rw [smul_sub, smul_smul, smul_smul, mul_assoc]] at hs
  rw [norm_smul, norm_smul, Real.norm_of_nonneg E.scale.le, Real.norm_of_nonneg hS.le,
    ← mul_assoc] at hs
  exact (le_div_iff₀ (mul_pos E.scale hS)).2 (by simpa only [mul_comm] using hs)

set_option maxRecDepth 1024 in
/-- The exact carrier sum vanishes, leaving only the Fourier radii in the total
physical momentum bound. Each radius may depend on the label. -/
theorem packet_totalMomentum_le_radii (E : Envelopes) (R : Fin 40 → ℝ)
    (hR : ∀ i, ∀ u ∈ tsupport (envelopeTransform (E.F i)), ‖u‖ ≤ R i)
    {p : Forty} (hp : ∀ i, p i ∈ tsupport (packetAmp c E j i)) :
    ‖(freeTotal c.hbar p).2‖ ≤ (c.hbar / c.length) * ((∑ i, R i) / (E.ξ * physicalS j)) := by
  let V (i : Fin 40) := c.length • p i - (side i * bandSlot j i) • axis 2
  have hL : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hq : 0 ≤ c.hbar / c.length := div_nonneg c.quantum.le hL.le
  have hsum : (∑ i, V i) = c.length • ∑ i, p i := by
    unfold V
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
      momentumCycle, zero_smul, sub_zero]
  have hMomentum : (freeTotal c.hbar p).2 = (c.hbar / c.length) • (∑ i, V i) := by
    rw [hsum, smul_smul, div_mul_cancel₀ _ hL.ne', Finset.smul_sum, QG.Boson.freeTotal_space]
  rw [hMomentum, norm_smul, Real.norm_of_nonneg hq]
  refine mul_le_mul_of_nonneg_left ?_ hq
  calc
    ‖∑ i, V i‖ ≤ ∑ i, ‖V i‖ := norm_sum_le (E := Space3) Finset.univ V
    _ ≤ ∑ i, R i / (E.ξ * physicalS j) :=
      Finset.sum_le_sum fun i _ => packetAmp_vector_displacement E i (hR i) (hp i)
    _ = (∑ i, R i) / (E.ξ * physicalS j) :=
      (Finset.sum_div Finset.univ R (E.ξ * physicalS j)).symm

/-- Uniform Fourier confinement gives a physical momentum bound on every nonzero
forty-packet momentum product. -/
theorem packet_totalMomentum_le_confined (E : Envelopes) {C : ℝ} (hE : confined E C)
    {p : Forty} (hp : (∏ i, packetAmp c E j i (p i) sc) ≠ 0) :
    ‖(freeTotal c.hbar p).2‖ ≤ (c.hbar / c.length) * (40 * C / (E.ξ * physicalS j)) := by
  have hRad (i : Fin 40) (u : Space3) (hu : u ∈ tsupport (envelopeTransform (E.F i))) :
      ‖u‖ ≤ C :=
    (by simpa only [Metric.mem_ball, dist_zero_right] using (hE i).1 hu : ‖u‖ < C).le
  have hSupport (i : Fin 40) : p i ∈ tsupport (packetAmp c E j i) := by
    apply subset_closure
    intro hz
    exact (Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ i)) (congrFun hz sc)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    using packet_totalMomentum_le_radii E (fun _ => C) hRad hSupport

/-- On the supplied low waves, the remaining physical momentum margin pays for the
actual high packets. The three other original selector bounds are passed through. -/
theorem packetInsertionLowSupport_of_confined (E : Envelopes) {C : ℝ} (hE : confined E C)
    {u : Sector m}
    (hLow : ∀ᵐ k : Shell m ∂volume, ∀ a, u k a ≠ 0 →
      (∀ i, c.length * ‖k i‖ < 1) ∧ (∑ i, c.length * ‖k i‖) ≤ 1 ∧ m ≤ j ^ 2 ∧
      ‖(freeTotal c.hbar k).2‖ ≤ c.mass -
        (c.hbar / c.length) * (40 * C / (E.ξ * physicalS j))) :
    PacketInsertionLowSupport c E j u := by
  filter_upwards [hLow] with k hk a ha
  obtain ⟨hEdge, hSum, hCount, hMargin⟩ := hk a ha
  refine ⟨hEdge, hSum, hCount, fun p hp => ?_⟩
  have hHigh := packet_totalMomentum_le_confined E hE hp
  have hAppend : (freeTotal c.hbar (Fin.append p k)).2 =
      (freeTotal c.hbar p).2 + (freeTotal c.hbar k).2 := by
    simp only [QG.Boson.freeTotal_space, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [hAppend]
  exact (norm_add_le _ _).trans (by linarith only [hHigh, hMargin])

end QG.Scalar.Laboratory
