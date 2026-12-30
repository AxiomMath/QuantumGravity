import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentDisplacement
import QG.Scalar.Fields.Probes.Moments.ResponseRaisedMomentFlight

/-! A fixed literal probe needs only the clipped-moment estimate for
its Wick twist. Its full half-energy transport is already available. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private theorem response_displacement_half_price {H : Hilbert} (S : Sectors H)
    {f : Amp} (hf : Amplitude f) (hf₂ : Amplitude (weightAmp (labelWeight 2) f)) :
    ∃ C ≥ (1 : ℝ), ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power (1 / 2)) v z →
      (S.fock c.hbar).energy.graphBound (1 / 2) (S.displacement f v) (C * ‖z‖) := by
  let E := (S.fock c.hbar).energy
  let U := (S.displacement f).toLinearIsometry.toContinuousLinearMap
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hf) (ordinary_continuous S hf)
  obtain ⟨_, _, hReal⟩ := response_ordinary_linear_graph (c := c) S 1
  obtain ⟨T, _, Q, _, _, _, hT, _, hQ⟩ := hReal hf hf₂ hX
  let C := Real.exp ‖Q‖
  have hC : 1 ≤ C := Real.one_le_exp (norm_nonneg _)
  have hEnd (v z : H.E) (hz : Graph (E.power 1) v z) : E.graphBound 1 (U v) (C * ‖z‖) := by
    obtain ⟨p, hp, hn⟩ := Removal.propagate_inverse hE hX (ordinary_line S hf)
      1 Nat.one_pos T Q hT hQ 1 z
    have hv : v = Removal.graphInverse E 1 z :=
      (Removal.graphInverse_iff hE 1 _ _).mp (by exact_mod_cast hz)
    rw [one_smul, ← hv] at hp
    refine ⟨p, ?_, ?_⟩
    · have hg := (Removal.graphInverse_iff hE 1 _ _).mpr hp
      change Graph (E.power ((1 : ℕ) : ℝ)) (U v) p at hg
      exact_mod_cast hg
    · simpa only [abs_one, mul_one] using hn
  refine ⟨C, hC, fun {v z} hz => ?_⟩
  change E.graphBound (1 / 2) (U v) (C * ‖z‖)
  simpa only [one_mul] using powerGraphBoundInterpolate E E hE hE zero_le_one zero_le_one U
    (zero_le_one.trans hC) ((S.displacement f).toLinearIsometry.norm_toContinuousLinearMap_le.trans hC)
    hEnd (1 / 2) (by constructor <;> norm_num) v z (by simpa only [one_mul] using hz)

/-- The actual Wick twist retains the half-energy graph uniformly.
Remove the ordinary displacement from the known full probe transport. -/
theorem response_literal_probe_twist_half_price (w : Field x) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (b : Label) {L : ℝ} (hL : 0 < L) :
    let f := responseProbe L (amplitude c.hbar b)
    ∃ C ≥ (1 : ℝ), ∀ {v z : x.H.E},
      Graph ((S.fock c.hbar).energy.power (1 / 2)) v z →
      (S.fock c.hbar).energy.graphBound (1 / 2) (a.twist S B (shift f) v) (C * ‖z‖) := by
  intro f
  let E := (S.fock c.hbar).energy
  have hf : Amplitude f := (response_scaled_label_weight (c := c) b hL L⁻¹ 0).1
  have hneg : (-f) = (-L⁻¹) • dilate L (amplitude c.hbar b) := by simp [f, responseProbe]
  have hn₂ : Amplitude (weightAmp (labelWeight 2) (-f)) := by
    rw [hneg]
    exact (response_scaled_label_weight (c := c) b hL (-L⁻¹) 2).2.1
  obtain ⟨C, hC, hp⟩ := response_literal_probe_half_price w a S B hx b hL
  obtain ⟨D, hD, hd⟩ := response_displacement_half_price (c := c) S (amplitude_neg hf) hn₂
  refine ⟨D * C, one_le_mul_of_one_le_of_one_le hD hC, fun {v z} hz => ?_⟩
  obtain ⟨p, hpGraph, hpNorm⟩ := hp (x.J v) z (by simpa only [x.J.symm_apply_apply] using hz)
  have hProbe : x.J.symm (w.W f (x.J v)) = S.displacement f (a.twist S B (shift f) v) := by
    rw [field_action x a S B hx w hf, x.J.symm_apply_apply, Shear.W_apply]
  change Graph (E.power (1 / 2)) (x.J.symm (w.W f (x.J v))) p at hpGraph
  obtain ⟨q, hq, hqn⟩ := hd hpGraph
  rw [hProbe, ← S.displacement_symm hf, LinearIsometryEquiv.symm_apply_apply] at hq
  refine ⟨q, hq, hqn.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpNorm (zero_le_one.trans hD)

/-- For the literal cut probe it is sufficient to propagate the clipped
moment through its Wick twist. The output moment retains coefficient one
on the twist's moment column, with a fixed half-energy correction. -/
theorem response_literal_probe_moment_of_twist (w : Field x) (a : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B)
    (b : Label) {L : ℝ} (hL : 0 < L) :
    let f := responseProbe L (amplitude c.hbar b)
    ∃ C ≥ (0 : ℝ), ∀ {v z y : x.H.E},
      Graph ((S.fock c.hbar).energy.power (1 / 2)) v z →
      ResponseMomentGraph S 2 (a.twist S B (shift f) v) y →
      ∃ q, ResponseMomentGraph S 2 (x.J.symm (w.W f (x.J v))) q ∧ ‖q‖ ≤ ‖y‖ + C * ‖z‖ := by
  intro f
  have hf : Amplitude f := (response_scaled_label_weight (c := c) b hL L⁻¹ 0).1
  obtain ⟨C, hC, hTwist⟩ := response_literal_probe_twist_half_price w a S B hx b hL
  obtain ⟨D, hD, hDisp⟩ := response_literal_probe_displacement_moment (c := c) S b hL
  refine ⟨D * C, mul_nonneg hD (zero_le_one.trans hC), fun {v z y} hz hy => ?_⟩
  obtain ⟨p, hp, hpn⟩ := hTwist hz
  obtain ⟨q, hq, hqn⟩ := hDisp hp hy
  rw [field_action x a S B hx w hf, x.J.symm_apply_apply, Shear.W_apply]
  refine ⟨q, hq, hqn.trans ?_⟩
  rw [mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpn hD)

end QG.Scalar.Fields
