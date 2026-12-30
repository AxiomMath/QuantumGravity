import QG.Scalar.Dynamics.Radiation.SoftModes.PulseSignedModes
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseCubicEnergy

/-! Spatial homogeneity of the full third derivative and the eight
signed terms of the physical cubic. -/

noncomputable section
open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open private cubicJet_line_derivative from QG.Boson.Symbol.CubicJet

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

private theorem pulse_jet_scale_diagonal (r : ℝ) (J : CubicJet) :
    cubicJetDifferential (fun _ => pulseJetScale r J) =
      (r : ℂ)^2 * cubicJetDifferential (fun _ => J) := by
  have h (t : ℝ) : cubicJetFun ((t : ℂ) • pulseJetScale r J) =
      (r : ℂ)^2 * cubicJetFun ((t : ℂ) • J) := by
    have he : ((t : ℂ) • pulseJetScale r J) = pulseJetScale r ((t : ℂ) • J) := by
      simp only [pulseJetScale, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd,
        smul_comm (t : ℂ) (r : ℂ),
        smul_comm (t : ℂ) ((r : ℂ)^2)]
    rw [he]
    simp only [cubicJetFun,pulseJetScale,curvatureJet_scale,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul]
    ring
  rw [← cubicJet_line_derivative,← cubicJet_line_derivative,funext h,iteratedDeriv_const_mul_field]

private theorem pulse_jet_scale (r : ℝ) (u : Fin 3 → CubicJet) :
    symmetrizedTrilinear cubicJetDifferential (fun i => pulseJetScale r (u i)) =
      (r : ℂ)^2 * symmetrizedTrilinear cubicJetDifferential u := by
  have h (s : Finset (Fin 3)) : ∑ i ∈ s, pulseJetScale r (u i) = pulseJetScale r (∑ i ∈ s, u i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp [pulseJetScale]
      rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,ih]
      simp only [pulseJetScale,Prod.fst_add,Prod.snd_add,smul_add,Prod.mk_add_mk]
  erw [← cube_alternating cubicJetDifferential (fun i => pulseJetScale r (u i)),
    ← cube_alternating cubicJetDifferential u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h]
  erw [pulse_jet_scale_diagonal r (∑ i ∈ s, u i), mul_left_comm]
  rfl

private theorem pulse_tensor_modes (c : Constants) (z : Label) (k : Shell 3) (hk : ∀ j, k j ≠ 0) :
    symmetrizedTrilinear cubicJetDifferential (fun j => pulseFourierJet z (k j)) =
      (∏ j, (pulseLegScale c (k j) : ℂ)) * (momentumRadius k : ℂ)^2 *
        ∑ b, pulseModeTensor (amplitude c.hbar z) k b := by
  let r := momentumRadius k
  let v (j : Fin 3) (b : Bool) :=
    pulseSignedLeg r (k j) b (pulseLegMode (amplitude c.hbar z) (k j) b)
  let D := symmetrizedTrilinear cubicJetDifferential
  simp_rw [fun j => pulseFourierJet_signed c z (hk j) (momentumRadius_pos hk)]
  rw [D.map_smul_univ,smul_eq_mul,pulse_jet_scale,D.map_sum v,mul_assoc]
  rfl

private theorem pulse_mul_three_bool (A B C : Bool → ℂ) :
    (∑ i, A i) * (∑ i, B i) * (∑ i, C i) =
      ∑ b : Fin 3 → Bool, A (b 0) * B (b 1) * C (b 2) := by
  simpa [Fin.prod_univ_three] using
    (Fintype.prod_sum (κ := fun _ : Fin 3 => Bool) (fun i j => ![A,B,C] i j))

/-- The same mixed contraction with a prescribed normalization of each
leg and a sign multiplier only on the tensor leg. -/
theorem pulse_mixed_modes (f : Amp) (k : Shell 3) (w : Fin 3 → ℂ) (s : Bool → ℂ) :
    (∑ i, ∑ j, (w 0 * ∑ b, s b * pulseLegMode f (k 0) b (tt i j)) * ((k 1 i * k 2 j : ℝ) : ℂ)) *
        (w 1 * ∑ b, pulseLegMode f (k 1) b sc) * (w 2 * ∑ b, pulseLegMode f (k 2) b sc) =
      (∏ i, w i) * ∑ b, s (b 0) * pulseModeMixed f k b := by
  let A (b : Bool) := ∑ i, ∑ j, s b * pulseLegMode f (k 0) b (tt i j) * ((k 1 i * k 2 j : ℝ) : ℂ)
  have hA : (∑ i, ∑ j, (w 0 * ∑ b, s b * pulseLegMode f (k 0) b (tt i j)) *
        ((k 1 i * k 2 j : ℝ) : ℂ)) = w 0 * ∑ b, A b := by
    simp only [A,Fintype.sum_bool,Finset.sum_add_distrib,add_mul,mul_add,Finset.mul_sum,mul_assoc]
  rw [hA,Fin.prod_univ_three]
  let B (b : Bool) := pulseLegMode f (k 1) b sc
  let C (b : Bool) := pulseLegMode f (k 2) b sc
  have he (b : Fin 3 → Bool) :
      s (b 0) * pulseModeMixed f k b = A (b 0) * B (b 1) * C (b 2) := by
    simp only [A,B,C,pulseModeMixed,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  simp_rw [he]
  rw [← pulse_mul_three_bool]
  dsimp only [B,C]
  ring

theorem pulsePhysicalCubic_modes (c : Constants) (z : Label) (k : Shell 3) (hk : ∀ j, k j ≠ 0) :
    pulsePhysicalCubic c z k = ∑ b, pulseEnergyMode c (amplitude c.hbar z) k b := by
  have hM : pulseFourierMixed z k = (∏ i, (pulseLegScale c (k i):ℂ)) *
      ∑ b, pulseModeMixed (amplitude c.hbar z) k b := by
    simp only [pulseFourierMixed,pulseFourierSlice_signed c z (hk 0),
      pulseFourierSlice_signed c z (hk 1),pulseFourierSlice_signed c z (hk 2)]
    simpa only [one_mul] using pulse_mixed_modes (amplitude c.hbar z) k
      (fun i => (pulseLegScale c (k i):ℂ)) (fun _ => 1)
  rw [pulsePhysicalCubic,pulse_tensor_modes c z k hk,hM]
  simp only [pulseEnergyMode,pulseModeFactor,pulseAngular,← Finset.mul_sum,
    Finset.sum_add_distrib,← Finset.sum_div]
  ring

end QG.Scalar.Dynamics.Radiation
