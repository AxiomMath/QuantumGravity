import QG.Scalar.Fields.Newton.Activation.ShortEnergyCut
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Fields.Newton.Activation.ShortJet
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! The upper physical cut on a fixed stage at each short weight. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The stage label bound pays the physical cut with either short weight
needed by the spin compression. -/
theorem short_spin_tail {H : Hilbert} (S : Sectors H) (c : Constants) (j : ℕ)
    {a : ℝ} (ha : 0 < a) (q m : ℕ) (hm : m ≤ q + 1) :
    ∃ C ≥ (1 : ℝ), ∀ {L r : ℝ}, 1 ≤ L → 1 ≤ r → L ≤ (j+1 : ℝ)*r →
      ∀ {f : Amp}, Amplitude f →
        (∀ l, Amplitude (weightAmp (labelWeight l) f)) → Amplitude (toEnergy c f) →
        normAmp (weightAmp (labelWeight (shortOrder q)) f) ≤ j+1 →
        let e := normAmp (toEnergy c f)^2
        c.mass*a*r ≤ 4*(L*e) → L*e ≤ 2*(c.mass*a)*r →
        let J := S.jointEnergy c.hbar 1
        let V := (S.displacement (L • f)).trans (S.scaling L)
        let P := (S.fock c.hbar).energy.P (Iic (c.mass*(4*a*r)))
        ∀ v : movingEnergyCore J, ‖V v.val - P (V v.val)‖ ≤ C * shortWeight J L m v := by
  let B : ℝ := j+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  let b := c.mass*a / (4*B)
  have hb : 0 < b := div_pos (mul_pos hMass ha) (by positivity)
  obtain ⟨C, hC, hCut⟩ := short_jet_energy_cut (c := c) S ha hb j m
  refine ⟨C, hC, ?_⟩
  intro L r hL hr hRatio f hf hfW hfE hLabel e hLow hUpper J V P v
  have hLpos := zero_lt_one.trans_le hL
  have hbL : b * L ≤ c.mass*a*r/4 := by
    calc
      _ ≤ b * (B*r) := mul_le_mul_of_nonneg_left hRatio hb.le
      _ = _ := by dsimp only [b]; field_simp [hB.ne']
  have hbE : b ≤ e := by
    apply (mul_le_mul_iff_right₀ hLpos).mp
    linarith only [hbL, hLow]
  have hLabelOrder : m + 1 ≤ shortOrder q := by unfold shortOrder; omega
  have hSize : normAmp (weightAmp (labelWeight (m + 1)) f) ≤ j+1 :=
    (QG.Scalar.Laboratory.newton_lower_label hLabelOrder hf (hfW (shortOrder q))).2.trans hLabel
  let E := (S.fock c.hbar).energy
  let w := newtonJointToFree S c v
  have hw := movingCorePower_graph E m w
  have hTail := (hCut hL hf hfW hfE hSize hbE (zero_lt_one.trans_le hr) hw).1 hUpper
  have hOrder : (m : ℝ) ≤ ((32*m : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 32*m by omega)
  obtain ⟨z, hz, hzN⟩ := powerMono (S.joint_nonnegative c.quantum zero_le_one)
    hOrder (movingCorePower_graph J (32*m) v)
  have hJoint : ‖movingCorePower J m v‖ ≤ ‖movingCorePower J (32*m) v‖ := by
    rwa [graphUnique hz (movingCorePower_graph J m v)] at hzN
  calc
    _ ≤ C * (L⁻¹^m * ‖movingCorePower E m w‖) := hTail
    _ ≤ C * shortWeight J L m v := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((newton_joint_to_free_power S c m v).trans hJoint) (by positivity)) (zero_le_one.trans hC)

end QG.Scalar.Fields
