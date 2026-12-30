import QG.Scalar.Fields.Newton.Cubic.NewtonCubicShell
import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Laboratory.Communication.Controllers.JointInsertion

/-! Linear Stone columns of the translated Newton symbol on joint powers. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Measurements.Laboratory (jointLabelWeight ordinary_linear_joint_insertion)
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The physical weighted amplitude pays for each polynomial weight on the
joint graph, including at the infrared endpoint. -/
theorem newton_joint_label {g : Amp} (hg : Amplitude g) {m : ℕ}
    (hw : Amplitude (weightAmp (labelWeight m) g)) :
    Amplitude (weightAmp (jointLabelWeight m) g) ∧
      normAmp (weightAmp (jointLabelWeight m) g) ≤ normAmp (weightAmp (labelWeight m) g) := by
  simpa only [one_mul] using weightAmp_budget (w := jointLabelWeight m) (C := 1)
    hg (by unfold jointLabelWeight; fun_prop) hw zero_le_one (fun k => by
      have hk : 0 ≤ jointLabelWeight m k := by unfold jointLabelWeight; positivity
      have hLabel : labelWeight m k = jointLabelWeight m k * (1+‖k‖^(-3/4 : ℝ)) := rfl
      rw [hLabel, one_mul, abs_of_nonneg hk, abs_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right hk (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))

/-- The original Stone generator acts on all the same joint graphs with
one loss. The constants precede the choice of moving centre and velocity. -/
theorem newton_joint_stone {H : Hilbert} (S : Sectors H) (c : Constants) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧ ∀ {g : Amp}, Amplitude g →
      (∀ m, Amplitude (weightAmp (labelWeight m) g)) →
      let E := S.jointEnergy c.hbar 1
      ∃ (X : Spectrum H) (R : Module.End ℂ (movingEnergyCore E)),
        Stone X (fun t => S.displacement (t • g)) ∧
        (∀ v, Graph X.operator v.val (R v).val) ∧
        ∀ m, movingCoreBound R m (m+1) (K m * normAmp (weightAmp (labelWeight (m+1)) g)) := by
  choose K hK price using ordinary_linear_joint_insertion S c.quantum
  refine ⟨K,fun m => (hK m).le,?_⟩
  intro g hg hw E
  obtain ⟨X,hX⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  refine ⟨X,?_⟩
  suffices h : ∃ R : Module.End ℂ (movingEnergyCore E), (∀ v, Graph X.operator v.val (R v).val) ∧
      ∀ m, movingCoreBound R m (m+1) (K m * normAmp (weightAmp (labelWeight (m+1)) g)) by
    obtain ⟨R,hR,prices⟩ := h
    exact ⟨R,hX,hR,prices⟩
  apply movingCore_lift X.operator 1
    (fun m => K m * normAmp (weightAmp (labelWeight (m+1)) g))
  intro m v
  obtain ⟨hG,hGN⟩ := newton_joint_label hg (hw (m+1))
  obtain ⟨y,hy,z,hz,hzN⟩ := price m hg hG hX (movingCorePower_graph E (m+1) v)
  exact ⟨y,hy,z,hz,hzN.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hGN (hK m).le) (norm_nonneg _))⟩

end QG.Scalar.Fields
