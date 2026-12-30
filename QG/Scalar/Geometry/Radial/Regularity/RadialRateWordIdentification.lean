import QG.Scalar.Geometry.Radial.Regularity.RadialHighCompletedRate
import QG.Scalar.Geometry.Radial.Regularity.RadialStrongProfileTime

/-! Identification of every ordered physical amplitude word from the
uncommuted affine equation by weak differentiation. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Scalar.Fields
open private realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel
open private strong_readout_eq from QG.Scalar.Geometry.Radial.Evolution.RadialLinearPhaseTime
open private radial_native_spatial_words from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedFourierRate

/-- An uncommuted velocity or Cartesian configuration gradient of the
original energy amplitude. -/
def radialPhysicalField (w : Amp) (c : Component) (b : Option Axis) : Function3 :=
  match b with
  | none => velocity w c
  | some a => partialD (position w c) a

theorem radial_physical_field_jets {w : Amp} (hw : SmoothEnergy w) (m : ℕ)
    (c : Component) (b : Option Axis) : SpatialLpJets 2 m (radialPhysicalField w c b) := by
  cases b with
  | none =>
    exact ⟨velocity_smooth_order hw c, fun l hl => (radial_velocity_word_l2 l hl hw c).1⟩
  | some a =>
    refine ⟨fun n => partialD_smooth (position_smooth_order hw c (n+1)) a, fun l hl => ?_⟩
    simpa only [radialPhysicalField, spatialDerivative, List.foldr_append, List.foldr_cons,
      List.foldr_nil] using (radial_position_word_l2 (m := m) (l ++ [a]) (by simp)
        (by simpa only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] using hl) hw c).1

/-- The physical word of a smooth amplitude coincides with any weak row
whose order-zero projection is the affine phase read. -/
theorem radial_physical_word_identified {w : Amp} (hw : SmoothEnergy w) {m : ℕ}
    (c : Component) (b : Option Axis) (U : (l : List Axis) → l.length ≤ m → PhysicalL2)
    (hU : RadialWeakWords U)
    (hZero : radialLinearWord (coordinates 6 w) c b [] (by simp) = U [] (by simp))
    (l : List Axis) (hl : l.length ≤ m) :
    ⇑(U l hl) =ᵐ[volume] spatialDerivative (radialPhysicalField w c b) l := by
  let H := radial_physical_field_jets hw m c b
  let V (l : List Axis) (hl : l.length ≤ m) :=
    (H.mem l hl).toLp (spatialDerivative (radialPhysicalField w c b) l)
  have hV : RadialWeakWords V := radial_native_spatial_words H
  let i : RadialEnergySlotSix := ((⟨0,Fin.elim0⟩,c),b)
  have hi : radialRawProfileSixCLM i (coordinates 6 w) =
      radialLinearWord (coordinates 6 w) c b [] (by simp) := by
    rw [strong_readout_eq]
    rfl
  have hv : radialRawProfileSixCLM i (coordinates 6 w) = V [] (by simp) := by
    apply Lp.ext
    have h := radial_raw_profile_six_clm_ae hw i
    exact h.trans ((H.mem [] (by simp)).coeFn_toLp).symm
  have h0 : V [] (by simp) = U [] (by simp) := hv.symm.trans (hi.trans hZero)
  have h : V l hl = U l hl := by
    have hFourier : angularFourierL2 (V l hl) = angularFourierL2 (U l hl) := by
      apply Lp.ext
      exact ((radial_weak_word_spectrum hV l hl).trans
        (.of_forall fun k => by rw [h0])).trans (radial_weak_word_spectrum hU l hl).symm
    simpa only [radial_angularFourier_inverse] using congrArg realInverseAngular hFourier
  rw [← h]
  exact (H.mem l hl).coeFn_toLp

end QG.Scalar.Geometry.Dirichlet
