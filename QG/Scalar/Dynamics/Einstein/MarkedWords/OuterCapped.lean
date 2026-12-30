import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockMotion
import QG.Scalar.Dynamics.Einstein.MarkedWords.ConversionFixed
import QG.Scalar.Dynamics.Einstein.MarkedWords.NewtonSquare

noncomputable section

open Filter
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest)
open QG.Scalar.Integration.RegisteredSpeciesCompression (PairDyads)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem capped_motion_of_outer_bands {c : Constants} {B M : ℝ}
    {V : Unitary completedHilbert completedHilbert} {S : ℝ → ℝ}
    (hBands : OuterBands c B M V)
    (hSquare : ∀ K ≥ (1 : ℝ), ∀ᶠ d : ℝ in atTop, ∀ v, ShiftCap c (K*d) v →
      SquareCap c (K*d^(17/20 : ℝ)) v →
      SquareCap c (S K*d^(17/20 : ℝ)) (V v) ∧
        SquareCap c (S K*d^(17/20 : ℝ)) (V.symm v))
    (sign : Bool) : CappedMotion c (fun _ => if sign then V else V.symm) := by
  intro K hK
  let D := max K (max (M*K) (S K))
  refine ⟨D, le_max_left .., ?_⟩
  intro N _
  filter_upwards [eventually_gt_atTop (0 : ℝ), hSquare K hK] with d hd hSquare _ v hv hvSquare
  let U : Unitary completedHilbert completedHilbert := if sign then V else V.symm
  have hEnergyBound : M*(K*d) ≤ D*d := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left (M*K) (S K)).trans (le_max_right ..)) hd.le
  have hSquareBound : S K*d^(17/20 : ℝ) ≤ D*d^(17/20 : ℝ) :=
    mul_le_mul_of_nonneg_right ((le_max_right (M*K) (S K)).trans (le_max_right ..))
      (Real.rpow_nonneg hd.le _)
  have hEnergy := hBands.transfer (K*d) (mul_pos (zero_lt_one.trans_le hK) hd) v hv
  have hCaps : ShiftCap c (M*(K*d)) (U v) ∧ SquareCap c (S K*d^(17/20 : ℝ)) (U v) := by
    obtain ⟨hBefore, hAfter⟩ := hSquare v hv hvSquare
    cases sign
    · exact ⟨hEnergy.2, hAfter⟩
    · exact ⟨hEnergy.1, hBefore⟩
  refine ⟨U v, hCaps.1.mono hEnergyBound, ShiftRows.square_cap_mono hCaps.2 hSquareBound,
    (U.norm_map v).le, ?_⟩
  change ‖U v - U v‖ ≤ d^(-N)*‖v‖
  rw [sub_self, norm_zero]
  exact mul_nonneg (Real.rpow_nonneg hd.le _) (norm_nonneg _)

/-- Conversion preserves the clipped-square cap and pays only the
ordinary band enlargement in the joint comparison column. -/
theorem conversion_capped_motion
    {c : Constants} {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    {V : Unitary completedHilbert completedHilbert}
    (h : QG.Scalar.Integration.RegisteredSpeciesBlocks.Installed D c s stage ha L B first V)
    (hB : 0 < B) (hBands : OuterBands c B 3 V) (sign : Bool) :
    CappedMotion c (fun _ => if sign then V else V.symm) :=
  capped_motion_of_outer_bands (S := id) hBands (fun _ hK => conversion_square_fixed h hB hBands hK) sign

/-- The installed Newton subtraction satisfies both caps on the actual
output column for either sign. -/
theorem newton_capped_motion (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N j₀ first : ℕ} {ε Ec δ a : ℝ} {W : Windows}
      {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 ε j₀ W}
      (Y : NewtonRows Z visible Ec δ a) (g : Bump) (dist : ℕ → ℝ) (t : Bool)
      {s : Schedule} {B : ℝ} {T : Bool → ℕ → Op completedHilbert}
      {V : Unitary completedHilbert completedHilbert}, 0 < B →
      FromRows c s visible first (fun j => W.stage (r j))
        Y.K (Y.A t) (nearTest c g dist) T 1 B V →
      ∀ sign : Bool, CappedMotion c (fun _ => if sign then V else V.symm) := by
  filter_upwards [newton_subtraction_square c] with visible hSquare
  intro N j₀ first ε Ec δ a W cube Z Y g dist t s B T V hB hRows sign
  exact capped_motion_of_outer_bands (S := fun K => K+1) hRows.bands (hSquare Y g dist t hB hRows) sign

end QG.Scalar.Dynamics.Radiation
