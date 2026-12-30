import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareEntrance
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareRates
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareTail
import QG.Scalar.Dynamics.Einstein.Opening.OpeningJointBand

/-! Pass from the exact three cuts to the entire common displaced exit. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
open Radiation
open QG.Geometry (freeEnergy)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

variable {c : Constants} {L b : ℕ → ℝ} {W : Windows} {ρ : ℝ}
    {f : ℕ → Amp} {u : ℕ → Label} {hp : ∀ n, 0 < L n}

set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The comparison on a sharp square cap persists on the actual exit
of both raw rotations, uniformly over displaced joint columns. -/
theorem opening_square_exit (rot : OpeningRotation (lateShear c) hp b u
    (fun n => toEnergy c (f n))) {m : ℕ} (z : Fin m → Label)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n)
    (hρ : 0 < ρ) (hr : ∀ n, openingRadius W ρ (L n) < b n)
    (hx : MiddleInput b f) {v : ℕ → completedHilbert.E}
    (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v)
    (hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ 2 * (W.stage (L n^5):ℝ)^(-(23/32:ℝ)))
    {U₀ Ug : Auto}
    (pair : ∀ᶠ d : ℝ in atTop, ∀ R ≥ d^(-1/8:ℝ),
      R ≤ (W.stage (32*d/c.mass):ℝ)^(-11/16:ℝ)/2 →
      ∀ {v : completedHilbert.E}, (base c).F.energy.P (newtonColourBand d (1/4)) v = v →
        finiteCount (base c) ⌈d^3⌉₊ v → (Sq).P (Iic (R/4)) v = v →
        ‖U₀.symm v - Ug.symm v‖ ≤ 32 * (d^6)⁻¹ * ‖v‖) :
    ∀ᶠ n in atTop,
      let y : completedHilbert.E := pulseLabFrame (base c) completedSectors (L n) (L n • f n) (v n)
      ‖U₀.symm y - Ug.symm y‖ ≤ (L n)⁻¹ := by
  obtain ⟨hd,hRates⟩ := rot.square_rates z hL hb hu hρ hr
  have hCut := opening_square_entrance (c := c) hL hb hx hv (hRates.mono fun _ h => h.1)
  have hTail := opening_square_tail c W hL hb hx hv hSmall
  have hNorm := (hv.opening_band (completedSectors.joint_nonnegative c.quantum zero_le_one) hL).2
  filter_upwards [hd.eventually pair,hRates,hCut,hTail,hNorm,hL.eventually_ge_atTop 38]
    with n compare rates cut tail norm hLarge y
  obtain ⟨x,hxNorm,hxE,hxN,hxNear⟩ := cut
  let d := L n * normAmp (toEnergy c (f n))^2
  let R := (W.stage (L n^5):ℝ)^(-11/16:ℝ)/2
  let P := (Sq).P (Iic (R/4))
  let w := P x
  let E : Spectrum completedHilbert := (base c).F.energy
  let N : Spectrum completedHilbert := (base c).F.number
  let S := relativeEntry_countSquareEnergy c.hbar
  have hContract (q : completedHilbert.E) : ‖P q‖ ≤ ‖q‖ :=
    (fromSpectral (Sq)).toEvents.contract measurableSet_Iic _
  have hwE : E.P (newtonColourBand d (1/4)) w = w := by
    have h := DFunLike.congr_fun (wickVertexDyadic_observable_event_comp completedSectors
      (ShellObservable.charge c.hbar) S
      (measurable_fst (show MeasurableSet (newtonColourBand d (1/4)) from measurableSet_Icc))
      (measurableSet_Iic (a := R/4))) x
    change E.P (newtonColourBand d (1/4)) (P x) = P (E.P (newtonColourBand d (1/4)) x) at h
    exact h.trans (congrArg P hxE)
  have hwN : finiteCount (base c) ⌈d^3⌉₊ w := by
    have h := DFunLike.congr_fun (wickVertexDyadic_observable_event_comp completedSectors
      ShellObservable.number S (measurableSet_Iic (a := (⌈d^3⌉₊ : ℝ)))
      (measurableSet_Iic (a := R/4))) x
    change N.P (Iic (⌈d^3⌉₊ : ℝ)) (P x) = P (N.P (Iic (⌈d^3⌉₊ : ℝ)) x) at h
    exact h.trans (congrArg P hxN)
  have hwP : P w = w :=
    outer_projection_of_subset (Sq) measurableSet_Iic measurableSet_Iic Subset.rfl x
  have hw := compare R rates.2.2.1 rates.2.2.2 hwE hwN hwP
  have hOne : 1 ≤ L n := le_trans (by norm_num : (1:ℝ) ≤ 38) hLarge
  have hPos := hp n
  have hwNorm : ‖w‖ ≤ L n :=
    (hContract _).trans (hxNorm.trans (norm.2.2.1.trans
      (Real.rpow_le_self_of_one_le hOne (by norm_num))))
  have hPaid : ‖U₀.symm w - Ug.symm w‖ ≤ 32 * (L n^2)⁻¹ := by
    refine hw.trans ?_
    calc
      _ ≤ 32 * (L n^4)⁻¹ * L n :=
        mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) rates.2.1)
          (by norm_num)) hwNorm (norm_nonneg _) (by positivity)
      _ = 32 * (L n^3)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOne (by decide))) (by norm_num)
  have hDist : ‖y-w‖ ≤ 3 * (L n^2)⁻¹ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (P y) _).trans ?_
    change ‖y-P y‖ + ‖P y-P x‖ ≤ _
    rw [← map_sub]
    exact (add_le_add tail ((hContract _).trans hxNear)).trans_eq (by ring)
  calc
    _ ≤ ‖U₀.symm y - U₀.symm w‖ +
      (‖U₀.symm w - Ug.symm w‖ + ‖Ug.symm w - Ug.symm y‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (U₀.symm w) _).trans
        (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (Ug.symm w) _))
    _ ≤ 38 * (L n^2)⁻¹ := by
      rw [← map_sub U₀.symm,← map_sub Ug.symm,U₀.symm.norm_map,Ug.symm.norm_map,norm_sub_rev w y]
      linarith only [hDist,hPaid]
    _ ≤ L n * (L n^2)⁻¹ := mul_le_mul_of_nonneg_right hLarge (by positivity)
    _ = _ := by field_simp

end QG.Scalar.Dynamics.Einstein
