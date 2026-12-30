import QG.Scalar.Dynamics.Radiation.SoftModes.PowerPlacementCap
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadMotionRapid
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquare
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadEnergy
import QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded

/-! Joint square and energy placement at broad moving centres. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private movingFix_joint_tail from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingFix
open private PulseJointFix.square_support from QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingGuards
open private pulse_square_cut from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
open private broad_tail_absorb from QG.Scalar.Dynamics.Radiation.Shares.BroadExcluded
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The outer placement acts as the identity to every inverse-power order
when the centre's square moment times the radial stage tends to zero. -/
theorem PowerPlacementFix.broad {c : Constants} {W : Windows}
    {U : Unitary (base c).H (base c).H} (h : PowerPlacementFix (base c) W U)
    {L : ℕ → ℝ} {y : ℕ → Amp} (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hsmall : Tendsto (fun n => xNorm 1 (y n)^2 * (1 + (W.stage ((L n)^5) : ℝ)))
      atTop (𝓝 0)) :
    BroadMotion (base c) completedSectors L (fun n => L n • toAmp c (y n))
      (fun n => L n • toAmp c (y n)) (fun _ => U) := by
  obtain ⟨r, hr, hFix⟩ := h
  have hm : 0 < c.mass := reached_prefix_mass_pos
  let V : Unitary completedHilbert completedHilbert := U
  have hF : (base c).F = completedSectors.fock c.hbar := rfl
  let t := c.mass^2 * r / c.hbar^2
  have ht : 0 < t := div_pos (mul_pos (sq_pos_of_pos hm) hr) (sq_pos_of_pos c.quantum)
  have hMargin : 0 < t * c.hbar / 2 := div_pos (mul_pos ht c.quantum) (by norm_num)
  have hStage := hsmall.eventually_le_const hMargin
  refine broadMotion_of_rapid hL ?_
  intro φ hφ R D v hv p hp
  let l := L ∘ φ
  have hl : Tendsto l atTop atTop := hL.comp hφ
  have hLabels := hy.comp hφ
  have hp' : 0 < p+1 := add_pos hp one_pos
  have hEnergy := hv.cut completedSectors hF hl hLabels.centre (p+1) hp'
  have hSquare := hv.square hl hLabels hp'
  filter_upwards [hl.eventually_ge_atTop (4 : ℝ), hl.eventually_ge_atTop c.mass⁻¹,
    hl.eventually hFix, hl.eventually (softGuard_stage_lower W ht), hφ.eventually hStage,
    hLabels.smooth, hEnergy, hSquare, hv.1]
    with n hLarge hMass hFix hFloor hStage hSmooth hEnergy hSquare hInput
  let s := 1 + (W.stage ((l n)^5) : ℝ)
  let e := c.mass * (l n)^3
  let q := c.mass^2 * (r/s)
  let J := t/s
  let E := (completedSectors.fock c.hbar).energy
  let u : completedHilbert.E :=
    pulseLabFrame (base c) completedSectors (l n) (l n • toAmp c (y (φ n))) (v n)
  have hs : 0 < s := by dsimp [s]; positivity
  have hUnits : q / c.hbar^2 = J := by dsimp [q, J, t]; ring
  have hCentre : responseCoherentSquareCenter (toAmp c (y (φ n))) ≤ J/2 := by
    refine (softLabel_squareCenter c (hSmooth.1 1)).trans ?_
    change xNorm 1 (y (φ n)) ^ 2 * s ≤ t * c.hbar / 2 at hStage
    dsimp only [J]
    rw [div_le_iff₀ c.quantum, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    change xNorm 1 (y (φ n)) ^ 2 * (s * 2) ≤ t * c.hbar
    rw [← mul_assoc]
    linarith only [hStage]
  obtain ⟨(w : completedHilbert.E), hwNear, _, _, hwEnergy⟩ := hEnergy
  obtain ⟨z, hzNear, hzSupport⟩ := hSquare hFloor hCentre
  have hCap : (l n)^(201/200 : ℝ) ≤ e := by
    have hl₁ : 1 ≤ l n := (by norm_num : (1 : ℝ) ≤ 4).trans hLarge
    calc
      _ ≤ (l n)^2 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hl₁ (by norm_num)
      _ ≤ (c.mass * l n) * (l n)^2 := le_mul_of_one_le_left (sq_nonneg _)
        (by simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hm).mp hMass)
      _ = e := by dsimp [e]; ring
  have hEnergyZero : E.P (Ioi e) w = 0 := by
    have hw : E.P (Iic e) w = w := boundedEnergy_mono hCap hwEnergy
    have hSum := rareReturn_spectral_compl E e w
    rw [hw] at hSum
    exact add_left_cancel (hSum.trans (add_zero w).symm)
  have hEnergyTail : ‖E.P (Ioi e) u‖ ≤ (l n)^(-(p+1)) * D n := by
    rw [← sub_zero (E.P (Ioi e) u), ← hEnergyZero, ← map_sub]
    exact (response_projection_contract (x := base c) E measurableSet_Ioi (u-w)).trans hwNear
  have hSquareZero : responseSquareCut completedSectors J z = 0 := by
    apply completedSectors.ext
    intro m
    filter_upwards [responseSquareObservable.spectral_event completedSectors (Ici J)
      measurableSet_Ici m z, hzSupport m, wave_zero completedSectors m] with k hEvent hSupport hZero
    rw [hZero, responseSquareCut, hEvent]
    split_ifs with hk
    · by_contra hNonzero
      exact (hSupport hNonzero).not_ge hk
    · rfl
  have hSquareTail : ‖((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P
      (Ici q) u‖ ≤ (l n)^(-(p+1)) * D n := by
    rw [pulse_square_cut, hUnits, ← sub_zero (responseSquareCut completedSectors J u),
      ← hSquareZero, ← map_sub]
    exact (response_projection_contract (x := base c) (responseSquareObservable.spectral completedSectors)
      measurableSet_Ici (u-z)).trans hzNear
  have hJoint (a : completedHilbert.E) (ha : E.P (Iic e) a = a)
      (hsq : ((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Iio q) a = a) :
      V a = a := by
    apply hFix a ha
    intro m
    filter_upwards [PulseJointFix.square_support (x := base c) (S := completedSectors) hsq m] with k hk σ hσ
    have hn : completedSectors.wave m a k ≠ 0 := fun hz => hσ (by rw [hF]; exact congrFun hz σ)
    change _ < Real.sqrt (r/s)^2
    rw [Real.sq_sqrt (by positivity)]
    exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hm)).mp (hk hn)
  have hl₀ : 0 < l n := (by norm_num : (0 : ℝ) < 4).trans_le hLarge
  have hD : 0 ≤ D n := (norm_nonneg _).trans hInput.2.2
  change ‖V u - u‖ ≤ (l n)^(-p) * D n
  calc
    _ ≤ 2 * (‖E.P (Ioi e) u‖ +
        ‖((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Ici q) u‖) :=
      movingFix_joint_tail completedSectors c V e q u hJoint
    _ ≤ 2 * ((l n)^(-(p+1)) * D n + (l n)^(-(p+1)) * D n) :=
      mul_le_mul_of_nonneg_left (add_le_add hEnergyTail hSquareTail) (by norm_num)
    _ = 4 * ((l n)^(-(p+1)) * D n) := by ring
    _ ≤ _ := broad_tail_absorb hl₀ hLarge hD

end QG.Scalar.Dynamics.Radiation
