import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickMovingFix
import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingLowPrefix
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingBoundedCounts
import QG.Scalar.Integration.Registered

/-! Exact fixation of the joint pulse cap and of dilated outgoing bands. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Witness Canonical Fields Scattering QG.Approximation QG.Spectral
open private outgoing_bounded_energy_support
  from QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingLowPrefix
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
open private rareReturn_spectral_compl from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpectralTail

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H}

/-- The exact joint-cap hypothesis of `pulseCentre_fixed_joint_graph`. -/
def PulseJointFix (x : Realized c) (S : Sectors x.H) (U : Unitary x.H x.H) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ v : x.H.E,
    x.F.energy.P (Iic (L^(1/100:ℝ))) v = v →
    ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio (L^(-1/8:ℝ))) v = v →
    U v = v

namespace PulseJointFix

theorem symm {U : Unitary x.H x.H} (hU : PulseJointFix x S U) :
    PulseJointFix x S U.symm := by
  filter_upwards [hU] with L hL v hE hQ
  exact (U.symm_apply_eq.mpr (hL v hE hQ).symm)

theorem trans {U V : Unitary x.H x.H} (hU : PulseJointFix x S U) (hV : PulseJointFix x S V) :
    PulseJointFix x S (U.trans V) := by
  filter_upwards [hU, hV] with L hUL hVL v hE hQ
  change V (U v) = v
  rw [hUL v hE hQ, hVL v hE hQ]

private theorem square_support {q : ℝ} {v : x.H.E}
    (hQ : ((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Iio q) v = v) (n : ℕ) :
    ∀ᵐ k ∂volume, S.wave n v k ≠ 0 → c.mass^2 * ∑ i, frequency c (k i)^2 < q := by
  have h := (relativeEntry_countSquareEnergy c.hbar).spectral_event S (Iio q) measurableSet_Iio n v
  rw [hQ] at h
  filter_upwards [h] with k hk hn
  by_contra hBound
  rw [ite_eq_right (show (relativeEntry_countSquareEnergy c.hbar).value n k ∉ Iio q by
    simpa only [mem_Iio, relativeEntry_countSquareEnergy, ← mass_mul_frequency c, mul_pow,
      ← Finset.mul_sum] using hBound)] at hk
  exact hn hk

/-- Any positive, fixed square cap contains the shrinking joint cap. -/
theorem of_squareCap (hF : x.F = S.fock c.hbar) (U : Unitary x.H x.H) {R : ℝ} (hR : 0 < R)
    (hU : ∀ v, QG.Scalar.Integration.SquareCap x R v → U v = v) :
    PulseJointFix x S U := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hSmall := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)).eventually_lt_const
    (mul_pos (sq_pos_of_pos hMass) (sq_pos_of_pos hR))
  filter_upwards [hSmall] with L hL v _ hQ
  apply hU v
  intro n
  filter_upwards [square_support hQ n] with k hk σ hσ
  have hn : S.wave n v k ≠ 0 := fun hz => hσ (by rw [hF]; exact congrFun hz σ)
  have hRate : L^(-1/8 : ℝ) < c.mass^2 * R^2 := by
    simpa only [neg_div] using hL
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hMass)).mp ((hk hn).trans hRate)

/-- At radius `L^(3/250)`, the joint cap implies the ultrasoft outer test. -/
theorem of_outer (hF : x.F = S.fock c.hbar) (U : Unitary x.H x.H)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ v : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) →
      U v = v) :
    PulseJointFix x S U := by
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hSmall := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 29/1000)).eventually_lt_const
    (sq_pos_of_pos hMass)
  have hLarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/500)).eventually_ge_atTop
    c.mass⁻¹
  filter_upwards [eventually_ge_atTop (1 : ℝ), hSmall, hLarge] with L hL hSmall hLarge v hE hQ
  have hLp : 0 < L := zero_lt_one.trans_le hL
  let a := L^(3/250 : ℝ)
  have ha : 1 ≤ a := Real.one_le_rpow hL (by norm_num)
  have hTotal : L^(1/100 : ℝ) ≤ c.mass*a := calc
    L^(1/100 : ℝ) = c.mass * (c.mass⁻¹ * L^(1/100 : ℝ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hMass.ne', one_mul]
    _ ≤ c.mass * (L^(1/500 : ℝ) * L^(1/100 : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hLp.le _))
        hMass.le
    _ = c.mass*a := by
      rw [← Real.rpow_add hLp, show (1/500 : ℝ) + 1/100 = 3/250 by norm_num]
  have hPower : ((a^4)⁻¹)^2 = L^(-12/125 : ℝ) := by
    rw [inv_pow, ← pow_mul]
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le, ← Real.rpow_neg hLp.le]
    norm_num
  have hSquare : L^(-1/8 : ℝ) ≤ c.mass^2 * ((a^4)⁻¹)^2 := calc
    L^(-1/8 : ℝ) = L^(-(29/1000) : ℝ) * L^(-12/125 : ℝ) := by
      rw [← Real.rpow_add hLp, show (-(29/1000) : ℝ) + (-12/125) = -1/8 by norm_num]
    _ ≤ c.mass^2 * ((a^4)⁻¹)^2 := by
      rw [hPower]
      exact mul_le_mul_of_nonneg_right hSmall.le (Real.rpow_nonneg hLp.le _)
  apply hOuter ha v
  intro n
  have hEnergy := outgoing_bounded_energy_support (x := x) hE n
  rw [hF] at hEnergy
  filter_upwards [hEnergy, square_support hQ n] with k hk hs hn
  refine ⟨(hk hn).trans hTotal, fun i => ?_⟩
  have hLeg : frequency c (k i)^2 ≤ ∑ j, frequency c (k j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (frequency c (k j))) (Finset.mem_univ i)
  apply (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (inv_nonneg.mpr (pow_nonneg (zero_le_one.trans ha) _))).mp
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hMass)).mp
    ((mul_le_mul_of_nonneg_left hLeg (sq_nonneg c.mass)).trans_lt ((hs hn).trans_le hSquare))

end PulseJointFix

/-- Dilation places the outgoing band entirely in the fixed unit energy cap. -/
theorem pulseOutgoingBand_scaling_symm_fixed (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (U : Unitary x.H x.H) (hU : ∀ v, boundedEnergy x 1 v → U v = v) :
    ∀ᶠ L : ℝ in atTop, ∀ {R : ℝ}, R ≤ L^(9/10 : ℝ) → ∀ {v : x.H.E},
      rareReturnOutgoingBand x.F.energy v R (L^(9/10 : ℝ)) →
      U.symm (S.scaling L v) = S.scaling L v := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL R _ v hv
  let E := x.F.energy
  let V := x.F.scaling L
  let cap := L^(9/10 : ℝ)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hSupport : ∀ᵐ e ∂E.law v, e ∈ Iic cap :=
    hv.mono fun e he => show e ≤ cap by linarith [he.2.2]
  have hZero : E.law v (Ioi cap) = 0 := by
    rw [← compl_Iic]
    exact ae_iff.mp hSupport
  have hProj := rareReturn_spectral_compl E cap v
  rw [(lawZero E measurableSet_Ioi v).mp hZero, add_zero] at hProj
  have hLow := rareReturn_reached_comoving_cap S hF hLp cap (V v)
  change V (E.P (Iic cap) (V.symm (V v))) = E.P (Iic (cap/L)) (V v) at hLow
  rw [V.symm_apply_apply, hProj] at hLow
  have hCeil : cap/L ≤ 1 := (div_le_one hLp).mpr (by
    rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hScaled : boundedEnergy x 1 (V v) :=
    boundedEnergy_mono (x := x) hCeil hLow.symm
  have hScale : V = S.scaling L := by dsimp only [V]; rw [hF]; rfl
  rw [← hScale]
  exact U.symm_apply_eq.mpr (hU _ hScaled).symm

/-- Joint-cap fixation of the registered prefix on the elementary witness. -/
theorem pulseJointFix_elementary_prefix (F : FactorFamily (elementaryBoundary c))
    {R : ℝ} (hR : 0 < R) (hFix : RareReturnPrefixSquareFixation F R) :
    PulseJointFix (elementaryInputs c).witness completedSectors
      ((((F.emission.map.trans F.occupied.map).trans F.clockRotation.map.symm).trans
        F.binding.map).trans F.placement.map) :=
  PulseJointFix.of_squareCap rfl _ hR hFix

/-- Joint-cap fixation of the outer map on the elementary witness. -/
theorem pulseJointFix_elementary_outer (Uo : Unitary completedHilbert completedHilbert)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) →
      Uo v = v) :
    PulseJointFix (elementaryInputs c).witness completedSectors Uo :=
  PulseJointFix.of_outer (x := (elementaryInputs c).witness) (S := completedSectors) rfl Uo hOuter

/-- Joint-cap fixation of the registered prefix on any final cut. -/
theorem pulseJointFix_finalCut_prefix (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (ops : OperatingData completedHilbert)
    {R : ℝ} (hR : 0 < R) (hFix : RareReturnPrefixSquareFixation F R) :
    let f := QG.Scalar.Integration.registeredFactors F plan ops
    PulseJointFix (QG.Scalar.Integration.finalCut F plan ops) completedSectors
      ((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans
        f.placement) :=
  PulseJointFix.of_squareCap rfl _ hR hFix

/-- Joint-cap fixation of the outer map on any final cut. -/
theorem pulseJointFix_finalCut_outer (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (ops : OperatingData completedHilbert) (Uo : Unitary completedHilbert completedHilbert)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) →
      Uo v = v) :
    PulseJointFix (QG.Scalar.Integration.finalCut F plan ops) completedSectors Uo :=
  PulseJointFix.of_outer (x := QG.Scalar.Integration.finalCut F plan ops) (S := completedSectors) rfl Uo hOuter

end QG.Scalar.Dynamics.Radiation
