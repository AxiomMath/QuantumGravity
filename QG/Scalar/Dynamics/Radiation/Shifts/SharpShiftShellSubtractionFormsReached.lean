import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsInstalled
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActive

/-! The geometry of the reached interval places all changing legs outside
the main band. This converts the installed form to the outside form. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest)
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Canonical.RadialDelay (Bump Windows)

namespace QG.Scalar.Dynamics.Radiation

open private impulseOutside_measurable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseBand
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem retained_annulus_frequency {c : Constants} {u s ℓ : ℝ}
    (hu : 1 ≤ u) (hs : u ^ (2/3 : ℝ) ≤ s) :
    wickVertexDyadic_annulus s ℓ ⊆ {k | frequency c k ≤
      shellSubtractionActiveFrequency c / Real.sqrt u} := by
  intro k hk
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hRoot : Real.sqrt u ≤ s := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hu (by norm_num)).trans hs
  have hk' : ‖k‖ ≤ 6/s := hk.2
  have hc : 0 ≤ c.length := Real.sqrt_nonneg _
  calc
    frequency c k ≤ c.length * (6/s) := mul_le_mul_of_nonneg_left hk' hc
    _ = (6*c.length)/s := by ring
    _ ≤ shellSubtractionActiveFrequency c / Real.sqrt u :=
      div_le_div₀ (zero_le_one.trans (le_max_left _ _)) (le_max_right _ _)
        (Real.sqrt_pos_of_pos hu₀) hRoot

private theorem retained_near_frequency {c : Constants} {u : ℝ} {j : ℕ}
    (hu : 1 ≤ u) (hj : u ≤ r j) :
    nearBand c j ⊆ {k | frequency c k ≤ shellSubtractionActiveFrequency c / Real.sqrt u} := by
  intro k hk
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  calc
    frequency c k ≤ 1 / Real.sqrt (r j) := by simpa only [one_div] using hk.2
    _ ≤ shellSubtractionActiveFrequency c / Real.sqrt u :=
      div_le_div₀ (zero_le_one.trans (le_max_left _ _)) (le_max_left _ _) (Real.sqrt_pos_of_pos hu₀)
        (Real.sqrt_le_sqrt hj)

/-- An incident lower edge tending to infinity and a separated main
frequency band suffice for both literal local and global outside forms. -/
theorem shell_subtraction_newton_reached_forms
    {c : Constants} {N j₀ visible first : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)
    {s : Schedule} {B : ℝ} (hB : 0 < B) {T₀ T₁ : Bool → ℕ → Op completedHilbert}
    {V₀ V₁ : Unitary completedHilbert completedHilbert}
    (g : Bump) (dist width : ℕ → ℝ)
    (h₀ : FromRows c s visible first (fun j => W₀.stage (r j)) Y.K (Y.A false)
      (nearTest c g dist) T₀ 1 B V₀)
    (h₁ : FromRows c s visible first (fun j => W₀.stage (r j)) Y.K (Y.A true)
      (nearTest c g dist) T₁ 1 B V₁)
    (hFirst : visible + 7 ≤ first)
    (hSelect : ∀ j ≥ first, ∀ v : completedHilbert.E,
      let z := middle c visible (fun k => W₀.stage (r k)) j v
      ∑ i ∈ Finset.Icc (j - 7) (j + 4),
        outerVisibleCarrierProjection completedSectors c visible i (fun k => W₀.stage (r k)) z = z)
    (hRawRows : ∀ t i, Raw c visible first (fun j => W₀.stage (r j)) (Y.K i) (Y.A t i) 1)
    (hWidth : ∀ j, 0 < width j ∧ width j ≤ (r j ^ 500)⁻¹ ∧ 24*width j ≤ 1)
    (hTransfer : ∀ j, NewtonPositionTransfer c j (nearTest c g dist j) (width j))
    (hPaid : ∀ (t i : Bool) j, first ≤ j → 24*width j *
      ‖difference c visible (fun k => W₀.stage (r k)) ((if t then T₁ else T₀) i) j‖ ≤ 1)
    (θ : ℝ) (p q : ℝ → ℝ) (hp : Tendsto p atTop atTop)
    (J : ℝ → Set ℝ) (hJ : ∀ d, MeasurableSet (J d))
    (hSeparation : ∀ᶠ d : ℝ in atTop, ∀ ν ∈ J d,
      shellSubtractionActiveFrequency c / Real.sqrt (p d / (c.mass * (16*64*10^5))) < ν)
    (t : Bool) :
    ShellSubtractionReachedOutsideForms c s visible first (fun j => W₀.stage (r j)) Y.K
      (nearTest c g dist) (if t then T₁ else T₀) 1 B θ p q J hJ := by
  intro m
  obtain ⟨L, hL, hForm⟩ := shell_subtraction_newton_form_on_interval Y g dist width h₀ h₁
    hFirst hSelect hRawRows (fun j => ⟨(hWidth j).1, (hWidth j).2.2⟩) hTransfer hPaid m
  obtain ⟨late, hLate⟩ := eventually_atTop.mp (shell_subtraction_newton_late_prices Z)
  let B₀ : ℝ := c.mass * (16*64*10^5)
  let R (d : ℝ) := p d / B₀
  let C : ℝ := 24 * (m : ℝ) * 2^(m+1)
  have hMass : 0 < c.mass := reached_prefix_mass_pos
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hR : Tendsto R atTop atTop := by
    simpa only [R, div_eq_mul_inv, mul_comm] using hp.const_mul_atTop (inv_pos.mpr hB₀)
  refine ⟨L, hL, ?_⟩
  filter_upwards [hp.eventually_gt_atTop (8*B), hR.eventually_ge_atTop 1,
    hR.eventually_ge_atTop (r late), hR.eventually_ge_atTop C, hSeparation]
    with d hd hOne hStart hCost hApart
  intro W sign I hI G v hv y hy
  let V : Set Space3 := {k | frequency c k ∉ J d}
  have hV : MeasurableSet V := impulseOutside_measurable c (hJ d)
  have hRad (k l : Space3) (hkl : ‖k‖ = ‖l‖) : k ∈ V ↔ l ∈ V := by
    change (c.length * ‖k‖ ∉ J d) ↔ (c.length * ‖l‖ ∉ J d)
    rw [hkl]
  have hLow : {k : Space3 | frequency c k ≤ shellSubtractionActiveFrequency c / Real.sqrt (R d)} ⊆ V :=
    fun _ hk hBand => (hApart _ hBand).not_ge hk
  have hjLate (j : ℕ) (hj : R d ≤ r j) : late ≤ j := by
    by_contra! h
    exact (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) h).not_ge (hStart.trans hj)
  have hLower (j : ℕ) (hj : p d / 16 / 64 ≤ c.mass*(10^5*r j)) : R d ≤ r j := by
    apply (div_le_iff₀ hB₀).mpr
    dsimp only [B₀]
    linarith only [hj]
  have hLocalLower (j : ℕ) (hj : p d/16 ≤ 4*(c.mass*r j)) : R d ≤ r j := by
    apply hLower
    have h₁' : 0 ≤ c.mass*r j := (mul_pos hMass (radialDyad_pos j)).le
    linarith only [hj, h₁']
  obtain ⟨hMeas, hInterval⟩ := shell_subtraction_reached_interval_bounds hB
    (show B < p d/8 by linarith) hI
  have hLo : 0 ≤ p d/16 := by linarith
  have hSubset : I ⊆ Ici (p d/16) := fun z hz => by
    have h := (hInterval hz).1
    change p d/16 ≤ z
    linarith only [h]
  change |(⟪W v,W (Complex.I • y)⟫_ℂ).re| ≤ L * ‖W v‖^2
  refine hForm hV hRad hMeas hLo hSubset _ late hLate ?_ ?_ t sign G v hv y hy
  · intro j hj
    have hRj := hLower j hj
    refine ⟨hjLate j hRj, fun b i hi => ?_⟩
    have hPower : (R d)^(2/3:ℝ) ≤ r (Z.window.d+i) := by
      calc
        _ ≤ (r j)^(2/3:ℝ) := Real.rpow_le_rpow (zero_le_one.trans hOne) hRj (by norm_num)
        _ ≤ r j ^ 16 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
        _ ≤ _ := hi.2.le
    exact (retained_annulus_frequency hOne hPower).trans hLow
  · intro j hj
    have hRj := hLocalLower j hj
    have hJ₀ := radialDyad_pos j
    have hJ₁ : 1 ≤ r j := one_le_pow₀ (by norm_num)
    have hFee : C * width j ≤ 1 := by
      have hC : 0 ≤ C := by dsimp [C]; positivity
      have hP : r j ≤ r j ^ 500 := le_self_pow₀ hJ₁ (by decide)
      have hCP : C ≤ r j ^ 500 := (hCost.trans hRj).trans hP
      exact (mul_le_mul_of_nonneg_left (hWidth j).2.1 hC).trans
        ((mul_le_mul_of_nonneg_right hCP (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity)))
    refine ⟨hjLate j hRj, (retained_near_frequency hOne hRj).trans hLow, ?_,
      fun b i hi => ?_⟩
    · calc
        _ = C * width j := by dsimp [C]; ring
        _ ≤ 1 := hFee
    · exact (retained_annulus_frequency hOne
        ((Real.rpow_le_rpow (zero_le_one.trans hOne) hRj (by norm_num : 0 ≤ (2/3:ℝ))).trans
          hi.2)).trans hLow

end QG.Scalar.Dynamics.Radiation
