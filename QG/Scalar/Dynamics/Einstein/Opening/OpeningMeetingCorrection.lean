import QG.Scalar.Dynamics.Einstein.Opening.OpeningTransitionErrors
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourTests
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRaySum
import QG.Scalar.Dynamics.Einstein.Opening.OpeningCountGap
import QG.Scalar.Dynamics.Einstein.Opening.OpeningMeetingSeries
import QG.Scalar.Dynamics.Einstein.Opening.OpeningVisible

/-! The global colour correction at moving meeting energies. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Canonical.RadialDelay QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourInput newtonColourVisible newtonColourBand NewtonColourTests
  NewtonColourCorrection newton_colour_windows newton_colour_guards newtonLocalVacuum
  newton_ray_vacuum_iff newton_colour_mono)
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates
open private narrowSquare_borel from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private outer_energy_multiplier_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem eventually_opening_meeting_energy {p : ℝ → Prop} (hp : ∀ᶠ d in atTop, p d) :
    ∀ᶠ L : ℝ in atTop, ∀ d ≥ L^(99/100:ℝ), p d := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp hp
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).eventually_ge_atTop d₀]
    with L hL d hd
  exact hd₀ d (hL.trans hd)

private theorem opening_colour_tests {c : Constants} (s : Schedule) {visible first : ℕ}
    {stage : ℕ → ℕ} {K H : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {C : ℝ} (hC : 0 ≤ C) (hidden : Hidden c visible K C)
    (pos : Position c first near) (raw : Raw c visible first stage K H C) :
    ∀ᶠ L : ℝ in atTop, ∀ {d : ℝ}, L^(99/100:ℝ) ≤ d → ∀ {v F}, finiteCount (base c) ⌈L^4⌉₊ v →
      NewtonColourTests c s visible first stage K H near d L v F →
      NewtonColourCorrection c s visible stage K H near d ⌈L^4⌉₊ v F (L^(-31/32:ℝ)/8) := by
  have rate := tendsto_rpow_atTop (show 0 < (1/32:ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_opening_meeting_energy (newton_colour_windows c s first),
    eventually_ge_atTop (6*C),rate.eventually_ge_atTop 24] with L hL windows hCost hRate
  intro d hd v F hv test
  unfold NewtonColourCorrection
  intro E P T R j hj N hN x hx
  obtain ⟨I,_,hi,hFirst,_⟩ := windows d hd
  have hFirst' := hFirst j ((hi j).mpr hj)
  obtain ⟨right,row,left⟩ := test j hFirst' hj hN x hx
  have hCount : finiteCount (base c) ⌈L^4⌉₊ x := by
    rcases hx with rfl | rfl
    · exact hv
    · exact outer_energy_multiplier_finiteCount (x := base c) (narrowSquare_borel c s j) hv
  have hL₀ := zero_lt_one.trans_le hL
  have price : 2*C*((⌈L^4⌉₊ : ℝ)+1) * (L^6)⁻¹ ≤ L⁻¹ := by
    calc
      _ ≤ 2*C*(3*L^4) * (L^6)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ceil_price (one_le_pow₀ hL))
          (by positivity)) (by positivity)
      _ = 6*C * (L^2)⁻¹ := by field_simp; ring
      _ ≤ L * (L^2)⁻¹ := mul_le_mul_of_nonneg_right hCost (by positivity)
      _ = L⁻¹ := by field_simp
  have hP := (fromSpectral E).toEvents.contract
    (show MeasurableSet (newtonColourBand d 10) from measurableSet_Icc)
  refine (hP _).trans ((newton_colour_guards hC hidden pos raw hFirst' d _ F hCount).trans
    ((add_le_add (add_le_add ((mul_le_mul_of_nonneg_left right (by positivity)).trans price)
      row) left).trans ?_))
  calc
    L⁻¹ + L⁻¹ + L⁻¹ = 24 * L⁻¹ / 8 := by ring
    _ ≤ L^(1/32:ℝ) * L⁻¹ / 8 := by gcongr
    _ = _ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hL₀]; norm_num

/-- Meeting placement at the moving count allowance supplies the three
restoration tests from the two spatial errors and either the exclusion
count allowance or agreement of the original placed rows. -/
theorem opening_meeting_correction {c : Constants} {N q j₀ visible first : ℕ}
    {ε Ec δ a : ℝ} {W : Windows} {cube : WickVertexCubeFamily N}
    (Z : Choice c cube q ε j₀ W) (s : Schedule)
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U)
    (masks : ∀ j i, NewtonColourMask c (B j i))
    (profiles : NewtonColourProfiles Z.window W Ec δ a B)
    {H K : Bool → ℕ → ℕ → Op completedHilbert}
    (masked : ∀ i j, NewtonColourAt Z.window U (B j) (newtonRawKeep Z.window.d i j)
      (fun m => H i m j))
    (spectators : ∀ i, QG.Scalar.Laboratory.NewtonRaySpectators c visible (K i))
    {C : ℝ} (hC : 0 ≤ C) (hidden : ∀ i, Hidden c visible (K i) C)
    {near : ℕ → Op completedHilbert} (pos : Position c first near)
    (raw : ∀ i, Raw c visible first (fun j => W.stage (r j)) (K i) (H i) C)
    {J : ℝ} (hJ : 0 < J) :
    ∀ᶠ L : ℝ in atTop, ∀ {A : ℝ}, A ≤ 1 → ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + L^(-1/100:ℝ) ≤ A →
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v →
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
        ‖v‖ ≤ L^(1/4:ℝ) →
      ∀ {d : ℝ}, L^(99/100:ℝ) ≤ d → d ≤ L →
        (⌈A*L^2⌉₊ : ℝ)+1 ≤ J * openingSubtractionLoad c W d →
        |L * normAmp (toEnergy c f)^2 - d| ≤ d/1000 →
        ∀ (i : Bool) (j' : ℕ), d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d →
          let w := newtonColourInput c L f v
          let F := H i ⌈L^4⌉₊ j'
          let T := newtonColourVisible c visible (fun j => W.stage (r j)) (K i) d ⌈L^4⌉₊
          let E : Spectrum completedHilbert := (base c).F.energy
          let P := E.P (newtonColourBand d 10)
          (∀ j ≥ first, d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d →
            let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
            (∃ x, N (P x) ≠ 0) → ∀ x, x = w ∨ x = N w →
              let y := (F - T) x
              ‖near j x - x‖ ≤ (L^7)⁻¹ ∧ ‖near j y - y‖ ≤ L⁻¹/2 ∧
                ((⌈A*L^2⌉₊ : ℝ)+1 ≤ J * openingGuardLoad c W d ∨
                  ‖H i ⌈L^4⌉₊ j x - F x‖ ≤ L⁻¹)) →
          NewtonColourCorrection c s visible (fun j => W.stage (r j)) (K i) (H i) near d ⌈L^4⌉₊ w F
            (L^(-31/32:ℝ)/8) := by
  have meet := eventually_opening_meeting_energy
    (QG.Scalar.Laboratory.newton_ray_meeting c (eventually_ge_atTop first) (b := 1) (B := 1) zero_lt_one zero_lt_one)
  have series := eventually_opening_meeting_energy
    (opening_meeting_transfer Z hU masks profiles masked hJ)
  have guard := eventually_opening_meeting_energy (opening_moving_guard c visible W hJ)
  have visibleRows := eventually_opening_meeting_energy (eventually_all.mpr fun i =>
    opening_visible_rows c visible W (K i) (spectators i) hC (hidden i) hJ)
  have errors := eventually_all.mpr fun i => opening_transition_errors hC (hidden i) pos (raw i)
  have restore := eventually_all.mpr fun i => opening_colour_tests s hC (hidden i) pos (raw i)
  filter_upwards [eventually_ge_atTop (1:ℝ), meet, series, guard, visibleRows,
    opening_meeting_placement c s (R := 1) (B := 1) le_rfl zero_lt_one, errors, restore]
    with L hL meet series guard visibleRows place applyError applyTest
  simp only [neg_div] at guard visibleRows
  intro A hA f hf hfw h65 hMean v hCut hGraph hNorm d hd hUpper hLoad drift i j' hj' w F T E P spatial
  have hd₀ : 0 < d :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _).trans_le hd
  obtain ⟨k, hk, hCap, gap, placements⟩ := place hA hf hfw (by simpa only [one_mul] using h65)
    hMean hCut hGraph hNorm hd₀ (by simpa only [one_mul] using hUpper) drift i
  have late (j : ℕ) (hj : d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) :
      first ≤ j ∧ (r j)^(2/3:ℝ) ≤ (2:ℝ)^(k*k) := by
    obtain ⟨hFirst, hScale⟩ := meet d hd (show 1*d ≤ d by simp) (show d ≤ 1*d by simp) j hj
    exact ⟨hFirst, hScale.trans ((Real.rpow_le_rpow hd₀.le hUpper (by norm_num)).trans gap)⟩
  have hn : ⌈A*L^2⌉₊ ≤ ⌈L^4⌉₊ := by
    apply Nat.ceil_mono
    exact (mul_le_of_le_one_left (sq_nonneg L) hA).trans (pow_le_pow_right₀ hL (by decide))
  have hCount : (⌈A*L^2⌉₊ : ℝ) ≤ J * openingSubtractionLoad c W d :=
    (le_add_of_nonneg_right zero_le_one).trans hLoad
  have hNext : ((⌈A*L^2⌉₊ + 1 : ℕ) : ℝ) ≤ J * openingSubtractionLoad c W d := by
    simpa only [Nat.cast_add, Nat.cast_one] using hLoad
  have soft {u : completedHilbert.E} (hu : newtonLocalVacuum k u = u) :
      ∀ l, ∀ᵐ p ∂volume, completedSectors.wave l u p ≠ 0 →
        ∀ a, frequency c (p a) ≤ (Real.sqrt (8*d/c.mass))⁻¹ := by
    intro l
    filter_upwards [(newton_ray_vacuum_iff _ _).mp hu l] with p hp hne a
    exact (mul_le_mul_of_nonneg_left (hp hne a) (Real.sqrt_nonneg _)).trans hCap
  have widen {u : completedHilbert.E} {e : ℝ} (he : e ≤ 10)
      (hu : E.P (newtonColourBand d e) u = u) : P u = u :=
    (congrArg P hu.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (newton_colour_mono hd₀ he) u).trans hu)
  obtain ⟨hFirst', hScale'⟩ := late j' hj'
  refine applyTest i hd (placements j' w (Or.inl rfl)).1 ?_
  dsimp only [NewtonColourTests]
  intro j hFirst hj active x hx
  obtain ⟨hX, y, hErr, hY, hBand, hVac⟩ := placements j x hx
  obtain ⟨eq, hRise, hRowBand, hRowVac⟩ := series d hd j' j hj' hj i hk hCap hScale'
    (late j hj).2 hY hBand hVac hn
  obtain ⟨hP, hM, _⟩ := guard d hd j hj hCount hY
    (widen (by norm_num : (3:ℝ) ≤ 10) hBand) (soft hVac)
  obtain ⟨hPF, hMF, _⟩ := guard d hd j hj hNext hRise
    (widen (by norm_num : (4:ℝ) ≤ 10) hRowBand) (soft hRowVac)
  obtain ⟨hPT, hMT, _⟩ := visibleRows d hd i j hj hn hCount hY hBand (soft hVac)
  obtain ⟨hNear, hDiff, hTest⟩ := spatial j hFirst hj active x hx
  exact applyError i d j j' hFirst hFirst' x y hX (finiteCount_mono hn hY)
    hErr (hTest.imp_left fun h => (eq h).symm) hP hM hPF hMF hPT hMT hNear hDiff

end QG.Scalar.Dynamics.Einstein
