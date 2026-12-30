import QG.Scalar.Dynamics.Einstein.MarkedWords.LargeTerms
import QG.Scalar.Dynamics.Einstein.MarkedWords.ReachedZero
import QG.Scalar.Dynamics.Einstein.MarkedWords.SubtractionSquare
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsReached

/-! `sp:II:letters`, the outer subtraction. On the reached intervals all changing legs have
frequency at most d^(-1/3). The clipped square above this threshold is an exact invariant
of both signs, including the two different position placements. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ContDiff
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows nearTest)
open QG.Canonical.RadialDelay (Bump Windows)

namespace QG.Scalar.Dynamics.Radiation

open private conversion_spin_diagonal_commutes
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard
open private shell_subtraction_newton_row_event
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionActiveSeries
open private retained_annulus_frequency retained_near_frequency
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsReached
open private mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

private theorem changing_frequencies (c : Constants) :
    ∀ᶠ d : ℝ in atTop, ∀ j : ℕ, d^(4/5:ℝ)/16/64 ≤ c.mass*(10^5*r j) →
      shellSubtractionActiveFrequency c / Real.sqrt (r j) ≤ d^(-(1/3):ℝ) := by
  let H := shellSubtractionActiveFrequency c
  let D := c.mass*(16*64*10^5)
  have hm : 0 < c.mass := mass_pos
  have hD : 0 < D := by dsimp only [D]; positivity
  have hH : 0 ≤ H := zero_le_one.trans (le_max_left ..)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    shell_impulse_eventual_rpow_le (A := H*Real.sqrt D) (B := 1)
      (show -(2/5:ℝ) < -(1/3:ℝ) by norm_num) zero_lt_one] with d hd hRate j hj
  rw [one_mul] at hRate
  have h₀ : d^(4/5:ℝ)/D ≤ r j := by
    apply (div_le_iff₀ hD).mpr
    dsimp only [D]
    linarith only [hj]
  calc
    _ ≤ H / Real.sqrt (d^(4/5:ℝ)/D) :=
      div_le_div_of_nonneg_left hH (by positivity) (Real.sqrt_le_sqrt h₀)
    _ = H * Real.sqrt D * d^(-(2/5):ℝ) := by
      rw [Real.sqrt_div (by positivity),Real.sqrt_eq_rpow,← Real.rpow_mul hd.le,
        show (4/5:ℝ)*(1/2) = 2/5 by norm_num,Real.rpow_neg hd.le,div_div_eq_mul_div,
        div_eq_mul_inv]
    _ ≤ _ := hRate

set_option backward.isDefEq.respectTransparency false in
theorem newton_subtraction_square (c : Constants) :
    ∀ᶠ visible : ℕ in atTop, ∀ {N j₀ first : ℕ} {ε Ec δ a : ℝ} {W : Windows}
      {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 ε j₀ W}
      (Y : NewtonRows Z visible Ec δ a) (g : Bump) (dist : ℕ → ℝ) (t : Bool)
      {s : Schedule} {B : ℝ} {T : Bool → ℕ → Op completedHilbert}
      {V : Unitary completedHilbert completedHilbert}, 0 < B →
      FromRows c s visible first (fun j => W.stage (r j))
        Y.K (Y.A t) (nearTest c g dist) T 1 B V →
      ∀ K ≥ (1:ℝ), ∀ᶠ d : ℝ in atTop, ∀ v, ShiftCap c (K*d) v →
        SquareCap c (K*d^(17/20:ℝ)) v →
        SquareCap c ((K+1)*d^(17/20:ℝ)) (V v) ∧
        SquareCap c ((K+1)*d^(17/20:ℝ)) (V.symm v) := by
  filter_upwards [newton_hidden_series c] with visible hidden
  intro N j₀ first ε Ec δ a W cube Z Y g dist t s B T V hB hRows K hK
  filter_upwards [changing_frequencies c, subtraction_square_transfer c hK,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/5)).eventually_gt_atTop (8*B),
    eventually_gt_atTop (0:ℝ)] with d changeFreq transfer hAbove hd
  let lo := d^(4/5:ℝ)/16
  let σ := d^(-(1/3):ℝ)
  let O := exteriorSquare c σ
  let cut := Ioi (K*d^(17/20:ℝ))
  have hcut : MeasurableSet cut := measurableSet_Ioi
  let P := (O.spectral completedSectors).P cut
  have hOrth : colourOrthogonalSpecies O :=
    colourRadialSpecies.orthogonal (exterior_square_radial c σ)
  have hRaw (j : ℕ) (hAct : lo ≤ 4*(c.mass*r j)) :
      shellSubtractionActiveFrequency c / Real.sqrt (r j) ≤ σ := by
    have h : 0 ≤ c.mass*r j := mul_nonneg (Real.sqrt_nonneg _) (by unfold r; positivity)
    apply changeFreq
    change lo/64 ≤ _
    linarith only [hAct,h]
  have hOne (j : ℕ) : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hHidden (j : ℕ) (hj : lo/64 ≤ c.mass*(10^5*r j)) :
      O.ignoresActive {k | frequency c k < (r j ^ 4)⁻¹} := by
    refine exterior_square_ignores c σ (V := {k | frequency c k < (r j ^ 4)⁻¹}) ?_
    intro k hk
    change frequency c k ≤ σ
    refine le_trans (le_of_lt hk) ?_
    have hr := zero_lt_one.trans_le (hOne j)
    refine le_trans ?_ (changeFreq j hj)
    rw [← one_div]
    apply div_le_div₀ (zero_le_one.trans (le_max_left ..)) (le_max_left ..)
      (Real.sqrt_pos_of_pos hr)
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (hOne j) (by norm_num)
  have hKernels := subtraction_large_terms hRows O hcut lo (by dsimp only [lo]; positivity)
    (fun b j hj hAct n v hv => shell_subtraction_hidden_commutes (outerHiddenBand_measurable c j)
      (hidden Y.windows b (Y.common b) j hj n) O (hHidden j hAct) hcut v hv)
  have hNear (j : ℕ) (_hj : first ≤ j) (hAct : lo ≤ 4*(c.mass*r j)) :
      Commute P (nearTest c g dist j) :=
    shell_subtraction_near_event g dist j O (exterior_square_ignores c σ
      (fun _ hk => (retained_near_frequency (hOne j) le_rfl hk).trans (hRaw j hAct))) hcut
  have hWindow (j : ℕ) (hAct : lo ≤ 4*(c.mass*r j)) (b : Bool) (n : ℕ) :
      Commute P (Y.A t b n j) := by
    have hShell i (hi : newtonRawKeep Z.window.d b j i) D (hD : 0 ≤ D) :=
      shell_subtraction_dated_event
        (measurableSet_Icc.preimage continuous_norm.measurable) O
        (exterior_square_ignores c σ (fun _ hk =>
          (retained_annulus_frequency (hOne j) hi.2 hk).trans (hRaw j hAct)))
        hOrth hcut Y.windows (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
        i D hD Subset.rfl
    cases t
    · exact shell_subtraction_newton_row_event O hcut (Y.unmasked b j)
        (fun _ => Commute.one_right _) hShell n
    · have hMask (i : ℕ) : Commute P (Y.mask j i) :=
        conversion_spin_diagonal_commutes O hcut (Y.mask j i)
          (fun n k => ((newtonColourGlobal c W Ec δ a (r j) (r (Z.window.d+i))
            (Z.window.J i)).value n k : ℂ))
          (fun v n => Y.profiles j i n v)
      exact shell_subtraction_newton_row_event O hcut (Y.masked b j) hMask hShell n
  obtain ⟨hCommon,hPolar⟩ := hKernels
    (fun b j _ hAct n _ _ => DFunLike.congr_fun (hWindow j hAct b n).eq _) hNear
  have hKeep := subtraction_reached_zero (b := K*d) hRows hB hAbove O hcut hCommon hPolar
  intro v hv hvSq
  exact ⟨transfer V (fun A ha u hu => (hRows.bands.transfer A ha u hu).1)
      (fun w hw hz => (hKeep w hw hz).1) v hv hvSq,
    transfer V.symm (fun A ha u hu => (hRows.bands.transfer A ha u hu).2)
      (fun w hw hz => (hKeep w hw hz).2) v hv hvSq⟩

end QG.Scalar.Dynamics.Radiation
