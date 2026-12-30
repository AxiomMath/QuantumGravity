import QG.Scalar.Dynamics.Einstein.MarkedWords.ProbeRegion
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocal

/-! Locality of a single dyadic probe piece and the ordinary action of its high tail. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private shift_preserves_zeros shearKick_commutes_of_support
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnLocalKick

set_option autoImplicit false

private def shearBall : Set Space3 := {k | ‖k‖ ≤ 2}

private theorem shearBall_measurable : MeasurableSet shearBall :=
  measurableSet_le measurable_norm measurable_const

private theorem lateShear_high_contraction {c : Constants} {f : Amp} (hf : Amplitude f)
    (hs : ∀ᵐ k ∂volume, ‖k‖ ≤ 2 → f k = 0) (u v : realFrameSpace) :
    (lateShear c).A (shift f) u v = 0 := by
  let A := lateShear c
  have hSym (k : Space3) : -k ∈ shearBall ↔ k ∈ shearBall := by
    simp [shearBall]
  have hShift := shift_preserves_zeros hf hSym hs
  have hCut : 2 / (2 : ℝ)^A.cut.first ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  rw [A.eval]
  suffices hzero : ∀ i : Spins 3,
      (∫ p, spinTriple (i 0) (i 1) (i 2) (fun k => A.K k i)
        (frameRep (shift f)) (frameRep u) (frameRep v) p) = 0 by
    simp only [hzero, Finset.sum_const_zero, Complex.zero_re]
  intro i
  apply integral_eq_zero_of_ae
  filter_upwards [(plane_leg_quasiMeasurePreserving 0).ae hShift] with p hp
  change ‖p.1‖ ≤ 2 → frameRep (shift f) p.1 = 0 at hp
  by_cases hlow : ‖p.1‖ ≤ 2
  · rw [spinTriple, hp hlow]
    simp
  · have hK : A.K (planeTriple p) i = 0 := by
      apply norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
      have hOutside : ¬ ‖planeTriple p 0‖ ≤ 2 / (2 : ℝ)^A.cut.first :=
        fun h => hlow (h.trans hCut)
      simpa only [shellMajorant, ite_eq_right hOutside, mul_zero] using
        A.bound (planeTriple p) i 0
    simp only [spinTriple, hK, zero_mul, Pi.zero_apply]

/-- Above the physical cutoff the shear phase is trivial. -/
theorem shear_W_gt_two {c : Constants} {f : Amp} (hf : Amplitude f)
    (hs : ∀ᵐ k ∂volume, ‖k‖ ≤ 2 → f k = 0) :
    (lateShear c).W completedSectors whiteBasis f = completedSectors.displacement f := by
  let A := lateShear c
  have hA (u v : realFrameSpace) : A.A (shift f) u v = 0 :=
    lateShear_high_contraction hf hs u v
  have hpoly (n : ℕ) (u : Fin n → ℝ) :
      (A.form (shift f)).poly whiteBasis n u = (A.form 0).poly whiteBasis n u := by
    rw [WickForm.poly_eq, WickForm.poly_eq]
    simp only [A.form_B, A.form_L, A.form_r, hA, map_zero, zero_apply,
      mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  ext v
  rw [A.W_apply]
  suffices hTwist : A.twist completedSectors whiteBasis (shift f) v =
      A.twist completedSectors whiteBasis 0 v by
    rw [hTwist, A.twist_zero]
  have hfirst := (A.form (shift f)).tendsto completedSectors whiteBasis (-1 / c.hbar) v
  have hlast := (A.form 0).tendsto completedSectors whiteBasis (-1 / c.hbar) v
  apply tendsto_nhds_unique hfirst
  refine hlast.congr fun n => ?_
  simp only [WickForm.step, completedSectors.cylinder_apply, funext (hpoly n)]

/-- An almost-everywhere supported dyadic label is local to a measurable
annulus with uniformly controlled edges, truncated at the shear cutoff ball. -/
theorem probeDyad_local (c : Constants) :
    ∃ K ≥ (1 : ℝ), ∀ j : ℕ, let r := (2 : ℝ)^j
      ∃ V : Set Space3, MeasurableSet V ∧
        (∀ k ∈ V, (K*r^(9/8 : ℝ))⁻¹ ≤ ‖k‖ ∧ ‖k‖ ≤ K*r^(-(7/8) : ℝ) ∧ ‖k‖ ≤ 2) ∧
        ∀ f : Amp, Amplitude f →
          (∀ᵐ k ∂volume, ¬ (r⁻¹ < ‖k‖ ∧ ‖k‖ ≤ 2*r⁻¹) → f k = 0) →
          ProbeLocal c f V := by
  obtain ⟨a, ha, b, hb, hAnnulus⟩ :=
    impulseAnnulus_log_enlargement (δ := 1) (R := 2) (by norm_num) (by norm_num)
  let K := max 1 (max (9/a) (9*b))
  have hK : 1 ≤ K := le_max_left _ _
  have hKa : 9/a ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKb : 9*b ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨_, _, hContract⟩ := rareReturn_annular_linear_contraction (lateShear c)
    (δ := 1) (M := 2) (by norm_num) (by norm_num)
  refine ⟨K, hK, fun j => ?_⟩
  let r : ℝ := (2 : ℝ)^j
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr₀ := zero_lt_one.trans_le hr
  let V := impulseAnnulus 1 2 r ∩ shearBall
  have hLog : 1 + Real.log r ≤ 9 * r^(1/8 : ℝ) := by
    have h := add_le_add (Real.one_le_rpow hr (by norm_num : 0 ≤ (1/8 : ℝ)))
      (Real.log_le_rpow_div hr₀.le (by norm_num : 0 < (1/8 : ℝ)))
    exact h.trans_eq (by ring)
  have hPlus : r * r^(1/8 : ℝ) = r^(9/8 : ℝ) := by
    calc
      _ = r^(1 : ℝ) * r^(1/8 : ℝ) := by rw [Real.rpow_one]
      _ = r^(1 + 1/8 : ℝ) := (Real.rpow_add hr₀ _ _).symm
      _ = _ := by norm_num
  have hMinus : r^(1/8 : ℝ) / r = r^(-(7/8) : ℝ) := by
    calc
      _ = r^(1/8 : ℝ) / r^(1 : ℝ) := by rw [Real.rpow_one]
      _ = r^(1/8 - 1 : ℝ) := (Real.rpow_sub hr₀ _ _).symm
      _ = _ := by norm_num
  refine ⟨V, (impulseAnnulus_measurable _ _ _).inter shearBall_measurable, ?_, ?_⟩
  · intro k hk
    have hAnn := hAnnulus r hr hk.1
    refine ⟨?_, ?_, hk.2⟩
    · refine le_trans ?_ hAnn.1
      have hDen : r * (1 + Real.log r) ≤ a * (K*r^(9/8 : ℝ)) := calc
        _ ≤ r * (9 * r^(1/8 : ℝ)) := mul_le_mul_of_nonneg_left hLog hr₀.le
        _ = 9 * r^(9/8 : ℝ) := by rw [← hPlus]; ring
        _ ≤ (K*a) * r^(9/8 : ℝ) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hKa) (by positivity)
        _ = _ := by ring
      rw [← one_div]
      exact (div_le_div_iff₀ (by positivity) (by positivity [Real.log_nonneg hr])).mpr
        (by simpa only [one_mul] using hDen)
    · refine hAnn.2.trans ?_
      calc
        _ ≤ b*(9*r^(1/8 : ℝ))/r :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hb.le) hr₀.le
        _ = (9*b)*r^(-(7/8) : ℝ) := by rw [← hMinus]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKb (by positivity)
  · intro f hf hs t g hg hgV v
    let band : Set Space3 := {k | 1/r ≤ ‖k‖ ∧ ‖k‖ ≤ 2/r}
    have hBandV : band ⊆ V := by
      intro k hk
      exact ⟨impulseAnnulus_contains (by norm_num) (by norm_num) hr₀ hk,
        hk.2.trans (div_le_self (by norm_num) hr)⟩
    have htf := line_valid hf t
    have htfBand : ∀ᵐ k ∂volume, k ∈ bandᶜ → (t • f) k = 0 := by
      filter_upwards [hs] with k hk hout
      have hzero := hk fun hin => hout
        ⟨by simpa only [one_div] using hin.1.le, by simpa only [div_eq_mul_inv] using hin.2⟩
      change (t : ℂ) • f k = 0
      rw [hzero, smul_zero]
    have htfV : ∀ᵐ k ∂volume, k ∉ V → (t • f) k = 0 :=
      htfBand.mono fun _ hk hOut => hk (fun hin => hOut (hBandV hin))
    have hSymBand (k : Space3) : -k ∈ bandᶜ ↔ k ∈ bandᶜ := by simp [band]
    have htfShift := shift_preserves_zeros htf hSymBand htfBand
    let gLow := shearBall.indicator g
    let gHigh := shearBallᶜ.indicator g
    have hLow : Amplitude gLow := amplitude_indicator hg shearBall_measurable
    have hHigh : Amplitude gHigh := amplitude_indicator hg shearBall_measurable.compl
    have hSplit : g = gLow + gHigh := by
      funext k
      by_cases hk : k ∈ shearBall <;> simp [gLow, gHigh, hk]
    have hShift : shift g = shift gLow + shift gHigh :=
      (congrArg shift hSplit).trans (shift_add hLow hHigh)
    have hSymAnn (k : Space3) : -k ∈ impulseAnnulus 1 2 r ↔ k ∈ impulseAnnulus 1 2 r := by
      simp [impulseAnnulus]
    have hLowAnn : ∀ᵐ k ∂volume, k ∈ impulseAnnulus 1 2 r → gLow k = 0 := by
      filter_upwards [hgV] with k hk hAnn
      change shearBall.indicator g k = 0
      by_cases hBall : k ∈ shearBall
      · rw [indicator_of_mem hBall, hk ⟨hAnn, hBall⟩]
      · exact indicator_of_notMem hBall _
    have hHighBall : ∀ᵐ k ∂volume, ‖k‖ ≤ 2 → gHigh k = 0 := by
      apply ae_of_all
      intro k hk
      exact indicator_of_notMem (show k ∉ shearBallᶜ from fun h => h hk) _
    have hLowZero := (hContract hr₀ (shift (t • f)) whiteBasis htfShift).2
    refine shearKick_commutes_of_support htf hg htfV hgV (fun u => ?_) v
    simp only [hShift, map_add, add_apply]
    rw [(lateShear c).swap₂ _ (shift gLow) u,
      hLowZero u _ (shift_preserves_zeros hLow hSymAnn hLowAnn),
      (lateShear c).swap₁ _ (shift gHigh) u,
      lateShear_high_contraction hHigh hHighBall, add_zero]

end QG.Scalar.Dynamics.Radiation
