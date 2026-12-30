import QG.Scalar.Integration.Placement.RegisteredClockMean
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! The windowed joined input reads the unmodified compressed energy on its band. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH Recognition

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ} {s : Schedule}

theorem clockWindow_borel (s : Schedule) (j : ℕ) :
    IsBoundedBorel (fun e => (s.χ j e : ℂ)) := by
  have hCont := ((s.support j).1 0).continuous
  have hSupport : HasCompactSupport (s.χ j) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (s.support j).2.1
  obtain ⟨C, hC⟩ := hSupport.exists_bound_of_continuous hCont
  exact ⟨hCont.measurable.complex_ofReal, C, fun e => by simpa only [Complex.norm_real] using hC e⟩

private theorem clockWindow_spectral_band (d : Canonical.BH.Compression x J s)
    (j : ℕ) (v : x.H.E) :
    d.C.P (Icc (r j / 2) (2 * r j)) (Canonical.BH.window d j v) =
      Canonical.BH.window d j v := by
  let B := Icc (r j / 2) (2 * r j)
  let g : ℝ → ℂ := fun e => (s.χ j e : ℂ)
  have hB : MeasurableSet B := measurableSet_Icc
  have hg : IsBoundedBorel g := clockWindow_borel s j
  have hInd : ind B * g = g := by
    funext e
    by_cases he : e ∈ B
    · simp [ind, he]
    · have hZero : s.χ j e = 0 := by
        by_contra hn
        exact he ((s.support j).2.1 (subset_tsupport _ hn))
      simp [g, hZero]
  change d.C.P B (d.C.bounded g v) = d.C.bounded g v
  rw [← boundedInd d.C hB, boundedMul d.C (indBB hB) hg, hInd]

/-- The literal window lands in both factors of the central band projection. -/
theorem clockWindow_bandProject (d : Canonical.BH.Compression x J s)
    (j : ℕ) {v : x.H.E} (hv : d.P v = v) :
    Canonical.BH.bandProject d j (Canonical.BH.window d j v) = Canonical.BH.window d j v := by
  have hc := QG.Scalar.Fields.bounded_commutes_of_events d.C d.P
    d.form.2.2.1 (clockWindow_borel s j)
  have hP : d.P (Canonical.BH.window d j v) = Canonical.BH.window d j v := by
    have hEval := DFunLike.congr_fun hc.eq v
    change d.P (Canonical.BH.window d j v) = Canonical.BH.window d j (d.P v) at hEval
    simpa only [hv] using hEval
  change d.C.P (Icc (r j / 2) (2 * r j)) (d.P (Canonical.BH.window d j v)) = _
  rw [hP, clockWindow_spectral_band d j v]

private theorem clockBand_clip_borel (j : ℕ) :
    IsBoundedBorel (fun e : ℝ => (↑(min (2 * r j) (max (r j / 2) e)) : ℂ)) := by
  have hr : 0 < r j := by unfold r; positivity
  refine ⟨(by fun_prop), 2 * r j, fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (le_min (by positivity)
    ((show 0 ≤ r j / 2 by positivity).trans (le_max_left _ _)))]
  exact min_le_left _ _

private theorem clockBand_clip_mean (d : Canonical.BH.Compression x J s)
    (j : ℕ) (v : x.H.E) :
    let w := Canonical.BH.window d j v
    (⟪w, d.C.bounded (fun e => ↑(min (2 * r j) (max (r j / 2) e))) w⟫_ℂ).re =
      rawMean d.C w := by
  intro w
  let B := Icc (r j / 2) (2 * r j)
  have hB : MeasurableSet B := measurableSet_Icc
  have hLaw := projLaw d.C hB w
  rw [show d.C.P B w = w from clockWindow_spectral_band d j v] at hLaw
  have hMem : ∀ᵐ e ∂d.C.law w, e ∈ B := by
    rw [hLaw]
    exact ae_restrict_mem hB
  rw [boundedDiag d.C (clockBand_clip_borel j), integral_complex_ofReal, Complex.ofReal_re]
  change (∫ e, min (2 * r j) (max (r j / 2) e) ∂d.C.law w) = ∫ e, e ∂d.C.law w
  apply integral_congr_ae
  filter_upwards [hMem] with e he
  exact (congrArg (min (2 * r j)) (max_eq_right he.1)).trans (min_eq_right he.2)

private theorem clockWindow_zero_of_lt_floor (d : Canonical.BH.Compression x J s)
    {j : ℕ} (hj : j < s.floor) (v : x.H.E) : Canonical.BH.window d j v = 0 := by
  have hz : d.C.bounded (0 : ℝ → ℂ) = 0 :=
    norm_le_zero_iff.mp (boundedNorm d.C (bbConst 0) le_rfl (fun _ => by simp))
  have hχ : (fun e => (s.χ j e : ℂ)) = 0 := by
    funext e
    simp [s.inactive.1 j hj]
  rw [Canonical.BH.window, hχ, hz, zero_apply]

private theorem rawMean_zero_vector {H : Hilbert} (A : Spectrum H) :
    rawMean A 0 = 0 := by
  have hLaw : A.law 0 = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    exact (lawZero A MeasurableSet.univ 0).mpr (map_zero _)
  simp [rawMean, ScalarModel.firstMoment, hLaw]

/-- Each inactive row has zero mean on the actual joined window. -/
theorem highClock_window_rawMean_zero (d : Canonical.BH.HighClock x f J)
    {j : ℕ} (hj : j < d.s.floor) (v : x.H.E) :
    rawMean (d.block j) ((d.join j).pair (Canonical.BH.window d.data j v) (d.y j)) = 0 := by
  rw [clockWindow_zero_of_lt_floor d.data hj v]
  have hPair : (d.join j).pair 0 (d.y j) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [(d.join j).inner, inner_zero_left, zero_mul]
  rw [hPair, rawMean_zero_vector]

/-- At every index the first moment of the joined window equals its compressed energy. -/
theorem highClock_window_rawMean (d : Canonical.BH.HighClock x f J) (j : ℕ)
    {v : x.H.E} (hv : d.data.P v = v) (hSpeed : d.s.B = registeredClockSpeed) :
    let w := Canonical.BH.window d.data j v
    rawMean (d.block j) ((d.join j).pair w (d.y j)) = rawMean d.data.C w := by
  intro w
  by_cases hj : d.s.floor ≤ j
  · have hBand : Canonical.BH.bandProject d.data j w = w := clockWindow_bandProject d.data j hv
    have hMean := highClock_rawMean d hj w hSpeed
    dsimp only at hMean
    refine hMean.trans ?_
    rw [add_apply, mul_apply_eq_comp, hBand, smul_apply, sub_apply, one_apply_eq_self,
      hBand, sub_self, smul_zero, add_zero]
    exact clockBand_clip_mean d.data j v
  · have hj' := Nat.lt_of_not_ge hj
    rw [highClock_window_rawMean_zero d hj' v]
    change 0 = rawMean d.data.C (Canonical.BH.window d.data j v)
    rw [clockWindow_zero_of_lt_floor d.data hj' v, rawMean_zero_vector]

end QG.Scalar.Integration
