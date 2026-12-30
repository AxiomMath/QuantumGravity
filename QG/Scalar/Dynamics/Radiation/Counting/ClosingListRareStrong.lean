import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

/-! The phase of the vacuum expansion also gives strong free-flight convergence. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open private ordinaryColumn_continuous actualColumn_apply physicalColumn actualColumn_dist
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private spectralCoordinates closingRareScale_pos free_vacuum_column normalizedLeading
  normalizedLeading_bounded graphBound_add_rare graphBound_to_norm_rare
  from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion

variable {c : Constants} {x : Realized c}

private theorem closingList_moving_limit {f : ℕ → x.H.E → x.H.E}
    (hDist : ∀ n v u, dist (f n v) (f n u) = dist v u)
    {v : ℕ → x.H.E} {a b : x.H.E} (hv : Tendsto v atTop (𝓝 a))
    (hf : Tendsto (fun n => f n a) atTop (𝓝 b)) :
    Tendsto (fun n => f n (v n)) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv _ (half_pos hε),
    Metric.tendsto_nhds.mp hf _ (half_pos hε)] with n hn hfn
  refine (dist_triangle _ (f n a) _).trans_lt ?_
  rw [hDist]
  exact (add_lt_add hn hfn).trans_eq (add_halves ε)

private theorem closingList_spectralStrong (w : Field x) (d : History)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hId : lowIdentity x.F.energy (spectralComparison x)) {r : Amp} (hr : Amplitude r)
    {L b γ : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hNorm : ClosingListNorm w d r L b γ) (v : x.H.E) :
    Tendsto (fun n => cis (-γ n) • closingSpectralRun w d (L n) (b n) v)
      atTop (𝓝 (x.F.free (duration d) v)) := by
  let V (n : ℕ) := spectralComparison x (L n)
  let F := x.F.free (duration d) v
  have hOrd : Tendsto (fun n => rareReturnOutgoingOrdinary x d r L b n v) atTop (𝓝 F) := by
    have hCont := (ordinaryColumn_continuous S hF d hr v).continuousAt.tendsto.comp hs
    have hZero : x.F.D ((0 : ℝ) • r) (x.F.free (duration d) v) = F := by
      dsimp only [F]
      rw [zero_smul, hF]
      exact S.displacement_zero _
    rw [hZero] at hCont
    exact hCont
  have hActual : Tendsto (fun n => rareReturnOutgoingActual w d L b γ n v) atTop (𝓝 F) := by
    have hSum := (hNorm v).add hOrd
    simpa only [sub_add_cancel, zero_add] using hSum
  have hInv : Tendsto (fun n => (V n).symm v) atTop (𝓝 v) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ((hId.1 v).comp hL) _ (show 0 < ε from hε)]
      with n hn
    rw [← (V n).isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply, dist_comm]
    exact hn
  have hMoving := closingList_moving_limit (x := x) (actualColumn_dist w d L b γ) hInv hActual
  have hOut := closingList_moving_limit (x := x)
    (f := fun n => V n) (fun n => (V n).isometry.dist_eq) hMoving ((hId.1 F).comp hL)
  convert hOut using 1
  funext n
  simp only [closingSpectralRun_apply, spectralCoordinates, actualColumn_apply, physicalColumn, spectralComparison,
    V, map_smul, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]

/-- Use the pulse norm comparison to propagate the vacuum's oriented phase
to every fixed incident vector. The solver supplies only the vacuum expansion. -/
theorem closingList_rareExpansion_of_oriented_vacuum (w : Field x) (B : Canonical.Background x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hId : lowIdentity x.F.energy (spectralComparison x)) {d : History} (hd : closing c d)
    {r : Amp} (hr : Canonical.ReturnWave B d r) {L b γ : ℕ → ℝ}
    (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop (𝓝 0))
    (hNorm : ClosingListNormOnCaps w d r L b γ)
    {q : ℕ → ℂ} {v u : x.H.E} (hCols : ClosingListRareColumns S d r v u)
    (hq : ∀ n, ‖q n‖ = 1)
    (hErr : ∀ p ∈ Ico (0 : ℝ) (1/2), ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      x.F.energy.graphBound p
        (closingRareDifference w d L b q n - normalizedLeading L b v u n) δ) :
    ClosingListRareExpansion w d L b q v u := by
  refine ⟨hq, ?_, hErr⟩
  have hStrong := closingList_spectralStrong w d S hF hId hr.1 hsmall.1 hs
    (closingList_norm_of_caps w d r L b γ hNorm)
  have hρ : Tendsto (closingRareScale L b) atTop (𝓝 0) := by
    have h := (hsmall.2.mono_right nhdsWithin_le_nhds).abs.add hs.abs
    change Tendsto (fun n => |b n| + |countScale L b n|) atTop (𝓝 0)
    simpa only [abs_zero, add_zero] using h
  have hVac : Tendsto (fun n => q n • closingSpectralRun w d (L n) (b n) x.F.o) atTop (𝓝 x.F.o) := by
    obtain ⟨C, hC⟩ := normalizedLeading_bounded S hF hd hr hCols hsmall (p := 0) (by norm_num)
    have hBound : ∀ᶠ n in atTop, ‖closingRareDifference w d L b q n‖ ≤ 1+C := by
      filter_upwards [hC, hErr 0 (by norm_num) 1 one_pos] with n hC hErr
      apply graphBound_to_norm_rare (x := x)
      simpa only [sub_add_cancel] using graphBound_add_rare (x := x) hErr hC
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ : 0 < ε / (|1+C|+1) := div_pos hε (by positivity)
    filter_upwards [hBound, closingRareScale_pos hsmall, Metric.tendsto_nhds.mp hρ _ hδ] with n hB hpos hn
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos] at hn
    have he : q n • closingSpectralRun w d (L n) (b n) x.F.o - x.F.o =
        (closingRareScale L b n : ℂ) • closingRareDifference w d L b q n := by
      rw [closingRareDifference, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'),
        one_smul]
    rw [dist_eq_norm, he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have h := (lt_div_iff₀ (show 0 < |1+C|+1 by positivity)).mp hn
    exact (mul_le_mul_of_nonneg_left (hB.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
      hpos.le).trans_lt h
  have hPhase : Tendsto (fun n => q n - cis (-γ n)) atTop (𝓝 (0 : ℂ)) := by
    have hNormVac := hStrong x.F.o
    rw [free_vacuum_column] at hNormVac
    have h := (hVac.sub hNormVac).norm
    rw [sub_self, norm_zero] at h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [← sub_smul, norm_smul, LinearIsometryEquiv.norm_map,
      ← x.Q.vacuum, vacuum_norm, mul_one, sub_zero] using h
  intro y
  have hError : Tendsto (fun n => (q n - cis (-γ n)) • closingSpectralRun w d (L n) (b n) y)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := hPhase.norm.mul_const ‖y‖
    simpa only [sub_zero, norm_zero, zero_mul, norm_smul, LinearIsometryEquiv.norm_map] using h
  simpa only [sub_smul, sub_add_cancel, zero_add] using hError.add (hStrong y)

end QG.Scalar.Dynamics.Radiation
