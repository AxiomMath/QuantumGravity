import QG.Scalar.Scattering.Collision.Generators.FullDatedEnds
import QG.Scalar.Scattering.Gram

/-! Stationary probabilities from the unmarked dated limit. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w}

private def opposingDates (R : ℝ) : Dates :=
  ⟨-(max R 1), max R 1, neg_lt_zero.mpr (zero_lt_one.trans_le (le_max_right R 1)),
    zero_lt_one.trans_le (le_max_right R 1)⟩

private theorem opposingDates_length (R : ℝ) : (opposingDates R).length = max R 1 := by
  simp only [opposingDates, Dates.length, neg_neg, min_self]

private theorem unmarkedEnergy_limit (M : Ends z) (hw : CompleteWaves p f)
    {n : ℕ} (out : Bool) (u : Sector n) :
    Tendsto (fun t => datedEnergyColumn M none t u) (times out)
      (𝓝 (collision x (if out then -1/2 else 1/2) (p.inject n u))) := by
  obtain ⟨Ω, hΩ, _, _⟩ := hw
  have h := (hΩ out (p.inject n u)).2.1
  rw [(hΩ out (p.inject n u)).1] at h
  have hm := (x.energyMap.continuous.tendsto _).comp h
  change Tendsto (fun t => x.energyMap (x.wait (-t) (x.F.free t (p.inject n u))))
    (times out) (𝓝 (x.energyMap (waveMap x out (p.inject n u)))) at hm
  simpa only [wait_energyMap, waveMap, LinearIsometryEquiv.apply_symm_apply,
    datedEnergyColumn, Ends.column] using hm

private theorem opposingProbability_limit (M : Ends z) (hw : CompleteWaves p f)
    {r s : ℕ} (i : EndKind r) (j : EndKind s) (u : Sector r) (v : Sector s) (a : ℝ) :
    Tendsto (fun R => observedProbability M none none u v (some (opposingDates R)) / a^6)
      atTop (𝓝 (observedProbability M i j u v none / a^6)) := by
  have hTop : Tendsto (fun R : ℝ => max R 1) atTop atTop :=
    tendsto_atTop_mono (fun R => le_max_left R 1) tendsto_id
  have hBot : Tendsto (fun R : ℝ => -(max R 1)) atTop atBot := tendsto_neg_atTop_atBot.comp hTop
  have hIn : Tendsto (fun R => datedEnergyColumn M none (-(max R 1)) u) atTop
      (𝓝 (collision x (1/2) (p.inject r u))) := (unmarkedEnergy_limit M hw false u).comp hBot
  have hOut : Tendsto (fun R => datedEnergyColumn M none (max R 1) v) atTop
      (𝓝 (collision x (-1/2) (p.inject s v))) := (unmarkedEnergy_limit M hw true v).comp hTop
  have hNorm := (hOut.inner (𝕜 := ℂ) hIn).norm.div_const (‖p.inject r u‖ * ‖p.inject s v‖)
  simpa [observedProbability, tested_datedEnergyColumn, tested_stationaryEnergyColumns,
    testedNorm, Ends.column, free_norm, opposingDates] using (hNorm.pow 2).div_const (a^6)

/-- At each fixed scale, choose unmarked dates long enough to approximate
the stationary probability after normalization. The chosen dates remain fast. -/
theorem ordered_stationary {r s : ℕ} (M : Ends z) (hw : CompleteWaves p f)
    (i : EndKind r) (j : EndKind s) (u : Sector r) (v : Sector s)
    {a : ℕ → ℝ} {t : ℕ → Dates} (ha : fastDates a t) (C : ℝ)
    (h : ∀ b : ℕ → Dates, fastDates a b →
      Tendsto (fun k => observedProbability M none none (rescalePacket (a k) u)
        (rescalePacket (a k) v) (some (b k)) / (a k)^6) atTop (𝓝 C)) :
    Tendsto (fun k => observedProbability M i j (rescalePacket (a k) u)
      (rescalePacket (a k) v) none / (a k)^6) atTop (𝓝 C) := by
  let stationary (k : ℕ) := observedProbability M i j (rescalePacket (a k) u)
    (rescalePacket (a k) v) none / (a k)^6
  let dated (k : ℕ) (b : Dates) := observedProbability M none none (rescalePacket (a k) u)
    (rescalePacket (a k) v) (some b) / (a k)^6
  have hChoose (k : ℕ) : ∃ R : ℝ, (t k).length ≤ R ∧
      dist (dated k (opposingDates R)) (stationary k) < ((k : ℝ)+1)⁻¹ := by
    have hProb : Tendsto (fun R => dated k (opposingDates R)) atTop (𝓝 (stationary k)) :=
      opposingProbability_limit M hw i j (rescalePacket (a k) u) (rescalePacket (a k) v) (a k)
    have hClose := Metric.tendsto_nhds.mp hProb _ (by positivity : 0 < ((k : ℝ)+1)⁻¹)
    exact ((eventually_ge_atTop (t k).length).and hClose).exists
  choose R hLength hClose using hChoose
  let b (k : ℕ) := opposingDates (R k)
  have hb : fastDates a b := by
    refine ⟨ha.1, tendsto_atTop_mono' atTop ?_ ha.2⟩
    have hPos : ∀ᶠ k in atTop, 0 < a k := (tendsto_nhdsWithin_iff.mp ha.1).2
    filter_upwards [hPos] with k hk
    apply mul_le_mul_of_nonneg_left _ hk.le
    rw [show (b k).length = max (R k) 1 from opposingDates_length _]
    exact (hLength k).trans (le_max_left _ _)
  have hRate : Tendsto (fun k : ℕ => ((k : ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hDiff : Tendsto (fun k => stationary k - dated k (b k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_) hRate
    have hk := (hClose k).le
    rw [dist_comm, dist_eq_norm] at hk
    exact hk
  have hDated : Tendsto (fun k => dated k (b k)) atTop (𝓝 C) := h b hb
  simpa only [zero_add, sub_add_cancel] using hDiff.add hDated

end QG.Scalar.Scattering
