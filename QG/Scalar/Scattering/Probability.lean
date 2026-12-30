import QG.Canonical.Scattering

/-! From the hard transition estimates to the normalized observation limits. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
variable {p : Packets x} {z : Residues p f w}

theorem observed_limit (m : Ends z) {r s : ℕ} (hrs : r + s = 5)
    (i : EndKind r) (j : EndKind s) (u : Sector r) (v : Sector s)
    (a : ℕ → ℝ) (date : ℕ → Option Dates) (ha : Tendsto a atTop (𝓝[>] 0))
    (horth : ∀ᶠ n in atTop, ⟪p.inject s (rescalePacket (a n) v),
      p.inject r (rescalePacket (a n) u)⟫_ℂ = 0)
    (hin : Tendsto (fun n => testedNorm m i (rescalePacket (a n) u) false (date n))
      atTop (𝓝 1))
    (hout : Tendsto (fun n => testedNorm m j (rescalePacket (a n) v) true (date n))
      atTop (𝓝 1))
    (herr : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, hardError m i j u v (a n) (date n) < ε * a n ^ 3) :
    Tendsto (fun n => observedProbability m i j (rescalePacket (a n) u)
      (rescalePacket (a n) v) (date n) / (a n)^6) atTop (𝓝 (‖bracketTree p u v‖^2)) := by
  let C := bracketTree p u v
  let amp n := transition m i j (rescalePacket (a n) u) (rescalePacket (a n) v) (date n)
  have hpos : ∀ᶠ n in atTop, 0 < a n := (tendsto_nhdsWithin_iff.mp ha).2
  have hamp : Tendsto (fun n => amp n / ((a n)^3 : ℝ)) atTop (𝓝 C) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hpos, herr ε hε] with n hn he
    have hpow : 0 < a n ^ 3 := pow_pos hn _
    have hcoef : (((a n)^3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpow.ne'
    have hdiff : amp n / ((a n)^3 : ℝ) - C =
        (amp n - ((a n)^3 : ℝ) * C) / ((a n)^3 : ℝ) := by
      field_simp
    rw [dist_eq_norm, hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hpow.le]
    exact (div_lt_iff₀ hpow).2 (by simpa [hardError, hrs, C, amp] using he)
  have hquot := ((hamp.norm.div (hin.mul hout) (by norm_num : (1 : ℝ) * 1 ≠ 0)).pow 2)
  simp only [one_mul, div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hpos, horth] with n hn ho
  have hnorm : ‖amp n‖ = ‖tested m i j (rescalePacket (a n) u)
      (rescalePacket (a n) v) (date n)‖ := by
    simp [amp, transition, ho, Complex.norm_I]
  simp only [Pi.div_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hn.le 3), hnorm,
    observedProbability]
  have hsix : a n ^ 6 = (a n ^ 3)^2 := by ring
  rw [hsix, ← div_pow, div_div, div_div, mul_comm (a n ^ 3)]

theorem power_mul_log_limit (q : ℝ) :
    Tendsto (fun t : ℝ => t ^ 2 * |Real.log t| ^ q) (𝓝[>] 0) (𝓝 0) := by
  have h := isLittleO_abs_log_rpow_rpow_nhdsGT_zero q (by norm_num : (-2 : ℝ) < 0)
  refine h.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  rw [Real.rpow_neg htpos.le, div_inv_eq_mul, Real.rpow_two, mul_comm]

theorem hardError_undated (m : Ends z) (hHard : HardEstimates m) {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hrs : r + s = 5)
    {U : Set (Shell r)} {V : Set (Shell s)} (hUV : Hard U V)
    {u : Sector r} {v : Sector s} (hu : supported U u) (hv : supported V v)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (i : EndKind r) (j : EndKind s) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, hardError m i j u v (a n) none < ε * a n ^ 3 := by
  obtain ⟨b, _, _, h⟩ := hHard 5 (by decide)
  obtain ⟨B, hB⟩ := (h r s hr hs hrs U V hUV).1
  let q := max b 0
  let Nu := normSector (cartesian c u)
  let Nv := normSector (cartesian c v)
  let K := max B 0 * Nu * Nv * (2 : ℝ)^q
  have hNu : 0 ≤ Nu := Real.sqrt_nonneg _
  have hNv : 0 ≤ Nv := Real.sqrt_nonneg _
  have hlim : Tendsto (fun n => K * ((a n)^2 * |Real.log (a n)| ^ q)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ((power_mul_log_limit q).comp ha).const_mul K
  intro ε hε
  have hnear : ∀ᶠ n in atTop, a n ∈ Set.Icc 0 (Real.exp (-1)) :=
    ha.eventually (Icc_mem_nhdsGT (Real.exp_pos _))
  have hpos : ∀ᶠ n in atTop, 0 < a n := (tendsto_nhdsWithin_iff.mp ha).2
  filter_upwards [ha.eventually hB, hnear, hpos, hlim.eventually (gt_mem_nhds hε)]
    with n hbound hclose hn hsmall
  have hlog : 1 ≤ |Real.log (a n)| := by
    have h := Real.log_le_log hn hclose.2
    rw [Real.log_exp] at h
    linarith [neg_le_abs (Real.log (a n))]
  have hgrowth : (1+|Real.log (a n)|)^b ≤ (2 : ℝ)^q * |Real.log (a n)|^q := by
    calc
      (1+|Real.log (a n)|)^b ≤ (1+|Real.log (a n)|)^q :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      _ ≤ (2 * |Real.log (a n)|)^q :=
        Real.rpow_le_rpow (by positivity) (by linarith) (le_max_right _ _)
      _ = _ := Real.mul_rpow (by norm_num) (abs_nonneg _)
  change hardError m none none u v (a n) none < _
  calc
    hardError m none none u v (a n) none ≤ B * (a n)^5 * (1+|Real.log (a n)|)^b * Nu * Nv :=
      (hbound u v hu hv).2
    _ = B * Nu * Nv * (a n)^5 * (1+|Real.log (a n)|)^b := by ring
    _ ≤ max B 0 * Nu * Nv * (a n)^5 * ((2 : ℝ)^q * |Real.log (a n)|^q) := by
      gcongr
      exact le_max_left _ _
    _ = (K * ((a n)^2 * |Real.log (a n)|^q)) * (a n)^3 := by dsimp [K]; ring
    _ < ε * (a n)^3 := mul_lt_mul_of_pos_right hsmall (pow_pos hn _)

section Five

variable (m : Ends z) (hFive : Canonical.FiveLegs m)
variable {U : Set (Shell 2)} {V : Set (Shell 3)} (hUV : Hard U V)
variable {F : Set (Sector 2)} {G : Set (Sector 3)}
variable (hF : SmoothPackets c F U) (hG : SmoothPackets c G V)
variable (hsc : ∀ u ∈ F, ScalarPair u) (hten : ∀ v ∈ G, TensorTriple v)
variable {u : Sector 2} {v : Sector 3} (hu : u ∈ F) (hv : v ∈ G)
variable {a : ℕ → ℝ} {t : ℕ → Dates} (ha : fastDates a t) (i : EndKind 2) (j : EndKind 3)

include hFive hUV hF hG hsc hten hu hv ha

theorem five_hardError_dated :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      hardError m i j u v (a n) (some (t n)) < ε * a n ^ 3 ∧
      hardError m j i v u (a n) (some (t n)) < ε * a n ^ 3 ∧
      bracketTree p v u = conj (bracketTree p u v) := by
  intro ε hε
  filter_upwards [hFive U V hUV F G hF hG hsc hten a t ha ε hε] with n h
  exact h u hu v hv i j

theorem five_hardError (hHard : HardEstimates m) (dated : Bool) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      hardError m i j u v (a n) (if dated then some (t n) else none) < ε * a n ^ 3 := by
  cases dated
  · exact hardError_undated m hHard (by decide) (by decide) (by decide) hUV
      (hF.1 u hu).1 (hG.1 v hv).1 ha.1 i j
  · intro ε hε
    exact (five_hardError_dated m hFive hUV hF hG hsc hten hu hv ha i j ε hε).mono fun _ h => h.1

theorem five_hardError_reverse (hHard : HardEstimates m) (hVU : Hard V U) (dated : Bool) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      hardError m j i v u (a n) (if dated then some (t n) else none) < ε * a n ^ 3 := by
  cases dated
  · exact hardError_undated m hHard (by decide) (by decide) (by decide) hVU
      (hG.1 v hv).1 (hF.1 u hu).1 ha.1 j i
  · intro ε hε
    exact (five_hardError_dated m hFive hUV hF hG hsc hten hu hv ha i j ε hε).mono fun _ h => h.2.1

end Five
end QG.Scalar.Scattering
