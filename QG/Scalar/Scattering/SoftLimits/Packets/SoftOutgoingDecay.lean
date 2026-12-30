import QG.Scalar.Scattering.SoftLimits.Packets.SoftFormedPair
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandNorm
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandPairing

/-! Decay of the formed outgoing correction on the hard-pair soft observation band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem softOutgoing_trace_tendsto (c : Constants) (q : Shell 2) (l : Space3)
    (hl : l ≠ 0) (i : Component) {a t : ℕ → ℝ}
    (ht : Tendsto (fun n => a n ^ 6 * t n / (1 + |Real.log (a n)|)) atTop (cocompact ℝ)) :
    Tendsto (fun n => softTrace c (a n) none q l i -
      softTrace c (a n) (some (t n)) q l i) atTop (𝓝 0) := by
  have hl₀ := norm_pos_iff.mpr hl
  have hFreq : Tendsto (fun n => |a n ^ 6 * t n * ‖l‖ / c.hbar| / (1 + |Real.log (a n)|))
      atTop atTop := by
    refine ((tendsto_norm_cocompact_atTop.comp ht).atTop_mul_const
      (div_pos hl₀ c.quantum)).congr fun n => ?_
    have hLog : 0 < 1 + |Real.log (a n)| := by positivity
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos c.quantum, abs_of_pos hLog, abs_of_pos hl₀]
    ring
  rcases i with ⟨i,j⟩ | ⟨⟩
  · let T (b : Fin 2) : ℂ := (Tsoft (nullVec (q b)) (unitDirection l) i j : ℝ)
    have hf (b : Fin 2) :
        Tendsto (fun n => formation c (a n) (some (t n)) (q b) l) atTop (𝓝 1) :=
      tendsto_formation c a t (fun _ => q b) (fun _ => l) hFreq
    have hs := tendsto_finsetSum Finset.univ fun (b : Fin 2) _ => (hf b).const_mul (T b)
    simpa only [softTrace, formation, T, mul_one, sub_self] using
      (tendsto_const_nhds (x := ∑ b, T b)).sub hs
  · simpa only [softTrace, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

private theorem softOutgoing_hard_measurable {c : Constants}
    {U V : Set (Shell 2)} {F : Set (Sector 2)} (hUV : Hard U V) (hF : SmoothPackets c F U)
    {u : Sector 2} (hu : u ∈ F) (j : Spins 2) :
    Measurable (fun q => softHardOutput c V u q j) := by
  have hV := (softHard_enclosure hUV).2.1.measurableSet
  have hKernel := softTreeKernel_measurable c
    (fun i => ((hF.1 u hu).2.2 i 0).continuous.measurable) j
  have hSection : Measurable (fun q => softHardSection c u q j) :=
    hKernel.stronglyMeasurable.integral_prod_right'.measurable
  have hEq : (fun q => softHardOutput c V u q j) =
      (permutedShellSet V).indicator (fun q => softHardSection c u q j) := by
    funext q
    by_cases hq : q ∈ permutedShellSet V <;> simp [softHardOutput, hq]
  rw [hEq]
  exact hSection.indicator hV

/-- The outgoing correction vanishes uniformly for the packet family and every
supported Cartesian unit test as the signed date escapes on the logarithmic scale. -/
theorem softOutgoingShift_uniform {c : Constants} {U V : Set (Shell 2)}
    {F : Set (Sector 2)} {r : ℝ} (hUV : Hard U V) (hF : SmoothPackets c F U)
    (hr : 0 < r) (R : ℝ) {a t : ℕ → ℝ}
    (ht : Tendsto (fun n => a n ^ 6 * t n / (1 + |Real.log (a n)|)) atTop (cocompact ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∀ᶠ n in atTop, ∀ u ∈ F,
      let Z := softShiftProfile c (a n) (t n) (softHardOutput c V u)
      normSector (cartesian c (P.indicator Z)) < ε ∧
        ∀ v, supported P v → normSector (cartesian c v) ≤ 1 → ‖softRead v Z‖ < ε := by
  intro P
  obtain ⟨hP, ⟨δ, hδ, hleg⟩, hcone, E, hE, henergy⟩ := softBand_data (R := R) hUV hr
  obtain ⟨C, hC, htree⟩ := softTreeKernel_bound hUV hF
  let K := C * phaseTwo.real univ
  have hK : 0 ≤ K := mul_nonneg hC measureReal_nonneg
  by_contra hbad
  obtain ⟨s, hs, hw⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  simp only [not_forall, exists_prop] at hw
  choose u hu hlarge using hw
  let w (n : ℕ) := softShiftProfile c (a (s n)) (t (s n)) (softHardOutput c V (u n))
  have hm (n j) : Measurable (fun k => w n k j) :=
    (softShift_measurable c 0 0 _ _ (softOutgoing_hard_measurable hUV hF (hu n)) j).2
  have hhard (n) (q : Shell 2) (hq : q ∈ V) (j : Spins 2) :
      ‖softHardOutput c V (u n) q j‖ ≤ K := by
    rw [softHardOutput_eq c (u n) hq]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ (htree _ (hu n) q hq j))
  have hbound (n) (k : Shell 3) (hk : k ∈ P) (j : Spins 3) :
      ‖w n k j‖ ≤ |c.vertex| / (2 * r) * (8 * E) * K := by
    let q := firstTwo k
    let l := k 2
    let pref : ℂ := ((-c.vertex / (2 * ‖l‖) : ℝ) : ℂ)
    have hq : (total q).1 ≤ E := by
      apply le_trans _ (henergy k hk)
      rw [total, total, Fin.sum_univ_two, Fin.sum_univ_three]
      change ‖k 0‖ + ‖k 1‖ ≤ ‖k 0‖ + ‖k 1‖ + ‖k 2‖
      exact le_add_of_nonneg_right (norm_nonneg _)
    have htrace (d : Option ℝ) : ‖softTrace c (a (s n)) d q l (j 2)‖ ≤ 4 * E :=
      (norm_softTrace_le c _ d q (hcone k hk).2 (j 2)).trans
        (mul_le_mul_of_nonneg_left hq (by norm_num))
    have hdiff : ‖softTrace c (a (s n)) none q l (j 2) -
        softTrace c (a (s n)) (some (t (s n))) q l (j 2)‖ ≤ 8 * E := by
      calc
        _ ≤ 4 * E + 4 * E := (norm_sub_le _ _).trans (add_le_add (htrace _) (htrace _))
        _ = _ := by ring
    have hDen : 0 ≤ 2 * ‖l‖ := by positivity
    have hpref : ‖pref‖ ≤ |c.vertex| / (2 * r) := by
      rw [show ‖pref‖ = |c.vertex| / (2 * ‖l‖) by
        simp only [pref, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
          abs_of_nonneg hDen]]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hk.2.1 (by norm_num))
    simp only [w, softShiftProfile, norm_mul]
    exact mul_le_mul (mul_le_mul hpref hdiff (norm_nonneg _) (by positivity))
      (hhard n q hk.1 (firstTwo j)) (norm_nonneg _) (by positivity)
  obtain ⟨hmem, hnorm⟩ := softBand_norm c hP hδ hleg (w := w) (Eventually.of_forall hm)
    (by positivity : 0 ≤ |c.vertex| / (2 * r) * (8 * E) * K) (Eventually.of_forall hbound)
  have hlim := hnorm ((ae_restrict_mem hP.measurableSet).mono fun k hk j => by
    have htrace := softOutgoing_trace_tendsto c (firstTwo k) (k 2) (hcone k hk).2 (j 2)
      (a := a ∘ s) (t := t ∘ s) (ht.comp hs.tendsto_atTop)
    have hprefix := htrace.const_mul (((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ))
    simp only [mul_zero] at hprefix
    exact hprefix.zero_mul_isBoundedUnder_le
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n =>
        hhard n (firstTwo k) hk.1 (firstTwo j))))
  obtain ⟨n, hn, hLp⟩ := ((hlim.eventually_lt_const hε).and hmem).exists
  exact hlarge n ⟨hn, fun _ hv hv₁ =>
    (softBand_pairing_le c hv hδ hleg hv₁ hLp).trans_lt hn⟩

end QG.Scalar.Scattering
