import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Returns.Laws.ClosingPulse
import QG.Scalar.Laboratory.Dials.ClockFourierBank
import QG.Scalar.Laboratory.Controls.ScoreScale

/-! A fixed finite annular family approximates a compact set in the
ordinary one-particle norm before and after physical dilation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Measurements.Laboratory.ApertureLow

open ScalarModel ScalarModel.Lab Boson
open private normAmp_pos_of_smooth from QG.Scalar.Laboratory.Dials.ClockFourierBank
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

private theorem dilate_annular {s : ℝ} (hs : 0 < s) {f : Amp} (hf : Annular f) :
    Annular (dilate s f) := by
  obtain ⟨hAmp, hSmooth, a, b, ha, hab, hSupp⟩ := hf
  refine ⟨dilate_valid hs hAmp, fun i m => ?_, a / s, b / s, div_pos ha hs,
    div_lt_div_of_pos_right hab hs, fun k hk => ?_⟩
  · have hsmooth : ContDiff ℝ m (fun k : Space3 => s • k) := by fun_prop
    exact contDiff_const.mul ((hSmooth i m).comp hsmooth)
  · have h : ‖s • k‖ ∉ Icc a b := by
      intro hb
      apply hk
      rw [norm_smul, Real.norm_of_nonneg hs.le, mul_comm] at hb
      exact ⟨(div_le_iff₀ hs).2 hb.1, (le_div_iff₀ hs).2 hb.2⟩
    funext i
    simp [dilate, hSupp _ h]

private theorem resolved_low_dilate (c : Constants) {f : Amp} (hf : Annular f)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ k, ‖k‖ ∉ Icc a b → f k = 0)
    {j : ℕ} {R : ℝ} (hR : 1 ≤ R) (hLower : (c.length * a)⁻¹ ≤ R)
    (hUpper : c.length * b ≤ R) (hScale : c.length * b < physicalS j) :
    resolvedSlot c j R (dilate (physicalS j) f) none := by
  let s := physicalS j
  have hs : 0 < s := QG.Scalar.Laboratory.physicalS_pos_score j
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  refine ⟨dilate_annular hs hf, fun k hk => ?_⟩
  have hb : ‖s • k‖ ∈ Icc a b := by
    by_contra h
    apply hk
    funext i
    simp [dilate, s, hSupp _ h]
  have hLen : c.length * ‖s • k‖ = s * (c.length * ‖k‖) := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    ring
  have hCap := mul_le_mul_of_nonneg_left hb.2 hc.le
  have hLow : c.length * ‖k‖ < 1 := by
    apply (mul_lt_mul_iff_right₀ hs).1
    rw [← hLen, mul_one]
    exact hCap.trans_lt hScale
  have hBudget : 1 ≤ R * s * (c.length * ‖k‖) := by
    calc
      1 ≤ R * (c.length * a) := (inv_le_iff_one_le_mul₀ (mul_pos hc ha)).1 hLower
      _ ≤ R * (c.length * ‖s • k‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.1 hc.le)
          (zero_le_one.trans hR)
      _ = R * s * (c.length * ‖k‖) := by rw [hLen, mul_assoc]
  refine ⟨?_, hLow, hBudget⟩
  change ‖(s * c.length) • k - (tone none * s * carrier j) • axis 2‖ ≤ R
  rw [tone, zero_mul, zero_mul, zero_smul, sub_zero, mul_comm s c.length, mul_smul,
    norm_smul, Real.norm_of_nonneg hc.le]
  exact hCap.trans hUpper

private theorem eventually_resolved_low_list (c : Constants) {m : ℕ}
    (g : Fin m → Amp) (hg : ∀ i, Annular (g i)) :
    ∃ R₀ ≥ (1 : ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ R ≥ R₀, ∀ i, resolvedSlot c j R (dilate (physicalS j) (g i)) none := by
  choose a b ha hab hSupp using fun i => (hg i).2.2
  have hc : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  let R₀ := 1 + (∑ i, (c.length * a i)⁻¹) + ∑ i, c.length * b i
  have hb (i : Fin m) : 0 < b i := (ha i).trans (hab i)
  have hSumA : 0 ≤ ∑ i, (c.length * a i)⁻¹ :=
    Finset.sum_nonneg fun i _ => inv_nonneg.mpr (mul_pos hc (ha i)).le
  have hSumB : 0 ≤ ∑ i, c.length * b i :=
    Finset.sum_nonneg fun i _ => (mul_pos hc (hb i)).le
  have hR₀ : 1 ≤ R₀ := by dsimp [R₀]; linarith
  have hScale : Tendsto physicalS atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hEventually : ∀ᶠ j : ℕ in atTop, ∀ i, c.length * b i < physicalS j :=
    eventually_all.mpr fun i => hScale.eventually (eventually_gt_atTop _)
  refine ⟨R₀, hR₀, ?_⟩
  filter_upwards [hEventually] with j hj R hR i
  have hA : (c.length * a i)⁻¹ ≤ ∑ k, (c.length * a k)⁻¹ :=
    Finset.single_le_sum (fun k _ => inv_nonneg.mpr (mul_pos hc (ha k)).le)
      (Finset.mem_univ i)
  have hB : c.length * b i ≤ ∑ k, c.length * b k :=
    Finset.single_le_sum (fun k _ => (mul_pos hc (hb k)).le) (Finset.mem_univ i)
  refine resolved_low_dilate c (hg i) (ha i) (hSupp i) (hR₀.trans hR)
    (hA.trans (?_ : _ ≤ R₀) |>.trans hR) (hB.trans (?_ : _ ≤ R₀) |>.trans hR) (hj i)
  all_goals dsimp [R₀]; linarith

private theorem exists_nonzero_annular (c : Constants) :
    ∃ f : Amp, Annular f ∧ 0 < normAmp f := by
  have hAxis : (axis 0 : Space3) ≠ 0 := by
    intro hz
    have h : (1 : ℝ) = 0 := by simpa [axis] using congrArg (fun k : Space3 => k 0) hz
    exact one_ne_zero h
  obtain ⟨z, hz, _, hzEq, _⟩ := Fields.exists_scalar_annular_at c hAxis
  exact ⟨amplitude c.hbar z, hz, normAmp_pos_of_smooth hz.1
    (fun i => (hz.2.1 i 0).continuous) (fun h => by simp [h] at hzEq)⟩

private theorem exists_annular_net (c : Constants) {K : Set Amp}
    (hK : IsCompact (ampLp '' K)) (hValid : ∀ f ∈ K, Amplitude f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → Amp), (∀ i, Annular (g i)) ∧
      (∃ i, 0 < normAmp (g i)) ∧ ∀ f ∈ K, ∃ i, normAmp (g i - f) ≤ ε := by
  obtain ⟨V, hVK, hV, hCover⟩ := hK.finite_cover_balls (half_pos hε)
  let : Fintype V := hV.fintype
  choose f hf hF using fun v : V => hVK v.property
  choose g hg hG using fun v : V => Fields.annular_approx_amp (hValid _ (hf v)) (half_pos hε)
  obtain ⟨u, hu, huPos⟩ := exists_nonzero_annular c
  let G : Option V → Amp := Option.rec u g
  let e := (Fintype.equivFin (Option V)).symm
  refine ⟨Fintype.card (Option V), G ∘ e, ?_, ⟨e.symm none, ?_⟩, ?_⟩
  · intro i
    change Annular (G (e i))
    cases h : e i with
    | none => exact hu
    | some v => exact hg v
  · simpa only [Function.comp_apply, e.apply_symm_apply] using huPos
  · intro w hw
    obtain ⟨v, hv, hNear⟩ := mem_iUnion₂.mp (hCover ⟨w, hw, rfl⟩)
    let q : V := ⟨v, hv⟩
    have hNear' : dist (ampLp w) (ampLp (f q)) < ε / 2 := by
      rw [hF q]
      exact hNear
    have hApprox : dist (ampLp (f q)) (ampLp (g q)) < ε / 2 := by
      rw [dist_eq_norm, ← ampLp_sub (hValid _ (hf q)) (hg q).1,
        ampLp_norm (amplitude_sub (hValid _ (hf q)) (hg q).1)]
      exact hG q
    refine ⟨e.symm (some q), ?_⟩
    have hChoice : G (e (e.symm (some q))) = g q := by rw [e.apply_symm_apply]
    change normAmp (G (e (e.symm (some q))) - w) ≤ ε
    rw [hChoice, ← ampLp_norm (amplitude_sub (hg q).1 (hValid w hw)),
      ampLp_sub (hg q).1 (hValid w hw), ← dist_eq_norm, dist_comm]
    exact (dist_triangle (ampLp w) (ampLp (f q)) (ampLp (g q))).trans (by linarith)

/-- One annular list works at every scale in the norm estimate, and after
one index cutoff each of its dilates is a resolved low mode for every
radius above the same fixed threshold. -/
theorem exists_low_approximating_list (c : Constants) {K : Set Amp}
    (hK : IsCompact (ampLp '' K)) (hValid : ∀ f ∈ K, Amplitude f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Fin m → Amp) (R₀ : ℝ),
      1 ≤ R₀ ∧ (∀ i, Annular (g i)) ∧
      (∀ j : ℕ, ∃ i, ampLp (dilate (physicalS j) (g i)) ≠ 0) ∧
      (∀ j : ℕ, ∀ f ∈ K, ∃ i,
        normAmp (dilate (physicalS j) (g i) - dilate (physicalS j) f) ≤ ε) ∧
      ∀ᶠ j : ℕ in atTop, ∀ R ≥ R₀, ∀ i,
        resolvedSlot c j R (dilate (physicalS j) (g i)) none := by
  obtain ⟨m, g, hg, ⟨i₀, hi₀⟩, hNear⟩ := exists_annular_net c hK hValid hε
  obtain ⟨R₀, hR₀, hSlot⟩ := eventually_resolved_low_list c g hg
  refine ⟨m, g, R₀, hR₀, hg, ?_, ?_, hSlot⟩
  · intro j
    refine ⟨i₀, norm_pos_iff.mp ?_⟩
    have hs := QG.Scalar.Laboratory.physicalS_pos_score j
    rw [ampLp_norm (dilate_valid hs (hg i₀).1), normAmp_dilate hs]
    exact hi₀
  · intro j f hf
    obtain ⟨i, hi⟩ := hNear f hf
    refine ⟨i, ?_⟩
    have hDiff : dilate (physicalS j) (g i) - dilate (physicalS j) f =
        dilate (physicalS j) (g i - f) := by funext k a; simp [dilate, mul_sub]
    rw [hDiff, normAmp_dilate (QG.Scalar.Laboratory.physicalS_pos_score j)]
    exact hi

end QG.Scalar.Measurements.Laboratory.ApertureLow
