import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Fields.Operators.Marks
import QG.Canonical.CarrierLabels

/-! Canonical slice response, including the branch condition at each variation
and support of the causal difference for complete sources. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius
namespace QG.Scalar.Fields
open ScalarModel Boson

variable {c : Constants} {x : Realized c} {g : Metric4} {φ : Function4}
  {I : Set ℝ} {J K r a : Source}

theorem source_off_locus {p : Four} (h : p ∉ locus J) :
    J.1 p = 0 ∧ J.2 p = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport (fun hj => h (Or.inl hj)),
    image_eq_zero_of_notMem_tsupport (fun hj => h (Or.inr hj))⟩

theorem spacelike_pair (hJ : CompleteSource g φ I J)
    (hr : Green c g φ I K r true) (ha : Green c g φ I K a false)
    (h : ∀ p ∈ locus J, ∀ q ∈ locus K, ¬ Reaches g I p q ∧ ¬ Reaches g I q p) :
    sourcePair g J (r - a) = 0 := by
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun p => ?_
  by_cases hp : p ∈ locus J
  · have ht := hJ.2.2.2.1 (Set.mem_image_of_mem Prod.fst hp)
    have hz : (r.1 p, r.2 p) = 0 := by
      by_contra hn
      obtain ⟨q,hq,hqp⟩ := (hr.2 p ht).2.2 hn
      exact (h p hp q hq).2 hqp
    have hw : (a.1 p, a.2 p) = 0 := by
      by_contra hn
      obtain ⟨q,hq,hpq⟩ := (ha.2 p ht).2.2 hn
      exact (h p hp q hq).1 hpq
    rw [Prod.mk_eq_zero] at hz hw
    simp [hz.1, hz.2, hw.1, hw.2, contract]
  · obtain ⟨hj,hs⟩ := source_off_locus hp
    simp [hj, hs, contract]

theorem zero_green (c : Constants) (g : Metric4) (φ : Function4) (I : Set ℝ) (ret : Bool) :
    Green c g φ I 0 0 ret := by
  refine ⟨fun _ => ⟨contDiffOn_const, contDiffOn_const⟩, fun p _ => ⟨?_,?_,?_⟩⟩
  · exact Matrix.isSymm_zero
  · simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, smul_zero, add_zero]
    exact hasDerivAt_const (0 : ℝ) (fieldEq c g φ p)
  · simp

variable (e : Canonical.Background x) {d : History} {i : ℕ}

theorem date_mark (d : History) {i : ℕ} (hi : i < d.length) {t : ℝ}
    (ht : t ∈ interior d i) :
    Mark d (atDate d i t) ∧ waitTime d i ≠ 0 := by
  change t ∈ Set.uIoo (0 : ℝ) (waitTime d i) at ht
  rw [Set.uIoo_eq_union] at ht
  have h : (0 < t ∧ t < waitTime d i) ∨ (waitTime d i < t ∧ t < 0) := ht
  have hw : waitTime d i ≠ 0 := by rcases h with h | h <;> linarith [h.1,h.2]
  refine ⟨Or.inr ⟨i,hi,t / waitTime d i,?_,rfl⟩,hw⟩
  rcases h with h | h
  · have hp := h.1.trans h.2
    exact ⟨(div_pos h.1 hp).le, (div_lt_one hp).mpr h.2 |>.le⟩
  · have hn := h.1.trans h.2
    exact ⟨div_nonneg_of_nonpos h.2.le hn.le,
      (div_le_iff_of_neg hn).mpr (by simpa using h.1.le)⟩

theorem follow_date (hi : i < d.length) {t : ℝ} (ht : t ∈ interior d i) :
    Canonical.follow e (atDate d i t) = Canonical.segment e d i t := by
  rw [atDate, follow_prefixAt e hi, div_mul_cancel₀ _ (date_mark d hi ht).2]

theorem segment_branch (hd : Canonical.Regular e d) (hi : i < d.length)
    {t : ℝ} (ht : t ∈ interior d i) :
    Canonical.TangentBuffer.OnBranch e.stationaryBranch (Canonical.segment e d i t) := by
  obtain ⟨δ,hδ,hs,_,ht',_⟩ := e.regularOpening hd hi
  have hy := (hd ⟨i,hi⟩).1
  have hv := (e.evolution _ δ hy hs hδ).1.2 t (Set.Ioo_subset_Icc_self (ht' ht))
  exact e.onBranch hv.1 hv.2.1

theorem branch_variation {y z : Amp} (hy : inBall e.radius y) (hys : SmoothEnergy y)
    (hz : SmoothEnergy z) :
    ∀ᶠ t : ℝ in 𝓝 0, Canonical.TangentBuffer.OnBranch e.stationaryBranch (y + t • z) := by
  have he (t : ℝ) (m : ℕ) : xWeight m (y + t • z) = xWeight m y + t • xWeight m z := by
    funext k
    simp only [xWeight, weightedAmp, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm _ t]
  have hs (t : ℝ) : SmoothEnergy (y + t • z) := by
    intro m
    rw [X, he]
    exact amplitude_add (hys m) (line_valid (hz m) t)
  have hc : Continuous (fun t : ℝ => xNorm 2 (y + t • z)) := by
    have hx (t : ℝ) : xNorm 2 (y + t • z) =
        ‖ampLp (xWeight 2 y) + ampLp (t • xWeight 2 z)‖ := by
      rw [xNorm, ← ampLp_norm (hs t 2), he, ampLp_add hy.1 (line_valid (hz 2) _)]
    simp_rw [hx]
    exact (continuous_const.add (line_continuous (hz 2))).norm
  filter_upwards [(hc.tendsto 0).eventually_lt_const (show xNorm 2 (y + (0 : ℝ) • z) < e.radius by simpa using hy.2)]
    with t ht
  exact e.onBranch ⟨hs t 2, ht⟩ (hs t)

/-- The lifted source holds the background density fixed in the derivative. -/
def sliceReading (J : Source) (t : ℝ) (y : Amp) (z : Label) (s : ℝ) : ℝ :=
  let g := fun u => liftMetric c u (e.lift u)
  let v := y + s • energyData c z
  ∫ p, (contract (J.1 (t,p)) (g v p) + J.2 (t,p) * position v sc p) * massElement (g y p)

/-- The remaining elliptic input is a linear first variation continuous in
the ordinary one-particle norm. -/
theorem slice_dual (hd : Canonical.Regular e d) (hi : i < d.length)
    (h : ∀ t ∈ interior d i, ∃ F : Label →ₗ[ℝ] ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z, HasDerivAt (sliceReading e J t (Canonical.segment e d i t) z) (F z) 0 ∧
        |F z| ≤ C * normAmp (amplitude c.hbar z)) :
    ∃ f, Canonical.SliceDual e d i J f := by
  classical
  have H (t : ℝ) : ∃ u : Amp, t ∈ interior d i → Amplitude u ∧ ∀ z,
      HasDerivAt (sliceReading e J t (Canonical.segment e d i t) z)
        (2 * c.hbar * (pairAmp (amplitude c.hbar z) u).im) 0 := by
    by_cases ht : t ∈ interior d i
    · obtain ⟨F,C,hC,hF⟩ := h t ht
      obtain ⟨u,hu,_,he⟩ := label_dual c F hC (fun z => (hF z).2)
      exact ⟨u, fun _ => ⟨hu, fun z => by rw [he]; exact (hF z).1⟩⟩
    exact ⟨0, fun h' => (ht h').elim⟩
  choose f hf using H
  refine ⟨f, fun t ht => ⟨(hf t ht).1, fun z => ⟨?_, (hf t ht).2 z⟩⟩⟩
  have hy := segment_branch e hd hi ht
  exact branch_variation e hy.ball hy.smooth (Canonical.CarrierLabels.smoothLabels c z)

theorem slice_dual_unique {f h : ℝ → Amp} (hf : Canonical.SliceDual e d i J f)
    (hh : Canonical.SliceDual e d i J h) {t : ℝ} (ht : t ∈ interior d i) :
    f t =ᵐ[volume] h t := by
  refine label_separates c (hf t ht).1 (hh t ht).1 (fun z => ?_)
  have hp := c.quantum
  exact mul_left_cancel₀ (show 2 * c.hbar ≠ 0 by positivity)
    (((hf t ht).2 z).2.unique ((hh t ht).2 z).2)

theorem slice_dual_support {f : ℝ → Amp} (hf : Canonical.SliceDual e d i J f)
    {t : ℝ} (ht : t ∈ interior d i) (h : t ∉ Prod.fst '' locus J) :
    f t =ᵐ[volume] 0 := by
  refine label_separates c (hf t ht).1 zero_amplitude fun z => ?_
  have hz : sliceReading e J t (Canonical.segment e d i t) z = fun _ => 0 := by
    funext s
    apply integral_eq_zero_of_ae
    refine ae_of_all _ fun p => ?_
    obtain ⟨hm,hs⟩ := source_off_locus (show (t,p) ∉ locus J from fun hp => h ⟨_,hp,rfl⟩)
    simp [hm,hs,contract]
  have hd : HasDerivAt (sliceReading e J t (Canonical.segment e d i t) z)
      (2 * c.hbar * (pairAmp (amplitude c.hbar z) (f t)).im) 0 := ((hf t ht).2 z).2
  rw [hz] at hd
  have hp := c.quantum
  have he := (mul_eq_zero.mp (hd.unique (hasDerivAt_const _ _))).resolve_left (by positivity)
  rw [he]
  simp [pairAmp]

end QG.Scalar.Fields
