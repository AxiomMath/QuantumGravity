import QG.Scalar.Laboratory.Controls.LowGram
import QG.Scalar.Laboratory.Dials.ClockSupply
import QG.Scalar.Laboratory.Controls.WorkingSpecies

/-! Joint skew for the physical working plane and both clock copies
when the clock bank is chosen inside the unit region of the cutoff. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Laboratory
open ScalarModel Boson Canonical.InstalledSupply

variable {c : Constants} {x : Realized c}

private theorem cutAmp_eq_self_of_clock_support {χ : ℝ → ℝ} {f : Amp}
    (hχ : ∀ t, t ≤ lowEdge x / 2 → χ t = 1)
    (hf : ∀ k, lowEdge x / 2 < c.length * ‖k‖ → f k = 0) :
    cutAmp c χ f = f := by
  ext k i
  by_cases h : c.length * ‖k‖ ≤ lowEdge x / 2
  · simp [cutAmp, weightedAmp, hχ _ h]
  · simp [cutAmp, weightedAmp, hf k (lt_of_not_ge h)]

private theorem pair_cutAmp_right {χ : ℝ → ℝ} (f g : Amp) :
    pairAmp f (cutAmp c χ g) = pairAmp (cutAmp c χ f) g := by
  apply congrArg (fun a : Space3 → ℂ => ∫ k, a k)
  funext k
  apply Finset.sum_congr rfl
  intro i _
  simp only [cutAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  ring

private theorem cutAmp_smul {χ : ℝ → ℝ} (a : ℂ) (f : Amp) :
    cutAmp c χ (a • f) = a • cutAmp c χ f := by
  ext k i
  simp only [cutAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private theorem sameSpan_join {ι κ : Type} {q p q₀ p₀ : ι → Amp} (h : sameSpan q p q₀ p₀)
    (qC pC : κ → Amp) :
    sameSpan (Sum.elim q qC) (Sum.elim p pC) (Sum.elim q₀ qC) (Sum.elim p₀ pC) := by
  let joined (u v : ι → Amp) :=
    Submodule.span ℝ (Set.range (Sum.elim u qC) ∪ Set.range (Sum.elim v pC))
  have extend (u v u' v' : ι → Amp)
      (H : ∀ f ∈ Submodule.span ℝ (Set.range u ∪ Set.range v),
        ∃ g ∈ Submodule.span ℝ (Set.range u' ∪ Set.range v'), f =ᵐ[volume] g) :
      ∀ f ∈ joined u v, ∃ g ∈ joined u' v', f =ᵐ[volume] g := by
    have hw : Submodule.span ℝ (Set.range u' ∪ Set.range v') ≤ joined u' v' := by
      apply Submodule.span_le.mpr
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.subset_span (Or.inl ⟨Sum.inl i, rfl⟩)
      · exact Submodule.subset_span (Or.inr ⟨Sum.inl i, rfl⟩)
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (⟨i | i, rfl⟩ | ⟨i | i, rfl⟩)
      · obtain ⟨g, hg, he⟩ := H (u i) (Submodule.subset_span (Or.inl (Set.mem_range_self i)))
        exact ⟨g, hw hg, he⟩
      · exact ⟨qC i, Submodule.subset_span (Or.inl ⟨Sum.inr i, rfl⟩), EventuallyEq.rfl⟩
      · obtain ⟨g, hg, he⟩ := H (v i) (Submodule.subset_span (Or.inr (Set.mem_range_self i)))
        exact ⟨g, hw hg, he⟩
      · exact ⟨pC i, Submodule.subset_span (Or.inr ⟨Sum.inr i, rfl⟩), EventuallyEq.rfl⟩
    | zero => exact ⟨0, (joined u' v').zero_mem, EventuallyEq.rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha', ea⟩ := ha
      obtain ⟨b', hb', eb⟩ := hb
      exact ⟨a' + b', (joined u' v').add_mem ha' hb', ea.add eb⟩
    | smul t a _ ha =>
      obtain ⟨a', ha', ea⟩ := ha
      exact ⟨t • a', (joined u' v').smul_mem t ha', ea.mono fun _ e => congrArg (t • ·) e⟩
  intro f
  change (∃ g ∈ joined q p, f =ᵐ[volume] g) ↔ ∃ g ∈ joined q₀ p₀, f =ᵐ[volume] g
  constructor
  · rintro ⟨g, hg, he⟩
    obtain ⟨g', hg', he'⟩ := extend q p q₀ p₀ (fun a ha => (h a).1 ⟨a, ha, EventuallyEq.rfl⟩) g hg
    exact ⟨g', hg', he.trans he'⟩
  · rintro ⟨g, hg, he⟩
    obtain ⟨g', hg', he'⟩ := extend q₀ p₀ q p (fun a ha => (h a).2 ⟨a, ha, EventuallyEq.rfl⟩) g hg
    exact ⟨g', hg', he.trans he'⟩

/-- For one finite working reference plane, the dilation threshold is
independent of the size or choice of the clock bank. The bank must be
orthogonal before cutting and supported in the region of unit cutoff.
The exact correction then leaves both clock copies and their common
configuration and momentum amplitudes intact. -/
theorem eventually_installedLow_of_clock_support {ι : Type} [Fintype ι] {q p : ι → Amp}
    (h : Shift q p) (hq : ∀ i, X 1 (q i)) (hp : ∀ i, X 1 (p i))
    (hqParity : ∀ i, realMate (q i) = (-1 : ℝ) • q i)
    (hpParity : ∀ i, realMate (p i) = p i) :
    ∀ᶠ L : ℝ in atTop, ∀ {r : ℕ} (D : Canonical.Timing.DialBank x r),
      (∀ s k z, z ∈ tsupport (D.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2) →
      (∀ i j, pairAmp (clockAmp D i) (dilate L (q j)) = 0 ∧
        pairAmp (clockAmp D i) (dilate L (p j)) = 0) →
      let qL := cutAmp c (lowCutoff x) ∘ dilate L ∘ q
      let pL := cutAmp c (lowCutoff x) ∘ dilate L ∘ p
      let Q := Sum.elim qL (modeQ ∘ clockAmp D)
      let P := Sum.elim (correctMomentum qL pL) (modeP ∘ clockAmp D)
      Shift Q P ∧ sameSpan Q P
        (cutAmp c (lowCutoff x) ∘ Sum.elim (dilate L ∘ q) (modeQ ∘ clockAmp D))
        (cutAmp c (lowCutoff x) ∘ Sum.elim (dilate L ∘ p) (modeP ∘ clockAmp D)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_lowWorkingCorrection x h hq hp hqParity hpParity]
    with L hL hWorking r D hD hCross
  let qL := cutAmp c (lowCutoff x) ∘ dilate L ∘ q
  let pL := cutAmp c (lowCutoff x) ∘ dilate L ∘ p
  have hCut (i : Clock r) : cutAmp c (lowCutoff x) (clockAmp D i) = clockAmp D i := by
    apply cutAmp_eq_self_of_clock_support (lowCutoff_spec x).2.2.1
    rintro z hz
    rcases i with ⟨⟨s, k⟩, d⟩
    cases d
    · exact image_eq_zero_of_notMem_tsupport (fun hz' => (not_le_of_gt hz) (hD s k z hz'))
    · have hzero : D.f s k (-z) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hz' => (not_le_of_gt hz)
          (by simpa only [norm_neg] using hD s k (-z) hz'))
      ext j
      simp [clockAmp, realMate, hzero]
  have hValid (i : ι) : Amplitude (pL i) := by
    have he : Amplitude (pL i - dilate L (p i)) := by
      have heq : pricedAmp c 0 (pL i - dilate L (p i)) = pL i - dilate L (p i) := by
        ext k j
        simp [pricedAmp, weightedAmp]
      rw [← heq]
      exact (priced_lowCutoff_error x hL 0 1 (hp i)).1
    simpa only [sub_add_cancel] using amplitude_add he
      (dilate_valid (zero_lt_one.trans_le hL) (h.1 i).2)
  have hqCross (i : Clock r) (j : ι) : pairAmp (clockAmp D i) (qL j) = 0 := by
    change pairAmp (clockAmp D i) (cutAmp c (lowCutoff x) (dilate L (q j))) = 0
    rw [pair_cutAmp_right, hCut i, (hCross i j).1]
  have hpCross (i : Clock r) (j : ι) : pairAmp (clockAmp D i) (pL j) = 0 := by
    change pairAmp (clockAmp D i) (cutAmp c (lowCutoff x) (dilate L (p j))) = 0
    rw [pair_cutAmp_right, hCut i, (hCross i j).2]
  refine ⟨join_clock_shift hWorking.1 D (fun i j => ⟨hqCross i j,
    pair_correctMomentum_zero qL pL (clockAmp_valid D i).1 hValid (hpCross i) j⟩), ?_⟩
  have hComm (a : ι → Amp) (K : Amp → Amp) (hK : ∀ i : Clock r,
      cutAmp c (lowCutoff x) (K (clockAmp D i)) = K (clockAmp D i)) :
      cutAmp c (lowCutoff x) ∘ Sum.elim (dilate L ∘ a) (K ∘ clockAmp D) =
        Sum.elim (cutAmp c (lowCutoff x) ∘ dilate L ∘ a) (K ∘ clockAmp D) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact hK i
  rw [hComm q modeQ (fun i => by rw [modeQ, cutAmp_smul, hCut i]),
      hComm p modeP (fun i => by rw [modeP, cutAmp_smul, hCut i])]
  exact sameSpan_join hWorking.2 _ _

/-- Install the joint occupation frame on the supplied working bank,
clock, and forty high packets. The full finite-price correction is
built on one dilation tail, independently of the later choice of
clock bank inside the unit-cutoff region. -/
theorem eventually_installedFrame_of_clock_support {ι : Type} [Fintype ι]
    {w : Field x} (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) {m order : ℕ} {ε : ℝ} (hε : 0 < ε)
    {q p : (ι ⊕ Fin m) → Amp} (h : Shift q p)
    (hq : ∀ i, X (order + 1) (q i)) (hp : ∀ i, X (order + 1) (p i))
    (hqParity : ∀ i, realMate (q i) = (-1 : ℝ) • q i)
    (hpParity : ∀ i, realMate (p i) = p i) :
    ∀ᶠ L : ℝ in atTop, ∀ {A : OscFrame w ι} {j : ℕ}
      (U : Canonical.Timing.StockBand A j ε) (F : Canonical.Spares.Frame U.D m),
      F.q = dilate L ∘ q → F.p = dilate L ∘ p →
      Canonical.Spares.disjointClock F U.modes →
      (∀ s k z, z ∈ tsupport (U.modes.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2) →
      (∀ i,
        let f := packetAmp c U.E j i
        Annular f ∧ pairAmp f f = 1 ∧ ∀ k ∈ tsupport f,
          lowEdge x ≤ c.length * ‖k‖ ∧
          |c.length * ‖k‖ - ScalarModel.Lab.bandSlot j i| < (j : ℝ) ^ (-3 : ℤ) ∧
          0 < ScalarModel.Lab.side i * k 2) →
      (∀ i l, i ≠ l →
        Disjoint (tsupport (packetAmp c U.E j i)) (tsupport (packetAmp c U.E j l))) →
      ∃ P : Frame U F order, P.χ = lowCutoff x ∧ P.clock = clockAmp U.modes := by
  have hq1 (i : ι ⊕ Fin m) : X 1 (q i) := (QG.Scalar.Geometry.lower_X (by omega) (hq i)).1
  have hp1 (i : ι ⊕ Fin m) : X 1 (p i) := (QG.Scalar.Geometry.lower_X (by omega) (hp i)).1
  filter_upwards [eventually_installedLow_of_clock_support (x := x) h hq1 hp1 hqParity hpParity,
    eventually_priced_workingCorrection x h order hq hp hε, eventually_lowCutoff_gram_unit x h hq1 hp1]
    with L hLow hPrice hG A j U F hQ hP hD hSupport hPackets hSep
  have hCross (i : Clock U.r) (j : ι ⊕ Fin m) :
      pairAmp (clockAmp U.modes i) (dilate L (q j)) = 0 ∧
        pairAmp (clockAmp U.modes i) (dilate L (p j)) = 0 := by
    change pairAmp (clockAmp U.modes i) ((dilate L ∘ q) j) = 0 ∧
      pairAmp (clockAmp U.modes i) ((dilate L ∘ p) j) = 0
    rw [← hQ, ← hP]
    rcases i with ⟨⟨s, k⟩, d⟩
    cases d
    · exact ⟨(hD s k j).1, (hD s k j).2.1⟩
    · exact (hD s k j).2.2
  have hSpecies := correctMomentum_cut_species F.q F.p F.pairs F.species
    (χ := lowCutoff x) (by rw [hQ, hP]; exact hG)
  rw [hQ, hP] at hSpecies
  obtain ⟨hS, hSpan⟩ := hLow U.modes hSupport hCross
  obtain ⟨P, hχ, _, _, hClock⟩ :=
    QG.Scalar.Fields.installedFrame a S b hx w U F (lowCutoff_spec x)
      (q := cutAmp c (lowCutoff x) ∘ dilate L ∘ q)
      (p := correctMomentum (cutAmp c (lowCutoff x) ∘ dilate L ∘ q)
        (cutAmp c (lowCutoff x) ∘ dilate L ∘ p))
      (clock := clockAmp U.modes) (fun i => by rw [hQ, hP]; exact hSpecies i)
      (fun i => (clockAmp_valid U.modes i).2) hS
      (by rw [hQ, hP]; exact hSpan)
      (fun i k hk => by rw [hQ, hP]; exact hPrice i k hk)
      (fun i k _ => by
        have h0 : pricedAmp c k 0 = 0 := by funext z; simp [pricedAmp, weightedAmp]
        change Amplitude (pricedAmp c k (clockAmp U.modes i - clockAmp U.modes i)) ∧
          normAmp (pricedAmp c k (clockAmp U.modes i - clockAmp U.modes i)) ≤ ε
        rw [sub_self, h0, normAmp_zero]
        exact ⟨zero_amplitude, hε.le⟩) hPackets hSep
  exact ⟨P, hχ, hClock⟩

end QG.Scalar.Laboratory
