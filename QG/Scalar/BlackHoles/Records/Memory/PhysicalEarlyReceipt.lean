import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralPeakAllDates
import QG.Scalar.BlackHoles.Records.Memory.EntropyCommonSupport
import QG.Scalar.BlackHoles.Records.Memory.PageCurve
import QG.Scalar.BlackHoles.Barriers.Apertures.Evaporation

/-! Pre-admission cut dates and entropy transport on the installed record. -/

noncomputable section
open Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- No fresh guide arrives by the admission date. -/
theorem admission_lt_recv (Q : Plan M A i h d ε C δ) (hR : 0 < R)
    (u : Q.timing.Port) : 120 < Q.route.recv u / R ^ 3 := by
  have ht : 120 * R ^ 3 < portTime Q.timing u := by
    unfold portTime Schedule.date loadTime τ₀ Lw
    have hd := d.positive.2.1
    have hv : 0 < d.v := by linarith [d.positive.2.2.2.2.1.1]
    have hstep : 0 ≤ ((u.val : ℝ) + 1) * (2 * Real.pi / (d.v * d.δ)) * R /
        (Q.timing.slots : ℝ) := by positivity
    have hs : 0 ≤ R ^ (1 + d.ζ) := Real.rpow_nonneg hR.le _
    linarith
  exact (lt_div_iff₀ (pow_pos hR 3)).mpr (ht.trans_le (Q.radiation.arrival u))

/-- Before admission, the final tape cut contains precisely the image
of the old train cut. The right endpoints of both cuts are included. -/
theorem preAdmission_cut_eq (Q : Plan M A i h d ε C δ) (hR : 0 < R)
    {y : ℝ} (hy : y < 120) :
    Q.tape.through y =
      (Q.oldTrain.tape.through y).map
        (Q.oldList.fromLattice.trans ⟨Subtype.val, Subtype.val_injective⟩) := by
  have hold (j : Fin Q.tape.n) (hj : Q.tape.time j ≤ y) : j ∈ Q.radiation.old := by
    by_contra hn
    have hf := (Set.ext_iff.mp Q.radiation.split j).not.mp hn
    obtain ⟨⟨u, k⟩, rfl⟩ := Classical.not_not.mp hf
    change Q.tape.time (Q.radiation.fresh u k) ≤ y at hj
    rw [Q.radiation.newDates] at hj
    exact (not_lt_of_ge hj) (hy.trans (admission_lt_recv Q hR u))
  ext j
  simp only [Tape.through, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hj
    let a : OldIndex Q.radiation := ⟨j, hold j hj⟩
    have ha : a ∈ Set.range Q.oldList.fromLattice := by
      by_contra hn
      have ht := Q.oldList.atJoin a hn
      change Q.tape.time j = 120 at ht
      linarith
    obtain ⟨k, hk⟩ := ha
    have hjk := congrArg Subtype.val hk
    refine ⟨k, ?_, hjk⟩
    exact ((Q.oldList.sameLattice k).2.symm.trans (congrArg Q.tape.time hjk)) ▸ hj
  · rintro ⟨k, hk, rfl⟩
    exact ((Q.oldList.sameLattice k).2 ▸ hk)

/-- At admission, every fresh history is still in the traced factor.
Its path sum returns exactly the Gram of the admitted body coefficients. -/
theorem centralAtAdmission_pairing (V : Run Q r) (hR : 0 < R)
    (v w : Letters.E) (T : Op (Register (CutString (Q.tape.through 120))))
    (τ : Path Q.timing) :
    ⟪v, (centralCutChannel V 120).pull T w⟫_ℂ =
      ∑ l : Fin Q.load.old, ∑ k : Fin Q.load.old,
        (∑ j : Fin (D d R Q.start), Q.load.coeff w k j 0 * conj (Q.load.coeff v l j 0)) *
          ⟪centralPrefixGuide V 120 τ l, T (centralPrefixGuide V 120 τ k)⟫_ℂ := by
  have hm : measuredPrefixLength Q.route 120 = 0 := by
    unfold measuredPrefixLength
    have hempty : Finset.univ.filter
        (fun u : Q.timing.Port => Q.route.recv u / R ^ 3 ≤ 120) = ∅ := by
      ext u
      simp [(admission_lt_recv Q hR u).not_ge]
    rw [hempty, Finset.card_empty]
  let m := measuredPrefixLength Q.route 120
  have hm' : m = 0 := hm
  have hτ : τ ∈ fixedSuffixHistories Q.timing m τ := by simp [fixedSuffixHistories]
  let a : ↥(fixedSuffixHistories Q.timing m τ) := ⟨τ, hτ⟩
  let _ : Unique ↥(fixedSuffixHistories Q.timing m τ) :=
    ⟨⟨a⟩, fun σ => Subtype.ext (funext fun u =>
      (Finset.mem_filter.mp σ.property).2 u (hm'.symm ▸ Nat.zero_le _))⟩
  rw [centralCutChannel_prefix_pairing V hR (by norm_num : (120 : ℝ) ≤ 120) v w T τ]
  simp only [Fintype.sum_unique, hm, prior_zero, pathVector_zero, centralLevelPair, ite_true,
    centralInputColumn, inputColumn_pair]
  rfl

/-- Actual layouts identify the nested centered channels with the
canonical restriction on the same digit labels. -/
theorem centralCutChannel_restriction (V : Run Q r) {y z : ℝ} (hyz : y ≤ z)
    (T : Op (Register (CutString (Q.tape.through y)))) :
    (centralCutChannel V y).pull T =
      (centralCutChannel V z).pull ((restriction (nested Q.tape hyz)).pull T) := by
  have hc (a : ℝ) (G : Op (Register (CutString (Q.tape.through a)))) :
      V.read.d.past a
        (isometry (V.occupiedRead.coords.layout (Q.tape.through a)).symm.toLinearIsometry G) =
          (canonicalMarginals Q.tape).past a G := by
    apply op_ext_ket
    intro u v
    change ⟪ket u, V.read.d.read _ _ (ket v)⟫_ℂ =
      ⟪ket u, (canonicalMarginals Q.tape).read _ G (ket v)⟫_ℂ
    rw [V.occupiedRead.coords.action, read_entry]
    rfl
  let U := (restriction (nested Q.tape hyz)).pull T
  calc
    _ = V.inverse.read 0 ((canonicalMarginals Q.tape).past y T) :=
      (centralCutChannel_pull V y T).trans (congrArg (V.inverse.read 0) (hc y T))
    _ = V.inverse.read 0 ((canonicalMarginals Q.tape).past z U) :=
      congrArg (V.inverse.read 0) (past_restriction Q.tape hyz T)
    _ = _ :=
      ((centralCutChannel_pull V z U).trans (congrArg (V.inverse.read 0) (hc z U))).symm

/-- The old train's occupied contract gives its uniform entropy profile
on the external tape, after the very same incident isometry. -/
theorem trainOccupied_external_prefix {D₀ : Canonical.BH.Train B i b 120 R C}
    {U : Iso Letters x.H} {η γ : ℝ} {n : ℕ} (hR : 0 < R)
    (hocc : D₀.occupied U n η γ) (ρ : State Letters) :
    ∃ α : State D₀.tape.H, Reduced (isometry U ∘ D₀.external.pull) ρ α ∧
      ∀ y ∈ Icc 0 (120 : ℝ), ∃ s, D₀.cuts.size α (D₀.tape.through y) s ∧
        |s / R ^ 2 - Canonical.BH.oldEntropy B.pair F i y| ≤ η := by
  obtain ⟨τ, hτ, hprefix, _⟩ := hocc.2.1 ρ
  obtain ⟨α, hα⟩ := channelState (process D₀.external U) ρ
  have hα' : Reduced (isometry U ∘ D₀.external.pull) ρ α := fun X => (hα X).symm
  refine ⟨α, hα', fun y hy => ?_⟩
  obtain ⟨s, t, u, v, hJ, herr⟩ := hprefix.1 y hy
  obtain ⟨K, Q₀, Φ, ω, hΦ, hω, _, _, a, v₀, ha, _, hS, _⟩ := hJ
  have hm (X : Op (D₀.cuts.H (D₀.tape.through y))) :
      Φ.pull (Q₀.left.pull X) = D₀.bank.left.pull (D₀.cuts.past y X) := by
    simpa only [Q₀.right.total, D₀.bank.right.total, Marginals.past, mul_one] using hΦ X 1
  have hbank (X : Op D₀.tape.H) : D₀.channel.pull (D₀.bank.left.pull X) = D₀.external.pull X := by
    simpa only [D₀.bank.right.total, D₀.body.total, mul_one] using D₀.jointRead X 1
  refine ⟨s, ⟨a, fun X => ?_, hS⟩, ?_⟩
  · calc
      _ = ω.read (Q₀.left.pull X) := ha X
      _ = τ.read (Φ.pull (Q₀.left.pull X)) := hω _
      _ = τ.read (D₀.bank.left.pull (D₀.cuts.past y X)) := by rw [hm]
      _ = ρ.read (isometry U (D₀.channel.pull (D₀.bank.left.pull (D₀.cuts.past y X)))) :=
        hτ _
      _ = _ := by rw [hbank, hα']; rfl
  · have hscale : s / R ^ 2 - Canonical.BH.oldEntropy B.pair F i y =
        (s - Canonical.BH.oldEntropy B.pair F i y * R ^ 2) / R ^ 2 := by
      field_simp
    rw [hscale, abs_div, abs_of_pos (sq_pos_of_pos hR), div_le_iff₀ (sq_pos_of_pos hR)]
    linarith only [herr, abs_nonneg (t - Canonical.BH.oldEntropy B.pair F i 120 * R ^ 2),
      abs_nonneg (u - (Canonical.BH.oldEntropy B.pair F i 120 * R ^ 2 -
        Canonical.BH.oldEntropy B.pair F i y * R ^ 2)),
      abs_nonneg (v - 2 * (Canonical.BH.oldEntropy B.pair F i y * R ^ 2))]

/-- An upper bound on the centered old-prefix comparison transports
to the actual final record with the common occupied-support error. -/
theorem centralEarlyEntropyUpper_of_comparison (V : Run Q r) (ρ : State Letters)
    {η tol₀ tol : ℝ} (hR : 0 < R) (hη : η ≤ 1)
    (herror : ErrorLE V.read.record.pull (V.inverse.read 0) η)
    (hold : CentralOldSupport V)
    (hprofile : ∀ (β : State Q.tape.H), Reduced (V.inverse.read 0) ρ β →
      ∀ y ∈ Ico 0 120, y ≤ V.read.last →
        ∃ s, V.read.d.size β (Q.tape.through y) s ∧
          s / R ^ 2 ≤ Canonical.BH.Page.curve B.pair F i y + tol₀)
    (hbudget : ∀ y ∈ Ico 0 120, y ≤ V.read.last →
      η * (2 + Real.log (centralCommonLabels V (Q.tape.through y)).card - Real.log η) /
        R ^ 2 ≤ tol - tol₀) :
    CentralEarlyEntropyUpper V ρ tol := by
  obtain ⟨α, β, hα, hβ, hclock⟩ := run_measuredEntropy_clock V ρ herror hη
  intro ν hν y hy hlast
  let S := Q.tape.through y
  obtain ⟨a, b, ha, hb, hab⟩ := hclock y (centralCommonLabels V S)
    (centralCommonLabels_actual V S) (centralCommonLabels_support V hR hold S ρ hβ)
  obtain ⟨s, hs, hsup⟩ := hprofile β hβ y hy hlast
  have hsame := measuredSize_unique V.read.d hb hs
  have hclip := (div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).mpr (abs_le.mp hab).2
  rw [sub_div, hsame] at hclip
  obtain ⟨σ, hσ, hS⟩ := ha
  refine ⟨a, ⟨σ, fun T => (hσ T).trans ((hα _).trans (hν _).symm), hS⟩, ?_⟩
  linarith only [hclip, hsup, hbudget y hy hlast]

/-- On the old part of the calendar the emitted-entropy branch has
not reached either the Page date or the old reference stop. -/
theorem preAdmission_oldEntropy_eq_curve
    (hpage : 120 < Canonical.BH.Page.pageDate B.pair F i) {y : ℝ} (hy : y ≤ 120) :
    Canonical.BH.oldEntropy B.pair F i y = Canonical.BH.Page.curve B.pair F i y := by
  have hsource : y ≤ Canonical.BH.sourceEnd B.pair i :=
    hy.trans ((show (120 : ℝ) ≤ 180 by norm_num).trans
      (QG.Scalar.Barriers.sourceEnd_bounds B.pair i).1.le)
  have hpeak : y < Canonical.BH.Page.pageDate B.pair F i := hy.trans_lt hpage
  have hmass := QG.Scalar.Barriers.mass_cubic_pos B.pair F i
    (hpeak.trans (canonical_page_crossing B.pair F i).1.2)
  rw [(canonical_page_branches B.pair F i).1 y hpeak.le, Canonical.BH.oldEntropy,
    min_eq_left hsource, Canonical.BH.muLaw, Canonical.BH.Page.h, Canonical.BH.Page.z,
    max_eq_left hmass.le]

/-- The old train supplies the leading entropy when its external cut is
compared to the measured cut in complete norm. Both reductions are
compressed into the same charged finite support before paying the error. -/
theorem centralEarlyEntropyUpper_of_train (V : Run Q r) (ρ : State Letters)
    {U : Iso Letters x.H} {η γ e tol : ℝ} {n : ℕ} (hR : 0 < R) (he : e ≤ 1)
    (hpage : 120 < Canonical.BH.Page.pageDate B.pair F i)
    (hocc : Q.oldTrain.occupied U n η γ)
    (htransport : ∀ y ∈ Ico 0 120, y ≤ V.read.last →
      ∃ (I : Iso (Q.oldTrain.cuts.H (Q.oldTrain.tape.through y))
                     (V.read.d.H (Q.tape.through y)))
        (K : Hilbert) (W : Iso K (V.read.d.H (Q.tape.through y)))
        (_ : FiniteDimensional ℂ K.E),
        let actual := V.read.record.pull ∘ V.read.d.past y
        let old := isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.past y ∘ isometry I
        ErrorLE actual old e ∧ actual (projector W) = 1 ∧ old (projector W) = 1 ∧
          e * (2 + Real.log (Module.finrank ℂ K.E) - Real.log e) / R ^ 2 ≤ tol - η) :
    CentralEarlyEntropyUpper V ρ tol := by
  obtain ⟨β, hβ, htrain⟩ := trainOccupied_external_prefix hR hocc ρ
  intro ν hν y hy hlast
  obtain ⟨I, K, W, hfinite, hnear, hact, hold, hbudget⟩ := htransport y hy hlast
  let _ : FiniteDimensional ℂ K.E := hfinite
  obtain ⟨b, ⟨α, ha, hS⟩, hb⟩ := htrain y ⟨hy.1, hy.2.le⟩
  obtain ⟨σ, hσ⟩ := channelState (inclusionChannel I) α
  have hσI : Reduced (isometry I) α σ := fun X => by
    simpa only [inclusion_pull] using (hσ X).symm
  have hσ' : Reduced
      (isometry U ∘ Q.oldTrain.external.pull ∘ Q.oldTrain.cuts.past y ∘ isometry I) ρ σ :=
    fun X => (hσI X).trans ((ha _).trans (hβ _))
  obtain ⟨τ, hτ⟩ := channelState (V.read.d.split (Q.tape.through y)).left ν
  have hτ' : Reduced (V.read.d.past y) ν τ := fun X => (hτ X).symm
  have hτ'' : Reduced (V.read.record.pull ∘ V.read.d.past y) ρ τ :=
    fun X => (hτ' X).trans (hν _)
  have hdist := predual_of_error hnear (Set.mem_univ ρ) hτ'' hσ'
  have hτW : τ.read (projector W) = 1 := by rw [hτ'', hact, readOne]
  have hσW : σ.read (projector W) = 1 := by rw [hσ', hold, readOne]
  obtain ⟨s, b', hSτ, hSσ, herr⟩ := entropy_common_support W hτW hσW hdist he
  have hb' := entropyRead_unique hSσ ((EntropyRead_isometry I hσI b).mpr hS)
  have hclip := (div_le_div_iff_of_pos_right (sq_pos_of_pos hR)).mpr (abs_le.mp herr).2
  rw [sub_div, hb'] at hclip
  rw [preAdmission_oldEntropy_eq_curve hpage hy.2.le] at hb
  exact ⟨s, ⟨τ, hτ', hSτ⟩, by linarith only [hclip, (abs_le.mp hb).2, hbudget]⟩

end QG.Scalar.Records
