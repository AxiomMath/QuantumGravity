import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalRecord
import QG.Scalar.BlackHoles.Records.Memory.PageCurve

/-! Early replacement and aggregate peak tests on one terminal tape. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.ScalarModel.RecordTape QG.Recognition QG.Witness
open QG.Canonical.BH.IdleLaw
open QG.Scalar.Records

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}
  {Z : Sorted N A i h}

/-- The comparison channel of the fixed sorted prefix, on the physical
prefix carrier. -/
def terminalSortedBitChannel {δ : ℝ} (S : JointSort Z δ) (y : ℝ) :
    Channel Qubit (Z.Y.d.H (Z.tape.through y)) :=
  process (postChannel (inclusionChannel S.sorted) (Z.Y.d.split (Z.tape.through y)).left) Z.Y.qubit

private theorem terminalSortedBitChannel_pull {δ : ℝ} (S : JointSort Z δ) (y : ℝ) :
    (terminalSortedBitChannel S y).pull = sortedBit S y := by
  funext U
  change isometry Z.Y.qubit ((inclusionChannel S.sorted).pull (Z.Y.d.past y U)) = _
  rw [inclusion_pull]
  rfl

/-- The model and its coordinates live on the fixed sorted prefix. The
error recorded here is the comparison within that prefix, before charging
the coherent terminal sorting error. -/
structure TerminalCutComparison {δ : ℝ} (S : JointSort Z δ) (y : ℝ) where
  rank : ℕ
  coordinates : Unitary (Dits rank) (Z.Y.d.H (Z.tape.through y))
  model : Channel Qubit (Dits rank)
  error : ℝ
  compare : ErrorLE
    (postChannel (terminalSortedBitChannel S y) (inclusionChannel coordinates.symm.toLinearIsometry)).pull
    model.pull error

namespace TerminalCutComparison

variable {δ y : ℝ} {S : JointSort Z δ} (K : TerminalCutComparison S y)

/-- The actual prefix channel, in the coordinates of the supplied model. -/
def actual : Channel Qubit (Dits K.rank) :=
  postChannel (bitChannel Z.Y y) (inclusionChannel K.coordinates.symm.toLinearIsometry)

private theorem actual_return (U : Op (Z.Y.d.H (Z.tape.through y))) :
    (bitChannel Z.Y y).pull U = K.actual.pull (isometry K.coordinates.toLinearIsometry U) := by
  rw [actual, postChannel_pull, inclusion_pull, unitary_cancel]

/-- All qubit readings spend the joint sort error once. -/
theorem actual_error : ErrorLE K.actual.pull K.model.pull (δ + K.error) := by
  have he : ErrorLE (bitChannel Z.Y y).pull (terminalSortedBitChannel S y).pull δ := by
    rw [bitChannel_pull, terminalSortedBitChannel_pull]
    exact bitError_of_sort S y
  exact ErrorLE_triangle (ErrorLE_postChannel (inclusionChannel K.coordinates.symm.toLinearIsometry) he)
    K.compare

/-- Early complete replacement and Bell information on the same actual
cut follow from one numerical replacement test in the sorted coordinates. -/
theorem early (fallback : State (Dits K.rank))
    {σ ω : State (joint (Dits K.rank) (Fin 2))}
    (hσ : Applies K.model (bellDensity (Fin 2)) σ)
    (hω : Applies (prepare Qubit fallback) (bellDensity (Fin 2)) ω)
    {u t ε : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hnear : predual σ ω ≤ 2 * u) (hsort : δ + K.error ≤ 2 * t)
    (hprivate : δ + K.error + 2 * predual σ ω ≤ R ^ (-1 + ε))
    (hreference : conditionalModulus 2 t + conditionalModulus 2 u ≤ ε) :
    PrivateLE (Z.Y.bit y) (R ^ (-1 + ε)) ∧ Page.withReference (Z.Y.bit y) 0 ε := by
  obtain ⟨hp, hr⟩ := early_read K.actual_error ht hsort fallback hσ hω hu hnear hprivate hreference
  rw [← bitChannel_pull]
  exact ⟨relabel_private K.coordinates K.actual_return hp,
    relabel_reference K.coordinates K.actual_return hr⟩

/-- The three optimal readings use one Bell-reference model. Replacement
and score calibration are measured separately from the sort error. -/
theorem peak {p₀ q t ε : ℝ}
    (scores : bellChance K.model.pull Set.univ = (1 + 3 * p₀) / 4 ∧
      bestError K.model.pull Set.univ = 3 * (1 - p₀) / 2)
    {ω : State (joint (Dits K.rank) (Fin 2))}
    (hω : Applies K.model (bellDensity (Fin 2)) ω)
    (info : ∃ a, Reduced (idleSplit (Fin K.rank) (Fin 2)).left.pull ω a ∧
      entropy a + Real.log 2 - entropy ω = 2 * p₀ * Real.log 2)
    (ht : 0 < t) (hd : δ + K.error ≤ 2 * t)
    (hscore : δ + K.error + 3 * |p₀ - q| / 2 ≤ ε)
    (href : conditionalModulus 2 t + 2 * |p₀ - q| * Real.log 2 ≤ ε) :
    Page.peakRead (Z.Y.bit y) q ε := by
  rw [← bitChannel_pull]
  exact relabel_peak K.coordinates K.actual_return
    (peak_read_near K.actual K.model K.actual_error scores hω info ht hd hscore href)

/-- One scalar tolerance covers the three normalized readings at any
chosen score within `distance` of the model's affine score parameter. -/
structure PeakBudget {δ y : ℝ} {S : JointSort Z δ} (K : TerminalCutComparison S y)
    (p₀ distance ε : ℝ) : Prop where
  optima : bellChance K.model.pull Set.univ = (1 + 3 * p₀) / 4 ∧
    bestError K.model.pull Set.univ = 3 * (1 - p₀) / 2
  reference : ∃ (ω : State (joint (Dits K.rank) (Fin 2))) (a : State (Dits K.rank)),
    Applies K.model (bellDensity (Fin 2)) ω ∧
    Reduced (idleSplit (Fin K.rank) (Fin 2)).left.pull ω a ∧
    entropy a + Real.log 2 - entropy ω = 2 * p₀ * Real.log 2
  errors : ∃ t > 0, δ + K.error ≤ 2 * t ∧
    δ + K.error + 3 * distance / 2 ≤ ε ∧
    conditionalModulus 2 t + 2 * distance * Real.log 2 ≤ ε

/-- In particular, the same model can be calibrated to the independently
measured bare score and the canonical limiting fraction. -/
theorem PeakBudget.read {p₀ distance ε q : ℝ}
    (H : K.PeakBudget p₀ distance ε) (hq : |p₀ - q| ≤ distance) :
    Page.peakRead (Z.Y.bit y) q ε := by
  obtain ⟨scores, ⟨ω, a, hω, ha, hi⟩, t, ht, hd, hscore, href⟩ := H
  apply K.peak scores hω ⟨a, ha, hi⟩ ht hd
  · linarith only [hq, hscore]
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq zero_le_two) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))).trans href

end TerminalCutComparison

/-- A uniform additive error on all prefix sizes changes the loss of a
completed peak by at most twice that error. -/
private theorem peak_of_prefix_comparison {P : Tape} (d : Marginals P) (τ σ : State P.H)
    {last y loss error : ℝ}
    (compare : ∀ t ∈ Set.Icc 0 last, ∀ u, d.size τ (P.through t) u →
      ∃ v, d.size σ (P.through t) v ∧ |v - u| ≤ error)
    (peak : Page.peak d τ last y loss) : Page.peak d σ last y (loss + 2 * error) := by
  obtain ⟨date, window, u, hu, hmax⟩ := peak
  obtain ⟨v, hv, hyv⟩ := compare y window u hu
  refine ⟨date, window, v, hv, fun t ht => ?_⟩
  obtain ⟨a, ha, hmax⟩ := hmax t ht
  obtain ⟨b, hb, htab⟩ := compare t ht a ha
  exact ⟨b, hb, by linarith only [hmax, (abs_le.mp hyv).1, (abs_le.mp htab).2]⟩

/-- An actual and a sorted reduction of the same logical input have the
same completed-cut domain. The one joint error controls peak losses in
both directions. -/
theorem terminal_peak_comparison {δ : ℝ} (S : JointSort Z δ) (hδ : δ ≤ 1)
    {ρ : State Letters} {τ σ : State Z.tape.H}
    (hτ : Reduced Z.Y.record.pull ρ τ) (hσ : Reduced (sortedReadout S).record.pull ρ σ)
    (sizes : ∀ t ∈ Set.Icc 0 Z.Y.last, ∃ u, Z.Y.d.size σ (Z.tape.through t) u)
    {y loss : ℝ} :
    let error := δ * (2 + Real.log (Fintype.card Z.tape.String) - Real.log δ)
    (Page.peak Z.Y.d τ Z.Y.last y loss → Page.peak Z.Y.d σ Z.Y.last y (loss + 2 * error)) ∧
    (Page.peak Z.Y.d σ Z.Y.last y loss → Page.peak Z.Y.d τ Z.Y.last y (loss + 2 * error)) := by
  refine ⟨peak_of_prefix_comparison _ _ _ (fun t ht v hv => ?_),
    peak_of_prefix_comparison _ _ _ (fun t _ _ hu => prefixEntropy_of_sort S hδ hτ hσ t hu)⟩
  obtain ⟨u, hu⟩ := sizes t ht
  obtain ⟨v', hv', he⟩ := prefixEntropy_of_sort S hδ hτ hσ t hu
  rw [size_unique Z.Y.d τ _ hv' hv, abs_sub_comm] at he
  exact ⟨u, hu, he⟩

private theorem terminal_sizes_on_reduction {ε : ℝ}
    (hcuts : QG.Canonical.BH.Page.allCuts B.pair F i Z.Y R ε)
    {ρ : State Letters} {τ : State Z.tape.H} (hτ : Reduced Z.Y.record.pull ρ τ) :
    ∀ y ∈ Set.Icc 0 Z.Y.last, ∃ a, Z.Y.d.size τ (Z.tape.through y) a ∧
      |a / R ^ 2 - QG.Canonical.BH.Page.curve B.pair F i y| ≤ ε := by
  obtain ⟨σ, hσ, hall⟩ := hcuts.2 ρ
  intro y hy
  obtain ⟨a, b, ⟨u, hu, hs⟩, hb, he, _⟩ := hall y hy
  exact ⟨a, ⟨u, fun V => (hu V).trans ((hσ _).trans (hτ _).symm), hs⟩, he⟩

/-- The actual scalar prefix estimates apply to any reached terminal state. The finite-tape
maximum and normalized curve gap then give exact peak attainment and localization on that
same state. -/
theorem terminal_peak_localization {radius : ℝ} (hradius : 0 < radius) :
    ∃ gap > 0, ∀ {ε loss : ℝ}, QG.Canonical.BH.Page.allCuts B.pair F i Z.Y R ε →
      QG.Canonical.BH.Page.pageDate B.pair F i ≤ Z.Y.last → 0 < R →
      2 * ε + loss / R ^ 2 < gap →
      ∀ {ρ : State Letters} {τ : State Z.tape.H}, Reduced Z.Y.record.pull ρ τ →
        (∃ y, Page.peak Z.Y.d τ Z.Y.last y 0) ∧
        ∀ y, Page.peak Z.Y.d τ Z.Y.last y loss →
          |y - QG.Canonical.BH.Page.pageDate B.pair F i| < radius := by
  obtain ⟨gap, hgap, loc⟩ := peak_localized B.pair F i
    (QG.Scalar.Barriers.alpha_pos F) (QG.Scalar.Barriers.sigmaRate_pos F) hradius
  refine ⟨gap, hgap, fun hcuts hlast hR hbudget ρ τ hτ => ?_⟩
  have hs := terminal_sizes_on_reduction hcuts hτ
  exact ⟨peak_exists _ _ _ Z.Y.latest.1.le (fun y hy => (hs y hy).imp fun _ h => h.1),
    fun y hy => loc _ _ hlast hR hbudget hs hy⟩

/-- The completed physical peaks are tested using the corresponding cuts
of the one fixed sorted model. Both the bare aggregate score and the
limiting fraction calibrate the same model and the same actual read. -/
theorem terminal_maximum_aggregate_of_sort {δ ξ ε εCurve : ℝ} (S : JointSort Z δ)
    (Q : Scores Z) (hδ : δ ≤ 1)
    (ideal : QG.Canonical.BH.Page.allCuts B.pair F i (sortedReadout S) R εCurve)
    (location : ∀ {ρ : State Letters} {τ : State Z.tape.H}, Reduced Z.Y.record.pull ρ τ →
      ∀ y, Page.peak Z.Y.d τ Z.Y.last y (ξ * R) →
        |y - QG.Canonical.BH.Page.pageDate B.pair F i| ≤ ε)
    (calibrate : ∀ y, (∃ (ρ : State Letters) (σ : State Z.tape.H),
        Reduced (sortedReadout S).record.pull ρ σ ∧ Page.peak Z.Y.d σ Z.Y.last y
          (ξ * R + 2 * (δ * (2 + Real.log (Fintype.card Z.tape.String) - Real.log δ)))) →
        ∃ (K : TerminalCutComparison S y) (p₀ distance : ℝ),
          |Q.prob y - Page.fraction F| ≤ ε ∧ |p₀ - Q.prob y| ≤ distance ∧
          |p₀ - Page.fraction F| ≤ distance ∧ K.PeakBudget p₀ distance ε) :
    QG.Canonical.BH.Page.maximum B.pair F i Z.Y R ε ξ ∧ aggregate Q ξ ε := by
  have hcuts := allCuts_of_sort S hδ ideal
  have measured (ρ : State Letters) (τ : State Z.tape.H) (hτ : Reduced Z.Y.record.pull ρ τ)
      (y : ℝ) (hy : Page.peak Z.Y.d τ Z.Y.last y (ξ * R)) :
      (|Q.prob y - Page.fraction F| ≤ ε ∧ Page.peakRead (Z.Y.bit y) (Q.prob y) ε) ∧
      Page.peakRead (Z.Y.bit y) (Page.fraction F) ε := by
    obtain ⟨σ, hσ, hs⟩ := ideal.2 ρ
    have sizes (t : ℝ) (ht : t ∈ Set.Icc 0 Z.Y.last) : ∃ u, Z.Y.d.size σ (Z.tape.through t) u := by
      obtain ⟨u, _, hu, _⟩ := hs t ht
      exact ⟨u, hu⟩
    obtain ⟨K, p₀, distance, hprob, hbare, hfraction, hmodel⟩ :=
      calibrate y ⟨ρ, σ, hσ, (terminal_peak_comparison S hδ hτ hσ sizes).1 hy⟩
    exact ⟨⟨hprob, hmodel.read K hbare⟩, hmodel.read K hfraction⟩
  refine ⟨⟨(canonical_page_crossing B.pair F i).2, fun ρ => ?_⟩,
    fun ρ τ hτ y hy => (measured ρ τ hτ y hy).1⟩
  obtain ⟨τ, hτ, hs⟩ := hcuts.2 ρ
  refine ⟨τ, hτ, peak_exists _ _ _ Z.Y.latest.1.le (fun t ht => ?_),
    fun y hy => ⟨location hτ y hy, (measured ρ τ hτ y hy).2⟩⟩
  obtain ⟨u, _, hu, _⟩ := hs t ht
  exact ⟨u, hu⟩

/-- The conditional entropy loss depends only on the reference qubit.
This also transfers a saturated late reference reading. -/
theorem TerminalCutComparison.reference {δ y : ℝ} {S : JointSort Z δ}
    (K : TerminalCutComparison S y) {t q ε₀ ε : ℝ}
    (ht : 0 < t) (hd : δ + K.error ≤ 2 * t)
    {ω : State (joint (Dits K.rank) (Fin 2))}
    (hω : Applies K.model (bellDensity (Fin 2)) ω)
    {a : State (Dits K.rank)} (ha : Reduced (idleSplit (Fin K.rank) (Fin 2)).left.pull ω a)
    (hinfo : |entropy a + Real.log 2 - entropy ω - q| ≤ ε₀)
    (href : conditionalModulus 2 t + ε₀ ≤ ε) : Page.withReference (Z.Y.bit y) q ε := by
  rw [← bitChannel_pull]
  exact relabel_reference K.coordinates K.actual_return
    (withReference_mono (reference_transfer K.actual_error ht hd hω ha hinfo) href)

/-- The early numerical replacement and its cost before transfer to the
actual prefix. Both estimates use the same Bell input. -/
structure TerminalCutComparison.EarlyBudget {δ y : ℝ} {S : JointSort Z δ}
    (K : TerminalCutComparison S y) (ε : ℝ) : Prop where
  estimate : ∃ (fallback : State (Dits K.rank)) (σ ω : State (joint (Dits K.rank) (Fin 2)))
    (u t : ℝ), Applies K.model (bellDensity (Fin 2)) σ ∧
      Applies (prepare Qubit fallback) (bellDensity (Fin 2)) ω ∧
      0 < u ∧ 0 < t ∧ predual σ ω ≤ 2 * u ∧ δ + K.error ≤ 2 * t ∧
      δ + K.error + 2 * predual σ ω ≤ R ^ (-1 + ε) ∧
      conditionalModulus 2 t + conditionalModulus 2 u ≤ ε

/-- A numerical reference reading can be furnished independently of the
calibrated physical decoder. Its transport costs only the reference rank. -/
structure TerminalCutComparison.ReferenceBudget {δ y : ℝ} {S : JointSort Z δ}
    (K : TerminalCutComparison S y) (target ε : ℝ) : Prop where
  estimate : ∃ (ω : State (joint (Dits K.rank) (Fin 2))) (a : State (Dits K.rank)) (t error : ℝ),
    Applies K.model (bellDensity (Fin 2)) ω ∧
    Reduced (idleSplit (Fin K.rank) (Fin 2)).left.pull ω a ∧
    0 < t ∧ δ + K.error ≤ 2 * t ∧
    |entropy a + Real.log 2 - entropy ω - target| ≤ error ∧ conditionalModulus 2 t + error ≤ ε

private theorem canDecode_of_calibrated_terminalBit {y ε : ℝ}
    (hc : calibratesBit (Z.Y.bit y) Set.univ ε) : CanDecode (Z.Y.bit y) ε := by
  obtain ⟨D, U, _, hd⟩ := hc
  refine ⟨⟨bitChannel Z.Y y, fun _ => rfl⟩, postChannel D (rotation U), ?_⟩
  have he : ((postChannel D (rotation U)).pull : Pull _ _) = D.pull ∘ pullOp U := by
    funext V
    rw [postChannel_pull, rotationPull]
    rfl
  rw [he]
  exact hd

/-- The ordinary late decoder and canonical calibrated decoder can be the
same operation. The calibration error is charged exactly once. -/
theorem terminal_decoded_of_sort {δ ε γ : ℝ} (S : JointSort Z δ)
    (early : ∀ y ∈ Set.Icc 0 Z.Y.last,
      γ ≤ QG.Canonical.BH.Page.capacity B.pair F i y - QG.Canonical.BH.Page.h B.pair F i y →
      ∃ K : TerminalCutComparison S y, K.EarlyBudget ε)
    (late : ∀ y ∈ Set.Icc 0 Z.Y.last,
      γ ≤ QG.Canonical.BH.Page.h B.pair F i y - QG.Canonical.BH.Page.capacity B.pair F i y →
      ∃ (error : ℝ) (K : TerminalCutComparison S y),
        calibratesBit (sortedBit S y) Set.univ error ∧ δ + error ≤ R ^ (-2 + ε) ∧
        K.ReferenceBudget (2 * Real.log 2) ε) :
    QG.Canonical.BH.Page.decoded B.pair F i Z.Y (R ^ (-1 + ε)) (R ^ (-2 + ε)) γ ε ∧
    ∀ y ∈ Set.Icc 0 Z.Y.last,
      γ ≤ QG.Canonical.BH.Page.h B.pair F i y - QG.Canonical.BH.Page.capacity B.pair F i y →
      calibratesBit (Z.Y.bit y) Set.univ (R ^ (-2 + ε)) := by
  have hlate (y : ℝ) (hy : y ∈ Set.Icc 0 Z.Y.last)
      (hgap : γ ≤ QG.Canonical.BH.Page.h B.pair F i y - QG.Canonical.BH.Page.capacity B.pair F i y) :
      calibratesBit (Z.Y.bit y) Set.univ (R ^ (-2 + ε)) ∧
        Page.withReference (Z.Y.bit y) (2 * Real.log 2) ε := by
    obtain ⟨error, K, hc, hbudget, ⟨ω, a, t, e, hω, ha, ht, hsort, hi, hr⟩⟩ := late y hy hgap
    obtain ⟨D, U, haccess, X, Y, hchannels, hbound⟩ := calibratedBit_of_sort S y hc
    exact ⟨⟨D, U, haccess, X, Y, hchannels, hbound.trans hbudget⟩, K.reference ht hsort hω ha hi hr⟩
  have hearly (y : ℝ) (hy : y ∈ Set.Icc 0 Z.Y.last)
      (hgap : γ ≤ QG.Canonical.BH.Page.capacity B.pair F i y - QG.Canonical.BH.Page.h B.pair F i y) :
      PrivateLE (Z.Y.bit y) (R ^ (-1 + ε)) ∧ Page.withReference (Z.Y.bit y) 0 ε := by
    obtain ⟨K, ⟨a, σ, ω, u, t, hσ, hω, hu, ht, hn, hs, hp, hr⟩⟩ := early y hy hgap
    exact K.early a hσ hω hu ht hn hs hp hr
  exact ⟨fun y hy => ⟨hearly y hy, fun hgap =>
    let out := hlate y hy hgap
    ⟨canDecode_of_calibrated_terminalBit out.1, out.2⟩⟩, fun y hy hgap => (hlate y hy hgap).1⟩

private theorem terminalCuts_mono {e ε : ℝ} (he : e ≤ ε)
    (hcuts : QG.Canonical.BH.Page.allCuts B.pair F i Z.Y R e) :
    QG.Canonical.BH.Page.allCuts B.pair F i Z.Y R ε := by
  refine ⟨hcuts.1.trans he, fun ρ => ?_⟩
  obtain ⟨τ, hτ, all⟩ := hcuts.2 ρ
  refine ⟨τ, hτ, fun y hy => ?_⟩
  obtain ⟨a, b, ha, hb, hcurve, hnet⟩ := all y hy
  exact ⟨a, b, ha, hb, hcurve.trans he, hnet.trans he⟩

/-- Increase a budget without changing the padded layout, sorted
isometry, or coherent comparison witnesses. -/
def terminalSort_atBudget {clock δ : ℝ} (S : JointSort Z clock) (hle : clock ≤ δ) : JointSort Z δ where
  layout := S.layout
  vacant := ⟨S.vacant.oldZero, S.vacant.unidentified, S.vacant.close.trans hle, S.vacant.reserved⟩
  sorted := S.sorted
  oldPackets := S.oldPackets
  padding := S.padding
  coherent v hv := by
    obtain ⟨e, he, hnorm⟩ := S.coherent v hv
    have h₀ := (predualPos _ _).trans S.vacant.close
    exact ⟨e, he, hnorm.trans (pow_le_pow_left₀ h₀ hle 2)⟩
  joint := by
    obtain ⟨U, V, hpull, herror⟩ := S.joint
    exact ⟨U, V, hpull, herror.trans hle⟩
  delivered := by
    obtain ⟨U, V, hpull, herror⟩ := S.delivered
    exact ⟨U, V, hpull, herror.trans hle⟩
  cuts y := by
    obtain ⟨U, V, hpull, herror⟩ := S.cuts y
    exact ⟨U, V, hpull, herror.trans hle⟩

/-- Assemble the terminal result with the chosen sort. The sort may have
smaller error than the terminal tolerance. Entropy, chronological return,
and the output decoder keep their separate error budgets. -/
theorem terminalResults_of_sort_tests {clock δ ε ξ γ C εCurve : ℝ} (S : JointSort Z clock)
    (Q : Scores Z) (hclock : clock ≤ 1)
    (collection : oneCollection Z ε δ C) (chron : chronology Z ε δ)
    (hgrid : S.layout.grid.refines ε) (hbudget : clock ≤ δ)
    (ideal : QG.Canonical.BH.Page.allCuts B.pair F i (sortedReadout S) R εCurve)
    (curveBudget : εCurve + clock * (2 + Real.log (Fintype.card Z.tape.String) - Real.log clock) / R ^ 2 ≤ ε)
    (entropyBudget : clock * (2 + Real.log (Fintype.card Z.tape.String) - Real.log clock) ≤ δ)
    (recovery : QG.Canonical.BH.Page.decoded B.pair F i Z.Y (R ^ (-1 + ε)) (R ^ (-2 + ε)) γ ε ∧
      ∀ y ∈ Set.Icc 0 Z.Y.last,
        γ ≤ QG.Canonical.BH.Page.h B.pair F i y - QG.Canonical.BH.Page.capacity B.pair F i y →
        calibratesBit (Z.Y.bit y) Set.univ (R ^ (-2 + ε)))
    (peaks : QG.Canonical.BH.Page.maximum B.pair F i Z.Y R ε ξ ∧ aggregate Q ξ ε) :
    terminalResults Z ε ξ γ δ C := by
  refine ⟨collection, ⟨⟨terminalSort_atBudget S hbudget, hgrid⟩, chron.2⟩,
    ⟨terminalCuts_mono curveBudget (allCuts_of_sort S hclock ideal),
    recovery.1, peaks.1, fun ρ => ?_⟩, ⟨Q, peaks.2⟩, recovery.2⟩
  obtain ⟨τ, a, b, hτ, ha, hb, he⟩ := terminalEntropy_of_sort S hclock ρ
  exact ⟨τ, a, b, hτ, ha, hb, he.trans entropyBudget⟩

end QG.Scalar.Evaporation
