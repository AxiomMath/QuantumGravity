import QG.Witness.ReachedRecords
import QG.Witness.Amplification

/-! One record rectangle for every retained subset of a finite design. Estimate the change
in a reached record under a one-column perturbation. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace Topology

namespace QG.Canonical.RecordMasks

open QG.ScalarModel QG.Cutoffs QG.Witness QG.Recognition QG.Approximation

variable {c : Constants} (x : Realized c)

def finiteWord {n g s : ℕ} (w : List (BoundedLetter n))
    (i : LevelSetting g s x.Q.cutoff.series.threshold) (p : Fin n → ℝ) : Op x.H :=
  let A := levelArray x.Q.cutoff g s
  let J : Iso (A.H i) x.H := (x.Q.embed (site i.setting)).toLinearIsometry
  includeOp J (boundedWord (A.osc i).dyn w p)

def actualRegisteredError {n g s : ℕ} (w : List (BoundedLetter n))
    (i : LevelSetting g s x.Q.cutoff.series.threshold) (p : Fin n → ℝ) : Op x.H :=
  finiteWord x w i p - boundedWord x.C.D w p

def actualReachedColumn {Y R : Type} [MeasurableSpace Y] {n g s : ℕ}
    {K : Set (Fin n → ℝ)} (w : List (BoundedLetter n))
    (i : RecordTrial Y g s x.Q.cutoff.series.threshold K) (u : Y → Idle x.H R) (y : Y) :
    Idle x.H R :=
  amplify R (actualRegisteredError x w (i.choice.index y) (i.dates y)) (u y)

/-- Borel measurability of the actual embedded comparison on square-integrable
representatives that are strongly measurable. -/
def Measured : Prop :=
  ∀ (Y R : Type) [MeasurableSpace Y] [Countable R] (μ : Measure Y)
    (n g s : ℕ) (K : Set (Fin n → ℝ)) (w : List (BoundedLetter n))
    (i : RecordTrial Y g s x.Q.cutoff.series.threshold K) (u : Y → Idle x.H R),
    MemLp u 2 μ → StronglyMeasurable u → StronglyMeasurable (actualReachedColumn x w i u)

variable {Y R : Type} [MeasurableSpace Y] {μ : Measure Y} {n g s : ℕ}
    {K : Set (Fin n → ℝ)} (w : List (BoundedLetter n))
    {u v : Y → Idle x.H R}

set_option maxHeartbeats 800000 in
private theorem actualRecordLimit (h : FullFit x.Q.cutoff x.C x.Q.embed) (hK : IsCompact K)
    {ι : Type} {l : Filter ι} (i : ι → RecordTrial Y g s x.Q.cutoff.series.threshold K)
    (hi : Tendsto (fun a => min (i a).counts.g (i a).counts.s) l atTop)
    (u : Y → Idle x.H R) (y : Y) :
    Tendsto (fun a => actualReachedColumn x w (i a) u y) l (𝓝 0) := by
  have ht : Tendsto (fun a => (i a).choice.index y) l (levelGrid g s x.Q.cutoff.series.threshold).tail :=
    tendsto_comap_iff.mpr hi
  have hp := (allLevelsOfFit h g s).simultaneous.2.2.1.products
  have hc := registeredWord hp w hK (z := fun _ => u y) continuousOn_const
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (Metric.tendstoUniformlyOn_iff.mp hc ε hε)] with a ha
  rw [dist_comm]
  exact ha _ ((i a).withinBox y)

set_option maxHeartbeats 800000 in
private theorem actualRecordBound {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (H : Hilbert) (D : Dynamics H c.hbar) p, ‖boundedWord D w p‖ ≤ M)
    (i : RecordTrial Y g s x.Q.cutoff.series.threshold K) (u : Y → Idle x.H R) (y : Y) :
    ‖actualReachedColumn x w i u y‖ ≤ 2 * ‖(M • u) y‖ := by
  let T := actualRegisteredError x w (i.choice.index y) (i.dates y)
  have ht : ‖T‖ ≤ M + M :=
    norm_sub_le_of_le ((includeBound _ _).trans (hb _ _ _)) (hb _ _ _)
  have hOp := (amplifyBound R T).trans ht
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM]
  exact ((amplify R T).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right hOp (norm_nonneg _)).trans_eq (by ring))

variable [Countable R]

theorem actualReachedColumn_aeStronglyMeasurable (b : Measured x)
    (i : RecordTrial Y g s x.Q.cutoff.series.threshold K) (hu : MemLp u 2 μ) :
    AEStronglyMeasurable (actualReachedColumn x w i u) μ := by
  have hm := hu.aestronglyMeasurable
  have hCol := b Y R μ n g s K w i hm.mk (hu.ae_eq hm.ae_eq_mk) hm.stronglyMeasurable_mk
  refine hCol.aestronglyMeasurable.congr ?_
  filter_upwards [hm.ae_eq_mk] with y hy
  simp only [actualReachedColumn, hy]

private theorem actualRecordRectangle (h : FullFit x.Q.cutoff x.C x.Q.embed) (b : Measured x)
    (hK : IsCompact K) (hu : MemLp u 2 μ) (g s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ i : RecordTrial Y g s x.Q.cutoff.series.threshold K, N ≤ i.counts.g → N ≤ i.counts.s →
      (∫ y, ‖actualReachedColumn x w i u y‖ ^ 2 ∂μ) < ε := by
  let T := RecordTrial Y g s x.Q.cutoff.series.threshold K
  let a (i : T) := min i.counts.g i.counts.s
  let l := comap a atTop
  obtain ⟨M, hM, hb⟩ := wordBound c.hbar w
  have hm (i : T) : AEStronglyMeasurable (fun y => ‖actualReachedColumn x w i u y‖ ^ 2) μ :=
    (actualReachedColumn_aeStronglyMeasurable x w b i hu).norm.pow 2
  have ht := flagIntegral (l := l) (hu.const_smul M)
    (e := fun i : T => actualReachedColumn x w i u) (.of_forall hm)
    (.of_forall fun i => ae_of_all _ (actualRecordBound x w hM hb i u))
    (ae_of_all _ (actualRecordLimit x w h hK (fun i : T => i) tendsto_comap u))
  have hf := ht.eventually (gt_mem_nhds hε)
  rw [eventually_comap, eventually_atTop] at hf
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, fun i hg hs => hN _ (le_min hg hs) i rfl⟩

private theorem actualSquaredError_integrable (b : Measured x) (hu : MemLp u 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (H : Hilbert) (D : Dynamics H c.hbar) p, ‖boundedWord D w p‖ ≤ M)
    (i : RecordTrial Y g s x.Q.cutoff.series.threshold K) :
    Integrable (fun y => ‖actualReachedColumn x w i u y‖ ^ 2) μ := by
  have hm := actualReachedColumn_aeStronglyMeasurable x w b i hu
  apply (memLp_two_iff_integrable_sq_norm hm).mp
  exact (hu.const_smul M).of_le_mul (c := 2) hm (ae_of_all _ (actualRecordBound x w hM hb i u))

private theorem actualSquaredError_change (b : Measured x) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (H : Hilbert) (D : Dynamics H c.hbar) p, ‖boundedWord D w p‖ ≤ M)
    (i : RecordTrial Y g s x.Q.cutoff.series.threshold K) :
    (∫ y, ‖actualReachedColumn x w i v y‖ ^ 2 ∂μ) ≤
      2 * (∫ y, ‖actualReachedColumn x w i u y‖ ^ 2 ∂μ) +
        8 * M ^ 2 * (∫ y, ‖v y - u y‖ ^ 2 ∂μ) := by
  have hOld := actualSquaredError_integrable x w b hu hM hb i
  have hNew := actualSquaredError_integrable x w b hv hM hb i
  have hDiff : Integrable (fun y => ‖v y - u y‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hv.sub hu).aestronglyMeasurable).mp (hv.sub hu)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    (hOld.const_mul 2) (hDiff.const_mul (8 * M ^ 2))]
  refine integral_mono hNew ((hOld.const_mul 2).add (hDiff.const_mul _)) (fun y => ?_)
  have hBound := actualRecordBound x w hM hb i (v - u) y
  change ‖actualReachedColumn x w i (v - u) y‖ ≤ 2 * ‖(M • (v - u)) y‖ at hBound
  rw [Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg hM] at hBound
  have hSub : actualReachedColumn x w i v y - actualReachedColumn x w i u y =
      actualReachedColumn x w i (v - u) y := by
    unfold actualReachedColumn
    rw [Pi.sub_apply, map_sub]
  rw [← hSub] at hBound
  have hSum := (norm_le_norm_sub_add (actualReachedColumn x w i v y)
    (actualReachedColumn x w i u y)).trans (add_le_add_left hBound _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hSum 2).trans ?_
  nlinarith only [sq_nonneg (2 * (M * ‖v y - u y‖) - ‖actualReachedColumn x w i u y‖)]

private theorem actualMovingColumn (h : FullFit x.Q.cutoff x.C x.Q.embed) (b : Measured x) (hK : IsCompact K)
    (hu : MemLp u 2 μ) (g s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ i : RecordTrial Y g s x.Q.cutoff.series.threshold K,
      N ≤ i.counts.g → N ≤ i.counts.s → ∀ v : Y → Idle x.H R, MemLp v 2 μ →
      (∫ y, ‖v y - u y‖ ^ 2 ∂μ) < δ →
      Integrable (fun y => ‖actualReachedColumn x w i v y‖ ^ 2) μ ∧
      (∫ y, ‖actualReachedColumn x w i v y‖ ^ 2 ∂μ) < ε := by
  obtain ⟨M, hM, hb⟩ := wordBound c.hbar w
  have hPos : 0 < 8 * M ^ 2 + 1 := by positivity
  obtain ⟨N, hN⟩ := actualRecordRectangle x w h b hK hu g s (show 0 < ε / 4 by positivity)
  refine ⟨ε / 2 / (8 * M ^ 2 + 1), by positivity, N, fun i hg hs v hv hd => ?_⟩
  refine ⟨actualSquaredError_integrable x w b hv hM hb i,
    (actualSquaredError_change x w b hu hv hM hb i).trans_lt ?_⟩
  have hDiff : 0 ≤ ∫ y, ‖v y - u y‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  linarith only [hDiff, hN i hg hs, (lt_div_iff₀ hPos).mp hd]

/-- The two independent count floors and the squared L² tolerance are chosen
before the mask, the record-dependent trials and the perturbed columns. -/
def Rectangles : Prop :=
  ∀ (I Y R : Type) [Fintype I] [MeasurableSpace Y] [Countable R]
    (μ : Measure Y) (n : ℕ) (K : Set (Fin n → ℝ)), IsCompact K →
    ∀ (words : I → List (BoundedLetter n)) (gFloor sFloor : I → ℕ)
      (u : I → Y → Idle x.H R), (∀ j, MemLp (u j) 2 μ) → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ (mask : Finset I)
        (i : (j : mask) → RecordTrial Y (gFloor j.1) (sFloor j.1) x.Q.cutoff.series.threshold K)
        (v : mask → Y → Idle x.H R),
        (∀ j, N ≤ (i j).counts.g) → (∀ j, N ≤ (i j).counts.s) →
        (∀ j, MemLp (v j) 2 μ) → (∀ j, (∫ y, ‖v j y - u j.1 y‖ ^ 2 ∂μ) < δ) →
        (∀ j, Integrable (fun y => ‖actualReachedColumn x (words j.1) (i j) (v j) y‖ ^ 2) μ) ∧
          (∑ j : mask, ∫ y, ‖actualReachedColumn x (words j.1) (i j) (v j) y‖ ^ 2 ∂μ) < ε

set_option maxHeartbeats 800000 in
theorem movingMasks (h : FullFit x.Q.cutoff x.C x.Q.embed) (b : Measured x) : Rectangles x := by
  intro I Y R _ _ _ μ n K hK words gFloor sFloor u hu ε hε
  classical
  let budget := ε / ((Fintype.card I : ℝ) + 1)
  have hBudget : 0 < budget := by
    dsimp [budget]
    positivity
  have hSlot (j : I) := actualMovingColumn x (words j) h b hK (hu j) (gFloor j) (sFloor j) hBudget
  choose radii hRadii floors hFloors using hSlot
  have commonRadius (slots : Finset I) : ∃ δ : ℝ, 0 < δ ∧ ∀ j ∈ slots, δ ≤ radii j := by
    induction slots using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert j slots _ ih =>
      obtain ⟨r, hr, hRadius⟩ := ih
      refine ⟨min (radii j) r, lt_min (hRadii j) hr, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hRadius k hk)
  obtain ⟨δ, hδ, hRadius⟩ := commonRadius Finset.univ
  let N := Finset.univ.sup floors
  have hFloor (j : I) : floors j ≤ N := Finset.le_sup (f := floors) (Finset.mem_univ j)
  refine ⟨δ, hδ, N, fun mask i v hg hs hv hd => ?_⟩
  have hError (j : mask) :=
    hFloors j.1 (i j) ((hFloor j.1).trans (hg j)) ((hFloor j.1).trans (hs j))
      (v j) (hv j) ((hd j).trans_le (hRadius j.1 (Finset.mem_univ j.1)))
  refine ⟨fun j => (hError j).1, ?_⟩
  have hCard : (mask.card : ℝ) ≤ Fintype.card I := by
    exact_mod_cast mask.card_le_univ
  calc
    _ ≤ ∑ _j : mask, budget := Finset.sum_le_sum fun j _ => (hError j).2.le
    _ = mask.card * budget := by simp [nsmul_eq_mul]
    _ ≤ Fintype.card I * budget := mul_le_mul_of_nonneg_right hCard hBudget.le
    _ < ε := by
      have hDenom : 0 < (Fintype.card I : ℝ) + 1 := by positivity
      dsimp only [budget]
      rw [← mul_div_assoc, div_lt_iff₀ hDenom]
      nlinarith only [hε]


section Operated

variable {F H L : Hilbert} {S Z : Type}
    [MeasurableSpace S] [MeasurableSpace Z]
    [StandardBorelSpace S] [StandardBorelSpace Y] [StandardBorelSpace Z]

/-- Keep the physical idle index and the countable square index of a mixed
record output distinct. The latter is summed in a reading. -/
private def sectionAt (v : Idle H (ℕ × R)) (k : ℕ) : Idle H R :=
  ⟨fun r => v (k,r), memℓp_gen (by
    simpa using ((summable_prod_of_nonneg (f := fun p : ℕ × R => ‖v p‖ ^ 2)
      (fun _ => sq_nonneg _)).mp (idleSquare v).summable).1 k)⟩

private def sections (v : Idle H (ℕ × R)) : Idle (joint H R) ℕ :=
  ⟨sectionAt v, memℓp_gen (by
    have hs := ((summable_prod_of_nonneg (f := fun p : ℕ × R => ‖v p‖ ^ 2)
      (fun _ => sq_nonneg _)).mp (idleSquare v).summable).2
    have he (k : ℕ) : (∑' r, ‖v (k,r)‖ ^ 2) = ‖sectionAt v k‖ ^ 2 :=
      (idleSquare (sectionAt v k)).tsum_eq
    simpa [he] using hs)⟩

private theorem sections_norm (v : Idle H (ℕ × R)) : ‖sections v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (idleSquare (sections v)).tsum_eq, ← (idleSquare v).tsum_eq,
    (idleSquare v).summable.tsum_prod]
  exact tsum_congr fun k => (idleSquare (sectionAt v k)).tsum_eq.symm

private theorem sections_sub (v u : Idle H (ℕ × R)) :
    sections v - sections u = sections (v - u) :=
  lp.ext (funext fun _ => lp.ext (funext fun _ => rfl))

def squareReading (v : Idle H (ℕ × R)) (B : Op (joint H R)) : ℂ :=
  ⟪sections v, amplify ℕ B (sections v)⟫_ℂ

/-- All measurable events are tested against the amplified actual instrument.
The common reference measure can dominate different prefix laws. The columns
include their mass against this measure. -/
def Reaches (P : Instrument F H S Y) (s : S) (ρ : State (joint F R))
    (μ : Measure Y) (v : Y → Idle H (ℕ × R)) : Prop :=
  ∀ B : Op (joint H R), Integrable (fun y => squareReading (v y) B) μ ∧
    ∀ E, MeasurableSet E →
      ρ.read (((extendInstrument R P).event s E).pull B) =
        ∫ y in E, squareReading (v y) B ∂μ

theorem reachedMass {P : Instrument F H S Y} {s : S} {ρ : State (joint F R)}
    {v : Y → Idle H (ℕ × R)} (hp : Reaches P s ρ μ v) (E : Set Y) (hE : MeasurableSet E) :
    ((extendInstrument R P).event s E).probability ρ = ∫ y in E, ‖v y‖ ^ 2 ∂μ := by
  have hr (y : Y) : squareReading (v y) (1 : Op (joint H R)) = (‖v y‖ ^ 2 : ℝ) := by
    unfold squareReading
    rw [show amplify ℕ (1 : Op (joint H R)) (sections (v y)) = sections (v y) from
      lp.ext (funext fun _ => rfl), inner_self_eq_norm_sq_to_K, sections_norm, Complex.ofReal_pow]
    rfl
  unfold Operation.probability
  rw [(hp 1).2 E hE, integral_congr_ae (ae_of_all _ hr), integral_complex_ofReal]
  rfl

def suffixReading (J : Instrument H L (S × Y) Z) (s : S)
    (D : Set (Y × Z)) (B : Op (joint L R)) (q : Y → Idle H (ℕ × R)) (y : Y) : ℂ :=
  squareReading (q y) (((extendInstrument R J).event (s,y) (Prod.mk y ⁻¹' D)).pull B)

/-- Event readings of the whole instrument use the same stored setting and
the complete earlier record to select the true remaining instrument. -/
def ThroughSuffix (J : Instrument H L (S × Y) Z) (V : Set (Y × Z) → Operation F L)
    (s : S) (ρ : State (joint F R)) (μ : Measure Y) (q : Y → Idle H (ℕ × R)) : Prop :=
  ∀ D, MeasurableSet D → ∀ B,
    Integrable (suffixReading J s D B q) μ ∧
      ρ.read ((extendOp R (V D)).pull B) = ∫ y, suffixReading J s D B q y ∂μ

private theorem squareReading_gap {B : Op (joint H R)} (hB : ‖B‖ ≤ 1)
    (v u : Idle H (ℕ × R)) :
    ‖squareReading v B - squareReading u B‖ ≤ (‖v‖ + ‖u‖) * ‖v - u‖ := by
  have h := diagonalGap ((amplifyBound ℕ B).trans hB) (sections v) (sections u)
  rwa [sections_norm, sections_norm, sections_sub, sections_norm] at h

/-- At the selected cut, one word is changed on the actual reached input.
Both continuations apply the true suffix to their own output. -/
structure OperatedWord {n g s : ℕ} {K : Set (Fin n → ℝ)}
    (w : List (BoundedLetter n)) (trial : RecordTrial Y g s x.Q.cutoff.series.threshold K)
    (setting : S) (input : State (joint F R)) (μ : Measure Y)
    (v : Y → Idle x.H (ℕ × R)) where
  finiteOutput : Y → Idle x.H (ℕ × R)
  continuumOutput : Y → Idle x.H (ℕ × R)
  finite_word : ∀ᵐ y ∂μ, finiteOutput y =
    amplify (ℕ × R) (finiteWord x w (trial.choice.index y) (trial.dates y)) (v y)
  continuum_word : ∀ᵐ y ∂μ, continuumOutput y =
    amplify (ℕ × R) (boundedWord x.C.D w (trial.dates y)) (v y)
  trueSuffix : Instrument x.H L (S × Y) Z
  operated : Set (Y × Z) → Operation F L
  compared : Set (Y × Z) → Operation F L
  operated_run : ThroughSuffix trueSuffix operated setting input μ finiteOutput
  compared_run : ThroughSuffix trueSuffix compared setting input μ continuumOutput

namespace OperatedWord

variable {x} {n g s : ℕ} {K : Set (Fin n → ℝ)} {w : List (BoundedLetter n)}
    {trial : RecordTrial Y g s x.Q.cutoff.series.threshold K}
    {setting : S} {input : State (joint F R)} {v : Y → Idle x.H (ℕ × R)}

theorem reachedDifference (W : OperatedWord (Z := Z) (L := L) x w trial setting input μ v) :
    ∀ᵐ y ∂μ, W.finiteOutput y - W.continuumOutput y = actualReachedColumn x w trial v y := by
  filter_upwards [W.finite_word, W.continuum_word] with y hf hc
  rw [hf, hc]
  exact lp.ext (funext fun _ => rfl)

theorem suffixGap (W : OperatedWord (Z := Z) (L := L) x w trial setting input μ v)
    (D : Set (Y × Z)) {B : Op (joint L R)} (hB : ‖B‖ ≤ 1) :
    ∀ᵐ y ∂μ,
      ‖suffixReading W.trueSuffix setting D B W.finiteOutput y -
        suffixReading W.trueSuffix setting D B W.continuumOutput y‖ ≤
      (‖W.finiteOutput y‖ + ‖W.continuumOutput y‖) * ‖actualReachedColumn x w trial v y‖ := by
  filter_upwards [W.reachedDifference] with y hy
  unfold suffixReading
  rw [← hy]
  exact squareReading_gap ((pullNorm _ B).trans hB) _ _

/-- The two readings use the same actual suffix event, including events
supported on missed or refused earlier records. -/
theorem eventGap (W : OperatedWord (Z := Z) (L := L) x w trial setting input μ v)
    {P : Instrument F x.H S Y} (hp : Reaches P setting input μ v) (hv : MemLp v 2 μ)
    (b : Measured x) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ (G : Hilbert) (A : Dynamics G c.hbar) p, ‖boundedWord A w p‖ ≤ M)
    (D : Set (Y × Z)) (hD : MeasurableSet D) {B : Op (joint L R)} (hB : ‖B‖ ≤ 1) :
    ‖input.read ((extendOp R (W.operated D)).pull B) -
      input.read ((extendOp R (W.compared D)).pull B)‖ ≤
      2 * M * Real.sqrt (∫ y, ‖actualReachedColumn x w trial v y‖ ^ 2 ∂μ) := by
  let e := actualReachedColumn x w trial v
  have he : MemLp e 2 μ :=
    (memLp_two_iff_integrable_sq_norm
      (actualReachedColumn_aeStronglyMeasurable x w b trial hv)).mpr
      (actualSquaredError_integrable x w b hv hM bound trial)
  have hMass := reachedMass hp Set.univ MeasurableSet.univ
  rw [Operation.probability, (extendInstrument R P).total, readOne (H := joint F R)] at hMass
  have hv1 : (∫ y, ‖v y‖ ^ 2 ∂μ) = 1 := by
    simpa only [setIntegral_univ, Complex.one_re] using hMass.symm
  obtain ⟨ha, hra⟩ := W.operated_run D hD B
  obtain ⟨hc, hrc⟩ := W.compared_run D hD B
  have hMajor := (hv.norm.integrable_mul he.norm).const_mul (2 * M)
  have hPoint : ∀ᵐ y ∂μ,
      ‖suffixReading W.trueSuffix setting D B W.finiteOutput y -
        suffixReading W.trueSuffix setting D B W.continuumOutput y‖ ≤
      2 * M * (‖v y‖ * ‖e y‖) := by
    filter_upwards [W.suffixGap D hB, W.finite_word, W.continuum_word] with y hy hf hc
    have amp (T : Op x.H) (hT : ‖T‖ ≤ M) : ‖amplify (ℕ × R) T (v y)‖ ≤ M * ‖v y‖ :=
      ((amplify (ℕ × R) T).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((amplifyBound _ T).trans hT) (norm_nonneg _))
    have hf' := amp (finiteWord x w (trial.choice.index y) (trial.dates y))
      ((includeBound _ _).trans (bound _ _ _))
    have hc' := amp (boundedWord x.C.D w (trial.dates y)) (bound _ _ _)
    rw [hf, hc] at hy
    refine hy.trans ((mul_le_mul_of_nonneg_right (add_le_add hf' hc') (norm_nonneg _)).trans_eq ?_)
    change (M * ‖v y‖ + M * ‖v y‖) * ‖e y‖ = _
    ring
  rw [hra, hrc, ← integral_sub ha hc]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (ha.sub hc).norm hMajor hPoint).trans ?_)
  rw [integral_const_mul]
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun y => norm_nonneg (v y)) (ae_of_all μ fun y => norm_nonneg (e y))
    (hTwo.symm ▸ hv.norm) (hTwo.symm ▸ he.norm)
  have hCS' : (∫ y, ‖v y‖ * ‖e y‖ ∂μ) ≤ Real.sqrt (∫ y, ‖e y‖ ^ 2 ∂μ) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two, hv1, Real.one_rpow, one_mul] using hCS
  exact mul_le_mul_of_nonneg_left hCS' (by positivity)

end OperatedWord

/-- The apparatus and both reached prefixes are chosen for the whole finite
design before any mask. There is one record space, input and stored setting.
The reserved stock and its grant and charge rules supply the instruments. -/
structure FixedDesign (I : Type) [Fintype I] (n : ℕ) (K : Set (Fin n → ℝ)) where
  setting : S
  input : State (joint F R)
  recordMeasure : Measure Y
  word : I → List (BoundedLetter n)
  gFloor : I → ℕ
  sFloor : I → ℕ
  continuumPrefix : I → Instrument F x.H S Y
  finitePrefix : Counts → I → Instrument F x.H S Y
  continuumReached : I → Y → Idle x.H (ℕ × R)
  finiteReached : Counts → I → Y → Idle x.H (ℕ × R)
  continuum_lp : ∀ j, MemLp (continuumReached j) 2 recordMeasure
  finite_lp : ∀ a j, MemLp (finiteReached a j) 2 recordMeasure
  continuum_reaches : ∀ j, Reaches (continuumPrefix j) setting input recordMeasure (continuumReached j)
  finite_reaches : ∀ a j, Reaches (finitePrefix a j) setting input recordMeasure (finiteReached a j)
  trial : (a : Counts) → (j : I) → RecordTrial Y (gFloor j) (sFloor j) x.Q.cutoff.series.threshold K
  trial_counts : ∀ a j, (trial a j).counts = a
  step : ∀ a j, OperatedWord (Z := Z) (L := L) x (word j) (trial a j)
    setting input recordMeasure (finiteReached a j)
  whole : Counts → Instrument F L S (Y × Z)
  recordOrder : I → (Y × Z) ≃ᵐ (Y × Z)
  tested : I → Set (Y × Z)
  tested_measurable : ∀ j, MeasurableSet (tested j)
  whole_run : ∀ a j D, MeasurableSet D →
    (step a j).operated (recordOrder j ⁻¹' D) = (whole a).event setting (D ∩ tested j)
  whole_prefix : ∀ a j E, MeasurableSet E →
    ((whole a).event setting ((recordOrder j).symm ⁻¹' (Prod.fst ⁻¹' E))).pull 1 =
      ((finitePrefix a j).event setting E).pull 1
  reached_limit : ∀ δ : ℝ, 0 < δ → ∃ Ng Ns : ℕ, ∀ a : Counts, Ng ≤ a.g → Ns ≤ a.s →
    ∀ j, (∫ y, ‖finiteReached a j y - continuumReached j y‖ ^ 2 ∂recordMeasure) < δ

variable {x} {I : Type} [Fintype I] {K : Set (Fin n → ℝ)}

theorem FixedDesign.reachedMasks (W : FixedDesign (F := F) (L := L) (S := S) (Y := Y)
    (Z := Z) (R := R) x I n K) (h : FullFit x.Q.cutoff x.C x.Q.embed) (b : Measured x)
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ng Ns : ℕ, ∀ a : Counts, Ng ≤ a.g → Ns ≤ a.s → ∀ mask : Finset I,
      (∀ j : mask, Integrable (fun y =>
        ‖(W.step a j.1).finiteOutput y - (W.step a j.1).continuumOutput y‖ ^ 2) W.recordMeasure) ∧
      (∑ j : mask, ∫ y, ‖(W.step a j.1).finiteOutput y - (W.step a j.1).continuumOutput y‖ ^ 2
        ∂W.recordMeasure) < ε := by
  obtain ⟨δ, hδ, N, hN⟩ := movingMasks x h b I Y (ℕ × R) W.recordMeasure n K hK
    W.word W.gFloor W.sFloor W.continuumReached W.continuum_lp ε hε
  obtain ⟨Ng, Ns, hm⟩ := W.reached_limit δ hδ
  refine ⟨max N Ng, max N Ns, fun a hg hs mask => ?_⟩
  have hi := hN mask (fun j => W.trial a j.1) (fun j => W.finiteReached a j.1)
    (fun j => by rw [W.trial_counts]; exact (le_max_left _ _).trans hg)
    (fun j => by rw [W.trial_counts]; exact (le_max_left _ _).trans hs)
    (fun j => W.finite_lp a j.1)
    (fun j => hm a ((le_max_right _ _).trans hg) ((le_max_right _ _).trans hs) j.1)
  have he (j : mask) : (fun y => ‖(W.step a j.1).finiteOutput y -
      (W.step a j.1).continuumOutput y‖ ^ 2) =ᵐ[W.recordMeasure]
      fun y => ‖actualReachedColumn x (W.word j.1) (W.trial a j.1) (W.finiteReached a j.1) y‖ ^ 2 :=
    (W.step a j.1).reachedDifference.mono (fun _ hy => congrArg (fun v => ‖v‖ ^ 2) hy)
  exact ⟨fun j => (hi.1 j).congr (he j).symm,
    (Finset.sum_congr rfl fun j _ => integral_congr_ae (he j)).trans_lt hi.2⟩

/-- The actual side of a bounded test is a restriction of the common whole
instrument. Its complementary outcomes remain in that same instrument. -/
theorem FixedDesign.wholeReading (W : FixedDesign (F := F) (L := L) (S := S) (Y := Y)
    (Z := Z) (R := R) x I n K) (b : Measured x) (a : Counts) (j : I)
    {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ (G : Hilbert) (A : Dynamics G c.hbar) p, ‖boundedWord A (W.word j) p‖ ≤ M)
    (D : Set (Y × Z)) (hD : MeasurableSet D) {B : Op (joint L R)} (hB : ‖B‖ ≤ 1) :
    ‖W.input.read (((extendInstrument R (W.whole a)).event W.setting (D ∩ W.tested j)).pull B) -
      W.input.read ((extendOp R ((W.step a j).compared (W.recordOrder j ⁻¹' D))).pull B)‖ ≤
      2 * M * Real.sqrt (∫ y, ‖actualReachedColumn x (W.word j) (W.trial a j)
        (W.finiteReached a j) y‖ ^ 2 ∂W.recordMeasure) := by
  have h := (W.step a j).eventGap (W.finite_reaches a j) (W.finite_lp a j) b hM bound _
    ((W.recordOrder j).measurable hD) hB
  rw [W.whole_run a j D hD] at h
  exact h

/-- One rectangle works for every retained slot, suffix event and joint
unit-ball reading on this fixed design. -/
theorem FixedDesign.suffixMasks (W : FixedDesign (F := F) (L := L) (S := S) (Y := Y)
    (Z := Z) (R := R) x I n K) (h : FullFit x.Q.cutoff x.C x.Q.embed) (b : Measured x)
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ng Ns : ℕ, ∀ a : Counts, Ng ≤ a.g → Ns ≤ a.s → ∀ (mask : Finset I) (j : mask)
      (D : Set (Y × Z)), MeasurableSet D → ∀ B : Op (joint L R), ‖B‖ ≤ 1 →
        ‖W.input.read (((extendInstrument R (W.whole a)).event W.setting (D ∩ W.tested j.1)).pull B) -
          W.input.read ((extendOp R ((W.step a j.1).compared (W.recordOrder j.1 ⁻¹' D))).pull B)‖ < ε := by
  classical
  choose M hM bound using fun j => wordBound c.hbar (W.word j)
  let C := 1 + ∑ j, M j
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => hM j)
  let η := ε / (2 * C)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨Ng, Ns, hr⟩ := W.reachedMasks h b hK (ε := η ^ 2) (by positivity)
  refine ⟨Ng, Ns, fun a hg hs mask j D hD B hB => ?_⟩
  have hj : (∫ y, ‖(W.step a j.1).finiteOutput y - (W.step a j.1).continuumOutput y‖ ^ 2
      ∂W.recordMeasure) < η ^ 2 :=
    (Finset.single_le_sum (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_univ j)).trans_lt (hr a hg hs mask).2
  have he := (W.step a j.1).reachedDifference.mono (fun _ hy => congrArg (fun v => ‖v‖ ^ 2) hy)
  rw [integral_congr_ae he] at hj
  have hsqrt := Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) hj
  rw [Real.sqrt_sq hη.le] at hsqrt
  have hb : M j.1 ≤ C :=
    (Finset.single_le_sum (fun k _ => hM k) (Finset.mem_univ j.1)).trans
      (by dsimp [C]; linarith)
  refine (W.wholeReading b a j.1 (hM j.1) (bound j.1) D hD hB).trans_lt ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
    (Real.sqrt_nonneg _)).trans_lt ?_
  exact (lt_div_iff₀' (show 0 < 2 * C by positivity)).mp hsqrt

end Operated

end QG.Canonical.RecordMasks
