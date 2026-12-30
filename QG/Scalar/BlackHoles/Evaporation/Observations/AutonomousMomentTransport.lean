import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
import QG.Scalar.BlackHoles.Records.Histories.ThermalCharacteristic
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Conditional moments on the autonomous word walk of Volume V, `sp:V:walk-drift`. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical BigOperators Topology ENNReal NNReal
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Mesh Gates spacing dimension transition index)
open QG.Scalar.Microscopic

namespace QG.Scalar.Evaporation.AutonomousMomentTransport

open TerminalWalkScore
open private dimension_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private stationary_positiveWords_finite pathWeight_ofReal_total pathWeight_summable
  transition_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {F : Barrier}

local instance wordPathMeasurableSpace (n : ℕ) : MeasurableSpace (WordPath n) := ⊤

/-- The geometry under which the installed stationary bands are invariant
under a positive transition. -/
structure StationaryDomain (d : Mesh s) : Prop where
  spacing_pos : 0 < spacing s
  radius_nonneg : 0 ≤ s.2.1
  separated : d.C * Real.sqrt (QG.ScalarModel.BH.IdleLaw.length₂ s) < d.x₀ * s.2.1

private theorem step_mem (H : StationaryDomain d) (g : Gates F d) {m : ℕ} {a : IdleLaw.Word}
    (hm : m ∈ stationaryUsed d) (ha : 0 < transition g m a) :
    m - index a ∈ stationaryUsed d :=
  stationaryUsed_step H.spacing_pos H.radius_nonneg H.separated hm ha

/-- The initial segment of the original emitted word sequence. -/
def wordPrefix {n j : ℕ} (h : j ≤ n) (w : WordPath n) : WordPath j :=
  fun a => w (Fin.castLE h a)

private theorem prefix_cons {n j : ℕ} (h : j ≤ n) (a : IdleLaw.Word) (w : WordPath n) :
    wordPrefix (Nat.succ_le_succ h) (Fin.cons a w) = Fin.cons a (wordPrefix h w) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [wordPrefix]
  · change (Fin.cons a w : WordPath (n + 1)) (Fin.castLE h k).succ =
      (Fin.cons a (wordPrefix h w) : WordPath (j + 1)) k.succ
    simp [wordPrefix]

/-- The coordinate filtration in calendar order on the completed cuts. -/
def prefixFiltration (n : ℕ) : Filtration (Fin (n + 1)) (⊤ : MeasurableSpace (WordPath n)) where
  seq j := (⊤ : MeasurableSpace (WordPath j.val)).comap (wordPrefix (Nat.le_of_lt_succ j.isLt))
  le' _ := le_top
  mono' := by
    intro j k hjk
    have he : wordPrefix (Nat.le_of_lt_succ j.isLt) =
        wordPrefix (show j.val ≤ k.val from hjk) ∘ wordPrefix (Nat.le_of_lt_succ k.isLt) := by
      funext w a
      rfl
    change (⊤ : MeasurableSpace (WordPath j.val)).comap (wordPrefix (Nat.le_of_lt_succ j.isLt)) ≤ _
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top

/-- The left endpoint level at contact `j`. -/
def levelAt {n j : ℕ} (m : ℕ) (hj : j ≤ n) (w : WordPath n) : ℕ :=
  terminalLevel j m (wordPrefix hj w)

private def words (g : Gates F d) (m : ℕ) : Finset IdleLaw.Word :=
  if hm : m ∈ stationaryUsed d then (stationary_positiveWords_finite g hm).toFinset else ∅

private theorem mem_words (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d) (a : IdleLaw.Word) :
    a ∈ words g m ↔ 0 < transition g m a := by simp [words, hm]

private def paths (H : StationaryDomain d) (g : Gates F d) (n m : ℕ) : Finset (WordPath n) :=
  if hm : m ∈ stationaryUsed d then stationaryPaths g H.spacing_pos H.radius_nonneg H.separated n m hm
  else ∅

private theorem mem_paths (H : StationaryDomain d) (g : Gates F d) {n m : ℕ}
    (hm : m ∈ stationaryUsed d) (w : WordPath n) :
    w ∈ paths H g n m ↔ 0 < pathWeight g n m w := by
  rw [paths, dite_eq_left hm, mem_stationaryPaths]

private theorem sum_paths_one (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) : ∑ w ∈ paths H g n m, pathWeight g n m w = 1 := by
  have h := congrArg ENNReal.toReal (pathWeight_ofReal_total g n m)
  rw [← ENNReal.ofReal_tsum_of_nonneg (pathWeight_nonneg g n m) (pathWeight_summable g n m)] at h
  have ht : ∑' w, pathWeight g n m w = ∑ w ∈ paths H g n m, pathWeight g n m w :=
    tsum_eq_sum (fun w hw => le_antisymm (le_of_not_gt (fun h => hw ((mem_paths H g hm w).2 h)))
      (pathWeight_nonneg g n m w))
  rwa [ENNReal.toReal_ofReal (tsum_nonneg (pathWeight_nonneg g n m)), ENNReal.toReal_one, ht] at h

private theorem sum_words_one (g : Gates F d) {m : ℕ} (hm : m ∈ stationaryUsed d) :
    ∑ a ∈ words g m, transition g m a = 1 := by
  rw [← (transition_hasSum_one g m (dimension_pos d m)).tsum_eq]
  exact (tsum_eq_sum (fun a ha => le_antisymm (le_of_not_gt (fun h => ha ((mem_words g hm a).2 h)))
    (transition_nonneg g m a))).symm

section Expectation

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Exact expectation under the original transition product on its positive
stationary support. -/
def expectation (H : StationaryDomain d) (g : Gates F d) (n m : ℕ) (f : WordPath n → E) : E :=
  ∑ w ∈ paths H g n m, pathWeight g n m w • f w

/-- The transition average at the actual source level. -/
def transitionMean (g : Gates F d) (m : ℕ) (f : IdleLaw.Word → E) : E :=
  ∑ a ∈ words g m, transition g m a • f a

private theorem expectation_const (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) (v : E) :
    expectation H g n m (fun _ => v) = v := by
  rw [expectation, ← Finset.sum_smul, sum_paths_one H g n m hm, one_smul]

private theorem transitionMean_const (g : Gates F d) (m : ℕ)
    (hm : m ∈ stationaryUsed d) (v : E) :
    transitionMean g m (fun _ => v) = v := by
  rw [transitionMean, ← Finset.sum_smul, sum_words_one g hm, one_smul]

private theorem expectation_cons (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) (f : WordPath (n + 1) → E) :
    expectation H g (n + 1) m f =
      transitionMean g m (fun a => expectation H g n (m - index a) (fun w => f (Fin.cons a w))) := by
  let e : (IdleLaw.Word × WordPath n) ≃ WordPath (n + 1) := Fin.consEquiv fun _ => IdleLaw.Word
  let emb : ((a : IdleLaw.Word) × WordPath n) ↪ WordPath (n + 1) :=
    ⟨fun q => Fin.cons q.1 q.2, fun q r h => by
      have hh : e (q.1, q.2) = e (r.1, r.2) := h
      have hp := e.injective hh
      cases q
      cases r
      cases hp
      rfl⟩
  have he : paths H g (n + 1) m =
      ((words g m).sigma fun a => paths H g n (m - index a)).map emb := by
    ext w
    rw [mem_paths H g hm, Finset.mem_map]
    constructor
    · intro hw
      change 0 < transition g m (w 0) * pathWeight g n (m-index (w 0)) (Fin.tail w) at hw
      have ha := pos_of_mul_pos_left hw (pathWeight_nonneg g n _ _)
      have ht := pos_of_mul_pos_right hw (transition_nonneg g m _)
      exact ⟨⟨w 0, Fin.tail w⟩, Finset.mem_sigma.mpr
        ⟨(mem_words g hm _).2 ha, (mem_paths H g (step_mem H g hm ha) _).2 ht⟩,
        Fin.cons_self_tail w⟩
    · rintro ⟨⟨a, w'⟩, hw, rfl⟩
      obtain ⟨ha, ht⟩ := Finset.mem_sigma.mp hw
      have ha' := (mem_words g hm a).1 ha
      have ht' := (mem_paths H g (step_mem H g hm ha') w').1 ht
      change 0 < pathWeight g (n + 1) m (Fin.cons a w')
      simpa only [pathWeight, Fin.cons_zero, Fin.tail_cons] using mul_pos ha' ht'
  rw [expectation, he, Finset.sum_map, Finset.sum_sigma]
  unfold transitionMean
  apply Finset.sum_congr rfl
  intro a _
  change _ = transition g m a •
    (∑ w ∈ paths H g n (m - index a), pathWeight g n (m - index a) w • f (Fin.cons a w))
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change pathWeight g (n + 1) m (Fin.cons a w) • f (Fin.cons a w) = _
  rw [pathWeight, Fin.cons_zero, Fin.tail_cons, mul_smul]

/-- A prefix test times any function of the next word can be integrated
by averaging that word at the installed source level. -/
theorem expectation_condition_next (H : StationaryDomain d) (g : Gates F d) {n j m : ℕ}
    (hm : m ∈ stationaryUsed d) (hj : j < n) (f : WordPath j → IdleLaw.Word → E) :
    expectation H g n m (fun w => f (wordPrefix hj.le w) (w ⟨j, hj⟩)) =
      expectation H g n m (fun w =>
        transitionMean g (levelAt m hj.le w) (f (wordPrefix hj.le w))) := by
  induction j generalizing n m with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    let p : WordPath 0 := Fin.elim0
    have hp (w : WordPath (n + 1)) : wordPrefix hj.le w = p := by funext i; exact Fin.elim0 i
    simp only [hp]
    change expectation H g (n + 1) m (fun w => f p (w 0)) =
      expectation H g (n + 1) m (fun _ => transitionMean g m (f p))
    rw [expectation_const H g _ _ hm, expectation_cons H g _ _ hm]
    unfold transitionMean
    apply Finset.sum_congr rfl
    intro a ha
    have hf : (fun w : WordPath n => f p ((Fin.cons a w : WordPath (n + 1)) 0)) = fun _ => f p a := by
      funext w
      exact congrArg (f p) (@Fin.cons_zero n (fun _ => IdleLaw.Word) a w)
    change transition g m a • expectation H g n (m - index a)
      (fun w => f p ((Fin.cons a w : WordPath (n + 1)) 0)) = _
    rw [hf, expectation_const H g n _ (step_mem H g hm ((mem_words g hm a).1 ha))]
  | succ j ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hj' : j < n := Nat.lt_of_succ_lt_succ hj
    rw [expectation_cons H g n m hm, expectation_cons H g n m hm]
    unfold transitionMean
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    have he : (⟨j + 1, hj⟩ : Fin (n + 1)) = (⟨j, hj'⟩ : Fin n).succ := rfl
    simpa only [levelAt, prefix_cons hj'.le, terminalLevel, Fin.cons_zero, Fin.tail_cons,
      he, Fin.cons_succ, transitionMean]
      using (ih (step_mem H g hm ((mem_words g hm a).1 ha)) hj' (fun p b => f (Fin.cons a p) b))

end Expectation


/-- The original PMF as a measure on the discrete emitted-word sequence. -/
def walkMeasure (g : Gates F d) (n m : ℕ) : Measure (WordPath n) :=
  (walkLaw g n m).toMeasure

instance walkMeasure_isProbabilityMeasure (g : Gates F d) (n m : ℕ) :
    IsProbabilityMeasure (walkMeasure g n m) := by unfold walkMeasure; infer_instance

private theorem walkMeasure_eq_sum (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) :
    walkMeasure g n m = ∑ w ∈ paths H g n m, ENNReal.ofReal (pathWeight g n m w) • Measure.dirac w := by
  ext S hS
  rw [walkMeasure, PMF.toMeasure_apply _ hS, Measure.finsetSum_apply]
  rw [tsum_eq_sum (s := paths H g n m)]
  · apply Finset.sum_congr rfl
    intro w _
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS]
    have hwalk : walkLaw g n m w = ENNReal.ofReal (pathWeight g n m w) := rfl
    by_cases hw : w ∈ S <;> simp [hw, hwalk]
  · intro w hw
    have hz : pathWeight g n m w = 0 :=
      le_antisymm (le_of_not_gt (fun h => hw ((mem_paths H g hm w).2 h))) (pathWeight_nonneg g n m w)
    have hwalk : walkLaw g n m w = 0 := by change ENNReal.ofReal (pathWeight g n m w) = 0; simp [hz]
    simp [hwalk]

private theorem walkMeasure_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : StationaryDomain d) (g : Gates F d) (n m : ℕ) (hm : m ∈ stationaryUsed d)
    (f : WordPath n → E) : Integrable f (walkMeasure g n m) := by
  rw [walkMeasure_eq_sum H g n m hm]
  exact integrable_finsetSum_measure.mpr fun w _ =>
    (integrable_dirac (by simp)).smul_measure (by simp)

theorem integral_walkMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (H : StationaryDomain d) (g : Gates F d) (n m : ℕ) (hm : m ∈ stationaryUsed d)
    (f : WordPath n → E) :
    (∫ w, f w ∂walkMeasure g n m) = expectation H g n m f := by
  let : MeasurableSingletonClass (WordPath n) := ⟨fun _ => trivial⟩
  rw [walkMeasure_eq_sum H g n m hm, expectation,
    integral_finsetSum_measure (fun w _ => (integrable_dirac (by simp)).smul_measure (by simp))]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (pathWeight_nonneg g n m w)]

/-- The exact conditional expectation of a next-word observable whose
parameters may depend on the whole emitted prefix. -/
theorem condExp_next (H : StationaryDomain d) (g : Gates F d) {n j m : ℕ}
    (hm : m ∈ stationaryUsed d) (hj : j < n) (f : WordPath j → IdleLaw.Word → ℝ) :
    (fun w => transitionMean g (levelAt m hj.le w) (f (wordPrefix hj.le w))) =ᵐ[walkMeasure g n m]
      (walkMeasure g n m)[(fun w => f (wordPrefix hj.le w) (w ⟨j, hj⟩)) | prefixFiltration n ⟨j, Nat.lt_succ_of_lt hj⟩] := by
  let P := wordPrefix hj.le
  let D (p : WordPath j) := transitionMean g (terminalLevel j m p) (f p)
  let Y (w : WordPath n) := f (P w) (w ⟨j, hj⟩)
  change (D ∘ P) =ᵐ[walkMeasure g n m] (walkMeasure g n m)[Y | (⊤ : MeasurableSpace (WordPath j)).comap P]
  have hmeas : @Measurable (WordPath n) ℝ ((⊤ : MeasurableSpace (WordPath j)).comap P) _ (D ∘ P) :=
    measurable_from_top.comp (comap_measurable P)
  refine ae_eq_condExp_of_forall_setIntegral_eq le_top (walkMeasure_integrable H g n m hm Y)
    (fun _ _ _ => (walkMeasure_integrable H g n m hm (D ∘ P)).integrableOn) ?_
    hmeas.stronglyMeasurable.aestronglyMeasurable
  intro S hS _
  obtain ⟨T, _, rfl⟩ := hS
  rw [← integral_indicator (show MeasurableSet (P ⁻¹' T) from trivial),
    ← integral_indicator (show MeasurableSet (P ⁻¹' T) from trivial),
    integral_walkMeasure H g n m hm, integral_walkMeasure H g n m hm]
  let f' (p : WordPath j) (a : IdleLaw.Word) := if p ∈ T then f p a else 0
  have he₁ : (P ⁻¹' T).indicator Y = (fun w => f' (P w) (w ⟨j, hj⟩)) := by
    funext w
    by_cases hw : P w ∈ T <;> simp [f', Y, hw]
  have he₂ : (P ⁻¹' T).indicator (D ∘ P) =
      (fun w => transitionMean g (levelAt m hj.le w) (f' (P w))) := by
    funext w
    by_cases hw : P w ∈ T <;> simp [f', D, hw, P, levelAt, transitionMean]
  rw [he₁, he₂]
  exact (expectation_condition_next H g hm hj f').symm

/-- Signed change of mass and surprisal in one positive autonomous contact.
The first coordinate is the negative of the emitted mass debit. -/
def increment (g : Gates F d) (m : ℕ) (a : IdleLaw.Word) (i : Fin 2) : ℝ :=
  if i = 0 then -(index a : ℝ) * spacing s else -Real.log (transition g m a)

theorem increment_mass_eq (g : Gates F d) {m : ℕ} {a : IdleLaw.Word} (ha : 0 < transition g m a) :
    increment g m a 0 = ((m - index a : ℕ) : ℝ) * spacing s - (m : ℝ) * spacing s := by
  rw [increment, ite_eq_left rfl, Nat.cast_sub (stationaryTransition_charge ha).1]
  ring

/-- The two conditional drift coordinates computed from the contact trace. -/
def drift (g : Gates F d) (m : ℕ) (i : Fin 2) : ℝ :=
  transitionMean g m (fun a => increment g m a i)

/-- The conditional covariance entries using the same transition law and
its own conditional mean. -/
def covariance (g : Gates F d) (m : ℕ) (i k : Fin 2) : ℝ :=
  transitionMean g m (fun a => (increment g m a i - drift g m i) * (increment g m a k - drift g m k))

theorem condExp_increment (H : StationaryDomain d) (g : Gates F d) {n j m : ℕ}
    (hm : m ∈ stationaryUsed d) (hj : j < n) (i : Fin 2) :
    (fun w => drift g (levelAt m hj.le w) i) =ᵐ[walkMeasure g n m]
      (walkMeasure g n m)[(fun w => increment g (levelAt m hj.le w) (w ⟨j, hj⟩) i) |
        prefixFiltration n ⟨j, Nat.lt_succ_of_lt hj⟩] :=
  condExp_next H g hm hj (fun p a => increment g (terminalLevel j m p) a i)

theorem condExp_covariance (H : StationaryDomain d) (g : Gates F d) {n j m : ℕ}
    (hm : m ∈ stationaryUsed d) (hj : j < n) (i k : Fin 2) :
    (fun w => covariance g (levelAt m hj.le w) i k) =ᵐ[walkMeasure g n m]
      (walkMeasure g n m)[(fun w =>
        (increment g (levelAt m hj.le w) (w ⟨j, hj⟩) i - drift g (levelAt m hj.le w) i) *
        (increment g (levelAt m hj.le w) (w ⟨j, hj⟩) k - drift g (levelAt m hj.le w) k)) |
        prefixFiltration n ⟨j, Nat.lt_succ_of_lt hj⟩] :=
  condExp_next H g hm hj (fun p a =>
    (increment g (terminalLevel j m p) a i - drift g (terminalLevel j m p) i) *
    (increment g (terminalLevel j m p) a k - drift g (terminalLevel j m p) k))


private theorem levelAt_stationary (H : StationaryDomain d) (g : Gates F d) {n m j : ℕ}
    (hm : m ∈ stationaryUsed d) (hj : j ≤ n) {w : WordPath n} (hw : 0 < pathWeight g n m w) :
    levelAt m hj w ∈ stationaryUsed d ∧ levelAt m hj w ≤ m := by
  induction j generalizing n m with
  | zero => exact ⟨hm, le_rfl⟩
  | succ j ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hj' : j ≤ n := Nat.le_of_succ_le_succ hj
    change 0 < transition g m (w 0) * pathWeight g n (m - index (w 0)) (Fin.tail w) at hw
    have ha := pos_of_mul_pos_left hw (pathWeight_nonneg g n _ _)
    have ht := pos_of_mul_pos_right hw (transition_nonneg g m _)
    have he : levelAt m hj w = levelAt (m - index (w 0)) hj' (Fin.tail w) := by
      conv_lhs => rw [← Fin.cons_self_tail w]
      simp only [levelAt, prefix_cons hj', terminalLevel, Fin.cons_zero, Fin.tail_cons]
    rw [he]
    exact ⟨(ih (step_mem H g hm ha) hj' ht).1,
      (ih (step_mem H g hm ha) hj' ht).2.trans (Nat.sub_le _ _)⟩

private def alphabet (g : Gates F d) (m : ℕ) : Finset IdleLaw.Word :=
  (Finset.range (m + 1)).biUnion (words g)

private theorem transitionMean_eq_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (g : Gates F d) {m l : ℕ} (hl : l ≤ m) (hm : l ∈ stationaryUsed d) (f : IdleLaw.Word → E) :
    transitionMean g l f = ∑ a : ↥(alphabet g m), transition g l a.val • f a.val := by
  rw [Finset.sum_coe_sort (alphabet g m) (fun a : IdleLaw.Word => transition g l a • f a)]
  unfold transitionMean
  refine Finset.sum_subset (fun a ha => Finset.mem_biUnion.mpr
    ⟨l, Finset.mem_range.mpr (Nat.lt_succ_of_le hl), ha⟩) ?_
  intro a _ ha
  have hz : transition g l a = 0 :=
    le_antisymm (le_of_not_gt (fun h => ha ((mem_words g hm a).2 h))) (transition_nonneg g l a)
  rw [hz, zero_smul]

private theorem expectation_eq_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (H : StationaryDomain d) (g : Gates F d) (n m : ℕ) (f : WordPath n → E) :
    expectation H g n m f = ∑ w : ↥(paths H g n m), pathWeight g n m w.val • f w.val := by
  exact (Finset.sum_coe_sort (paths H g n m) (fun w => pathWeight g n m w • f w)).symm

/-- The transported two-coordinate innovation in a deterministic dual row.
Scaling by the fluctuation radius can be included in the row. -/
def projectedInnovation (g : Gates F d) (row : Fin 2 → ℝ) (l : ℕ) (a : IdleLaw.Word) : ℝ :=
  let raw (b : IdleLaw.Word) := row 0 * increment g l b 0 + row 1 * increment g l b 1
  raw a - transitionMean g l raw

theorem projectedInnovation_eq (g : Gates F d) (row : Fin 2 → ℝ) (l : ℕ) (a : IdleLaw.Word) :
    projectedInnovation g row l a =
      row 0 * (increment g l a 0 - drift g l 0) + row 1 * (increment g l a 1 - drift g l 1) := by
  have hmean : transitionMean g l (fun b => row 0 * increment g l b 0 + row 1 * increment g l b 1) =
      row 0 * drift g l 0 + row 1 * drift g l 1 := by
    simp only [drift, transitionMean, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro b _ <;> ring
  rw [projectedInnovation, hmean]
  ring

/-- The conditional variance in the transported row is the quadratic
form of the same two-coordinate autonomous covariance. -/
theorem projectedInnovation_variance (g : Gates F d) (row : Fin 2 → ℝ) (l : ℕ) :
    transitionMean g l (fun a => projectedInnovation g row l a ^ 2) =
      row 0 ^ 2 * covariance g l 0 0 +
      row 0 * row 1 * (covariance g l 0 1 + covariance g l 1 0) +
      row 1 ^ 2 * covariance g l 1 1 := by
  simp only [projectedInnovation_eq, covariance, transitionMean, smul_eq_mul]
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem projectedInnovation_centered (g : Gates F d) (row : Fin 2 → ℝ) {l : ℕ}
    (hl : l ∈ stationaryUsed d) : transitionMean g l (projectedInnovation g row l) = 0 := by
  let raw (b : IdleLaw.Word) := row 0 * increment g l b 0 + row 1 * increment g l b 1
  change transitionMean g l (fun a => raw a - transitionMean g l raw) = 0
  unfold transitionMean
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sum_words_one g hl, one_mul, sub_self]

/-- The transported scalar martingale increment at one original contact. -/
def projectedIncrement (g : Gates F d) (row : ℕ → Fin 2 → ℝ) (n m j : ℕ) (w : WordPath n) : ℝ :=
  if hj : j < n then projectedInnovation g (row j) (levelAt m hj.le w) (w ⟨j, hj⟩)
  else 0

private theorem projectedIncrement_prefix (g : Gates F d) (row : ℕ → Fin 2 → ℝ) (m : ℕ)
    {n j i : ℕ} (hj : j ≤ n) (hi : i < j) (w : WordPath n) :
    projectedIncrement g row n m i w = projectedIncrement g row j m i (wordPrefix hj w) := by
  rw [projectedIncrement, dite_eq_left (hi.trans_le hj), projectedIncrement, dite_eq_left hi]
  rfl

private def sourceLevel {n : ℕ} (m j : ℕ) (w : WordPath n) : ℕ :=
  if hj : j < n then levelAt m hj.le w else m

/-- The integrated third-moment, conditional variance, and Gaussian
Taylor errors for the deterministic transported row. -/
def transportBudget (H : StationaryDomain d) (g : Gates F d) (row : ℕ → Fin 2 → ℝ)
    (n m : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ w ∈ paths H g n m, pathWeight g n m w *
    (let l := sourceLevel m j w
     let Y := projectedInnovation g (row j) l
     4 * transitionMean g l (fun a => |Y a| ^ 3) +
       |transitionMean g l (fun a => Y a ^ 2) - v j| / 2 + v j ^ 2)

/-- The characteristic-function transport bound applied to the original autonomous contact
walk. The variance schedule is deterministic. -/
theorem projectedCharacteristic_error (H : StationaryDomain d) (g : Gates F d)
    (row : ℕ → Fin 2 → ℝ) (n m : ℕ) (hm : m ∈ stationaryUsed d) (v : ℕ → ℝ)
    (hv : ∀ j < n, 0 ≤ v j) :
    ‖expectation H g n m (fun w => Complex.exp
      (((∑ j ∈ Finset.range n, projectedIncrement g row n m j w : ℝ) : ℂ) * Complex.I)) -
      (Real.exp (-(∑ j ∈ Finset.range n, v j) / 2) : ℂ)‖ ≤ transportBudget H g row n m v := by
  let Ω := ↥(paths H g n m)
  let Γ := ↥(alphabet g m)
  let p (w : Ω) := pathWeight g n m w.val
  let X (j : ℕ) (w : Ω) := projectedIncrement g row n m j w.val
  let l (j : ℕ) (w : Ω) := sourceLevel m j w.val
  let κ (j : ℕ) (w : Ω) (a : Γ) := transition g (l j w) a.val
  let Y (j : ℕ) (w : Ω) (a : Γ) := projectedInnovation g (row j) (l j w) a.val
  have hl (j : ℕ) (w : Ω) : l j w ∈ stationaryUsed d ∧ l j w ≤ m := by
    unfold l sourceLevel
    split
    · exact levelAt_stationary H g hm _ ((mem_paths H g hm w.val).1 w.property)
    · exact ⟨hm, le_rfl⟩
  have hsum {E : Type} [AddCommMonoid E] [Module ℝ E] (j : ℕ) (w : Ω) (f : IdleLaw.Word → E) :
      transitionMean g (l j w) f = ∑ a : Γ, κ j w a • f a.val :=
    transitionMean_eq_sum g (hl j w).2 (hl j w).1 f
  have hp₁ : ∑ w : Ω, p w = 1 := by
    change ∑ w : ↥(paths H g n m), pathWeight g n m w.val = 1
    rw [Finset.sum_coe_sort, sum_paths_one H g n m hm]
  have hκs (j : ℕ) (_ : j < n) (w : Ω) : ∑ a : Γ, κ j w a = 1 := by
    have h := hsum j w (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h
    rw [← h, transitionMean_const g _ (hl j w).1]
  have hκm (j : ℕ) (_ : j < n) (w : Ω) : ∑ a : Γ, κ j w a * Y j w a = 0 := by
    change (∑ a : Γ, κ j w a • projectedInnovation g (row j) (l j w) a.val) = 0
    rw [← hsum j w (projectedInnovation g (row j) (l j w)),
      projectedInnovation_centered g _ (hl j w).1]
  let phase (j : ℕ) (w : WordPath j) := Complex.exp
    (((∑ i ∈ Finset.range j, projectedIncrement g row j m i w : ℝ) : ℂ) * Complex.I)
  have hpast {j : ℕ} (hj : j ≤ n) (w : Ω) :
      Complex.exp (((∑ i ∈ Finset.range j, X i w : ℝ) : ℂ) * Complex.I) =
        phase j (wordPrefix hj w.val) := by
    congr 3
    apply Finset.sum_congr rfl
    intro i hi
    exact projectedIncrement_prefix g row m hj (Finset.mem_range.mp hi) w.val
  have hlevel {j : ℕ} (hj : j < n) (w : Ω) : l j w = levelAt m hj.le w.val := by
    exact dite_eq_left hj
  have hcond (j : ℕ) (hj : j < n) :
      (∑ w : Ω, (p w : ℂ) * Complex.exp
        (((∑ i ∈ Finset.range (j + 1), X i w : ℝ) : ℂ) * Complex.I)) =
        ∑ w : Ω, (p w : ℂ) *
          Complex.exp (((∑ i ∈ Finset.range j, X i w : ℝ) : ℂ) * Complex.I) *
          (∑ a : Γ, (κ j w a : ℂ) * Complex.exp ((Y j w a : ℂ) * Complex.I)) := by
    let f (q : WordPath j) (a : IdleLaw.Word) : ℂ :=
      phase j q * Complex.exp ((projectedInnovation g (row j) (terminalLevel j m q) a : ℂ) * Complex.I)
    have h := expectation_condition_next H g hm hj f
    simp only [expectation_eq_sum, Complex.real_smul] at h
    convert h using 1
    · apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_range_succ, Complex.ofReal_add, add_mul, Complex.exp_add, hpast hj.le]
      unfold X projectedIncrement
      rw [dite_eq_left hj]
      rfl
    · apply Finset.sum_congr rfl
      intro w _
      rw [hpast hj.le]
      change _ = (p w : ℂ) * transitionMean g (levelAt m hj.le w.val) (f (wordPrefix hj.le w.val))
      rw [← hlevel hj w, hsum (E := ℂ) j w (f (wordPrefix hj.le w.val))]
      have hsrc : terminalLevel j m (wordPrefix hj.le w.val) = l j w := (hlevel hj w).symm
      simp only [f, Y, hsrc, Complex.real_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
  have h := QG.Scalar.Records.martingaleCharacteristic_gaussian_error p
    (fun w => pathWeight_nonneg g n m w.val) hp₁ X κ Y v n hv
    (fun j _ w a => transition_nonneg g (l j w) a.val) hκs hκm hcond
  rw [expectation_eq_sum]
  simp only [Complex.real_smul]
  refine h.trans_eq ?_
  unfold transportBudget
  apply Finset.sum_congr rfl
  intro j _
  let b (w : WordPath n) := pathWeight g n m w *
    (let l := sourceLevel m j w
     let Y := projectedInnovation g (row j) l
     4 * transitionMean g l (fun a => |Y a| ^ 3) +
       |transitionMean g l (fun a => Y a ^ 2) - v j| / 2 + v j ^ 2)
  change _ = ∑ w ∈ paths H g n m, b w
  rw [← Finset.sum_coe_sort (paths H g n m) b]
  apply Finset.sum_congr rfl
  intro ω _
  have hc₃ := hsum j ω (fun a => |projectedInnovation g (row j) (l j ω) a| ^ 3)
  have hc₂ := hsum j ω (fun a => projectedInnovation g (row j) (l j ω) a ^ 2)
  simp only [smul_eq_mul] at hc₃ hc₂
  change pathWeight g n m ω.val * (4 * (∑ a : Γ, κ j ω a * |Y j ω a| ^ 3) +
      |(∑ a : Γ, κ j ω a * Y j ω a ^ 2) - v j| / 2 + v j ^ 2) = _
  rw [← hc₃, ← hc₂]


/-- Pushforward of the exact original word walk by a real observable. -/
def walkObservableLaw (g : Gates F d) (n m : ℕ) (Z : WordPath n → ℝ) : ProbabilityMeasure ℝ :=
  ⟨(walkMeasure g n m).map Z, (Measure.isProbabilityMeasure_map_iff
    measurable_from_top.aemeasurable).2 inferInstance⟩

theorem walkObservableLaw_charFun (H : StationaryDomain d) (g : Gates F d) {n m : ℕ}
    (hm : m ∈ stationaryUsed d) (Z : WordPath n → ℝ) (t : ℝ) :
    charFun (walkObservableLaw g n m Z : Measure ℝ) t =
      expectation H g n m (fun w => Complex.exp (((t * Z w : ℝ) : ℂ) * Complex.I)) := by
  rw [charFun_apply_real]
  change (∫ z : ℝ, Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I) ∂(walkMeasure g n m).map Z) = _
  rw [integral_map measurable_from_top.aemeasurable
    (show Continuous (fun z : ℝ => Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I)) by
      fun_prop).aestronglyMeasurable, integral_walkMeasure H g n m hm]
  simp only [Complex.ofReal_mul]

private theorem phase_dist_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have he : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) *
        Complex.exp ((y : ℂ) * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := Real.abs_sin_le_abs (x := (x - y) / 2)
  rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by norm_num), mul_comm] at h

private theorem charFun_comparison (H : StationaryDomain d) (g : Gates F d) {n m : ℕ}
    (hm : m ∈ stationaryUsed d) (Z W : WordPath n → ℝ) (t : ℝ) :
    ‖charFun (walkObservableLaw g n m Z : Measure ℝ) t -
      charFun (walkObservableLaw g n m W : Measure ℝ) t‖ ≤
      |t| * expectation H g n m (fun w => |Z w - W w|) := by
  rw [walkObservableLaw_charFun H g hm, walkObservableLaw_charFun H g hm]
  simp only [expectation, Complex.real_smul, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pathWeight_nonneg g n m w)]
  have h := phase_dist_le (t * Z w) (t * W w)
  rw [← mul_sub, abs_mul] at h
  exact (mul_le_mul_of_nonneg_left h (pathWeight_nonneg g n m w)).trans_eq (by ring)

/-- The sum of the transported autonomous innovations along the actual path. -/
def projectedSum (g : Gates F d) (row : ℕ → Fin 2 → ℝ) (n m : ℕ) (w : WordPath n) : ℝ :=
  ∑ j ∈ Finset.range n, projectedIncrement g row n m j w

private theorem projectedInnovation_scale (g : Gates F d) (row : Fin 2 → ℝ)
    (l : ℕ) (a : IdleLaw.Word) (t : ℝ) :
    projectedInnovation g (fun i => t * row i) l a = t * projectedInnovation g row l a := by
  simp only [projectedInnovation, transitionMean, smul_eq_mul]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro b _
    ring

private theorem projectedSum_scale (g : Gates F d) (row : ℕ → Fin 2 → ℝ)
    (n m : ℕ) (w : WordPath n) (t : ℝ) :
    projectedSum g (fun j k => t * row j k) n m w = t * projectedSum g row n m w := by
  rw [projectedSum, projectedSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [projectedIncrement, dite_eq_left (Finset.mem_range.mp hj), projectedInnovation_scale]

/-- The projected Gaussian limit for an observable of the original autonomous
walk. The local moment budget, integrated deterministic variance, and L¹
error of replacing the physical observable by the propagated sum are
separate inputs. The setting and mesh may move along the sequence. -/
theorem walkObservableLaw_tendsto_gaussian
    (setting : ℕ → QG.ScalarModel.BH.IdleLaw.Setting) (mesh : ∀ i, Mesh (setting i))
    (H : ∀ i, StationaryDomain (mesh i)) (g : ∀ i, Gates F (mesh i)) (n m : ℕ → ℕ)
    (hm : ∀ i, m i ∈ stationaryUsed (mesh i))
    (row : ℕ → ℕ → Fin 2 → ℝ) (v : ℕ → ℕ → ℝ)
    (hvar₀ : ∀ i j, j < n i → 0 ≤ v i j) (variance : ℝ≥0)
    (hvar : Tendsto (fun i => ∑ j ∈ Finset.range (n i), v i j) atTop (𝓝 (variance : ℝ)))
    (hbudget : ∀ t : ℝ, Tendsto (fun i => transportBudget (H i) (g i) (fun j k => t * row i j k)
      (n i) (m i) (fun j => t ^ 2 * v i j)) atTop (𝓝 0))
    (Z : ∀ i, WordPath (n i) → ℝ)
    (htransport : Tendsto (fun i => expectation (H i) (g i) (n i) (m i)
      (fun w => |Z i w - projectedSum (g i) (row i) (n i) (m i) w|)) atTop (𝓝 0)) :
    Tendsto (fun i => walkObservableLaw (g i) (n i) (m i) (Z i)) atTop
      (𝓝 (⟨gaussianReal 0 variance, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let W (i : ℕ) := projectedSum (g i) (row i) (n i) (m i)
  let V (i : ℕ) := ∑ j ∈ Finset.range (n i), v i j
  let D (r : ℝ) : ℂ := Real.exp (-(t ^ 2 * r) / 2)
  have hD : Continuous D := by unfold D; fun_prop
  have hlim : D (variance : ℝ) = charFun (gaussianReal 0 variance) t := by
    rw [charFun_gaussianReal]
    unfold D
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have ht := (hD.tendsto _).comp hvar
  change Tendsto (fun i => D (V i)) atTop (𝓝 (D (variance : ℝ))) at ht
  rw [hlim] at ht
  have hdiff (i : ℕ) : dist (D (V i)) (charFun (walkObservableLaw (g i) (n i) (m i) (Z i) : Measure ℝ) t) ≤
      transportBudget (H i) (g i) (fun j k => t * row i j k) (n i) (m i) (fun j => t ^ 2 * v i j) +
      |t| * expectation (H i) (g i) (n i) (m i) (fun w => |Z i w - W i w|) := by
    have hp := projectedCharacteristic_error (H i) (g i) (fun j k => t * row i j k)
      (n i) (m i) (hm i) (fun j => t ^ 2 * v i j)
      (fun j hj => mul_nonneg (sq_nonneg t) (hvar₀ i j hj))
    change ‖expectation (H i) (g i) (n i) (m i)
      (fun w => Complex.exp ((projectedSum (g i) (fun j k => t * row i j k) (n i) (m i) w : ℂ) *
        Complex.I)) - _‖ ≤ _ at hp
    simp only [projectedSum_scale, ← walkObservableLaw_charFun (H i) (g i) (hm i), ← Finset.mul_sum] at hp
    have hcmp := charFun_comparison (H i) (g i) (hm i) (Z i) (W i) t
    change ‖charFun (walkObservableLaw (g i) (n i) (m i) (W i) : Measure ℝ) t - D (V i)‖ ≤ _ at hp
    rw [dist_comm, dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (charFun (walkObservableLaw (g i) (n i) (m i) (W i) :
      Measure ℝ) t) _).trans ((add_le_add hcmp hp).trans_eq (add_comm _ _))
  have hvanish := (hbudget t).add (htransport.const_mul |t|)
  simp only [mul_zero, add_zero] at hvanish
  exact ht.congr_dist (squeeze_zero (fun _ => dist_nonneg) hdiff hvanish)

end QG.Scalar.Evaporation.AutonomousMomentTransport
