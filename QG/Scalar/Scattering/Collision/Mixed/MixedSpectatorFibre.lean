import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPermutation
import QG.Scalar.Scattering.PhaseSpace.PairConservation

/-! Exact two-leg replacement with arbitrary shared spectators at fixed total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The first two slots are the active pair in the recursive occupation
measure. -/
def activePair {n : ℕ} (p : Shell (2+n)) : Shell 2 := fun i => p (i.castAdd n)

/-- Replace the direction of the active pair in its own rest frame.
Every spectator retains its exact momentum. -/
def replacePair {n : ℕ} (p : Shell (2+n)) (b : Angle) : Shell (2+n) :=
  Fin.append (boostedRestPair (total (activePair p)) b) (fun j : Fin n => p (j.natAdd 2))

theorem measurable_activePair (n : ℕ) : Measurable (activePair (n := n)) := by
  unfold activePair
  fun_prop

theorem measurable_replacePair (n : ℕ) :
    Measurable (fun z : Shell (2+n) × Angle => replacePair z.1 z.2) := by
  have ht : Measurable (fun z : Shell (2+n) × Angle => total (activePair z.1)) := by
    have h : Measurable (total (n := 2)) := by unfold total nullVec; fun_prop
    exact h.comp ((measurable_activePair n).comp measurable_fst)
  have ha := measurable_boostedRestPair.comp (ht.prodMk measurable_snd)
  apply Measurable.of_eval
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [replacePair, Fin.append_left, Function.comp_def] using (measurable_pi_apply j).comp ha
  · simpa only [replacePair, Fin.append_right, Function.comp_def] using (measurable_pi_apply (j.natAdd 2)).comp measurable_fst

@[simp] theorem activePair_snoc {n : ℕ} (p : Shell (2+n)) (k : Space3) :
    activePair (n := n+1) (Fin.snoc p k) = activePair p := by
  funext i
  change (Fin.snoc p k : Shell (2+n+1)) (i.castAdd (n+1)) = p (i.castAdd n)
  rw [show i.castAdd (n+1) = (i.castAdd n).castSucc from Fin.ext rfl, Fin.snoc_castSucc]

@[simp] theorem replacePair_snoc {n : ℕ} (p : Shell (2+n)) (k : Space3) (b : Angle) :
    replacePair (n := n+1) (Fin.snoc p k) b = Fin.snoc (replacePair p b) k := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    change replacePair (n := n+1) (Fin.snoc p k) b ((Fin.last n).natAdd 2) = k
    simp only [replacePair, Fin.append_right]
    exact Fin.snoc_last _ _
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · rw [Fin.snoc_castSucc]
      change replacePair (n := n+1) (Fin.snoc p k) b (l.castAdd (n+1)) = replacePair p b (l.castAdd n)
      simp only [replacePair, Fin.append_left, activePair_snoc]
    · rw [Fin.snoc_castSucc]
      change replacePair (n := n+1) (Fin.snoc p k) b (l.castSucc.natAdd 2) = replacePair p b (l.natAdd 2)
      simp only [replacePair, Fin.append_right]
      rw [show l.castSucc.natAdd 2 = (l.natAdd 2).castSucc from Fin.ext rfl, Fin.snoc_castSucc]

private theorem replacePair_boosted {P : Four} (hP : P ∈ futureCone) (a b : Angle) :
    replacePair (n := 0) (boostedRestPair P a) b = boostedRestPair P b := by
  funext i
  have ha : activePair (n := 0) (boostedRestPair P a) = boostedRestPair P a := by
    funext j
    rfl
  change replacePair (boostedRestPair P a) b (i.castAdd 0) = boostedRestPair P b i
  simp only [replacePair, Fin.append_left, ha, total_boostedRestPair P hP]

/-- Integrating out the incoming pair direction recovers the same conditional
occupation integral on the outgoing shell. The extra angular mass is exact. -/
theorem occupationFibreIntegral_replacePair (n : ℕ) (P : Four) {F : Shell (2+n) → ℝ≥0∞}
    (hF : Measurable F) :
    occupationFibreIntegral n P (fun p => ∫⁻ b, F (replacePair p b) ∂phaseTwo) =
      phaseTwo univ * occupationFibreIntegral n P F := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · simp only [occupationFibreIntegral, hP, ite_true, replacePair_boosted hP, lintegral_const, mul_comm]
    · simp [occupationFibreIntegral, hP]
  | succ n ih =>
    simp only [occupationFibreIntegral, replacePair_snoc]
    have hm : ∀ k : Space3, Measurable (fun p : Shell (2+n) => F (Fin.snoc p k)) := fun k =>
      hF.comp ((measurable_shell_snoc _).comp (measurable_id.prodMk measurable_const))
    simp_rw [ih _ (hm _)]
    exact lintegral_const_mul' _ _ (measure_lt_top phaseTwo univ).ne

/-- The conserving measure at one full total for a two-leg vertex and all
its unchanged spectator momenta. -/
def pairSpectatorFibreMeasure (n : ℕ) (P : Four) : Measure (Shell (2+n) × Shell (2+n)) :=
  Measure.map (fun z : Shell (2+n) × Angle => (z.1, replacePair z.1 z.2))
    ((occupationFibreMeasure n P).prod phaseTwo)

theorem lintegral_pairSpectatorFibre_left (n : ℕ) (P : Four) {F : Shell (2+n) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ z, F z.1 ∂pairSpectatorFibreMeasure n P) =
      phaseTwo univ * ∫⁻ p, F p ∂occupationFibreMeasure n P := by
  unfold pairSpectatorFibreMeasure
  have hf : Measurable (fun z : Shell (2+n) × Shell (2+n) => F z.1) := hF.comp measurable_fst
  rw [lintegral_map hf (measurable_fst.prodMk (measurable_replacePair n))]
  change (∫⁻ z : Shell (2+n) × Angle, F z.1 ∂(occupationFibreMeasure n P).prod phaseTwo) = _
  rw [lintegral_prod (fun z : Shell (2+n) × Angle => F z.1) (hF.comp measurable_fst).aemeasurable]
  simp_rw [lintegral_const, mul_comm _ (phaseTwo univ)]
  exact lintegral_const_mul' _ _ (measure_lt_top phaseTwo univ).ne

theorem lintegral_pairSpectatorFibre_right (n : ℕ) (P : Four) {F : Shell (2+n) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ z, F z.2 ∂pairSpectatorFibreMeasure n P) =
      phaseTwo univ * ∫⁻ p, F p ∂occupationFibreMeasure n P := by
  unfold pairSpectatorFibreMeasure
  have hf : Measurable (fun z : Shell (2+n) × Shell (2+n) => F z.2) := hF.comp measurable_snd
  rw [lintegral_map hf (measurable_fst.prodMk (measurable_replacePair n))]
  change (∫⁻ z : Shell (2+n) × Angle, F (replacePair z.1 z.2) ∂(occupationFibreMeasure n P).prod phaseTwo) = _
  rw [lintegral_prod (fun z : Shell (2+n) × Angle => F (replacePair z.1 z.2))
    (hF.comp (measurable_replacePair n)).aemeasurable]
  have hm : Measurable (fun q : Shell (2+n) => ∫⁻ b, F (replacePair q b) ∂phaseTwo) :=
    (hF.comp (measurable_replacePair n)).lintegral_prod_right'
  change (∫⁻ q, ∫⁻ b, F (replacePair q b) ∂phaseTwo ∂occupationFibreMeasure n P) = _
  rw [lintegral_occupationFibreMeasure n _ hm, occupationFibreIntegral_replacePair n P hF,
    lintegral_occupationFibreMeasure n _ hF]

private theorem measurable_activePair_total (n : ℕ) :
    Measurable (fun q : Shell (2+n) => total (activePair q)) := by
  have h : Measurable (total (n := 2)) := by unfold total nullVec; fun_prop
  exact h.comp (measurable_activePair n)

theorem ae_occupationFibre_activePair_future (n : ℕ) (P : Four) :
    ∀ᵐ q ∂occupationFibreMeasure n P, total (activePair q) ∈ futureCone := by
  let B (n : ℕ) : Set (Shell (2+n)) := (fun q => total (activePair q)) ⁻¹' futureConeᶜ
  have hB (n : ℕ) : MeasurableSet (B n) :=
    measurable_activePair_total n isOpen_futureCone.measurableSet.compl
  suffices h : ∀ n P, occupationFibreIntegral n P ((B n).indicator 1) = 0 by
    rw [ae_iff]
    change occupationFibreMeasure n P (B n) = 0
    rw [← lintegral_indicator_one (hB n),
      lintegral_occupationFibreMeasure n P (measurable_one.indicator (hB n)), h]
  intro m Q
  induction m generalizing Q with
  | zero =>
    by_cases hQ : Q ∈ futureCone
    · apply occupationFibreIntegral_eq_zero_of_eq_zero_on_total _ _
      intro p hp
      have ha : activePair (n := 0) p = p := by funext i; rfl
      exact indicator_of_notMem (by simp [B, ha, hp, hQ]) _
    · simp [occupationFibreIntegral, hQ]
  | succ m ih =>
    have hsame (k : Space3) (p : Shell (2+m)) :
        (B (m+1)).indicator (1 : Shell (2+(m+1)) → ℝ≥0∞) (Fin.snoc p k) = (B m).indicator 1 p := by
      by_cases h : total (activePair p) ∈ futureCone <;> simp [B, h]
    simp only [occupationFibreIntegral, hsame, ih, lintegral_zero]

theorem activePair_replacePair {n : ℕ} (p : Shell (2+n)) (b : Angle) :
    activePair (replacePair p b) = boostedRestPair (total (activePair p)) b := by
  funext i
  simp only [activePair, replacePair, Fin.append_left]

theorem total_activePair_replacePair {n : ℕ} (p : Shell (2+n)) (b : Angle)
    (h : total (activePair p) ∈ futureCone) :
    total (activePair (replacePair p b)) = total (activePair p) := by
  rw [activePair_replacePair, total_boostedRestPair _ h]

end QG.Scalar.Scattering
