import QG.Scalar.Measurements.Survey.Estimation.PilotCyclicLaw
import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementMoments

/-! From one-observation moments to the two-observation refinement on the
same public record law. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotTree (histories)
open QG.Scalar.Laboratory.PilotChordInverse

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {S : History → Tangent} {T : PilotPlan w P N L C}

/-- The observed chord at one prefix, with the installed rim divisor and
with divisor one at every grazing arm. -/
def pilotConditionalChord (S : History → Tangent) (T : PilotPlan w P N L C)
    (β : P.box) (i : Fin 6) (r : Record) (m : ℕ) : ℝ :=
  ‖(cis (2 * Real.pi * (m : ℝ) / (T.arms i r).P) -
      cis (-Canonical.Stations.phase S P (T.arms i r) β.val)) / (divisor T r i : ℂ)‖

private theorem pilot_pairPrefix_before (l : Fin 3) (r : Record) (i : Fin 6)
    (hi : i.val < 2*l.val+2) :
    prefixRecord (pairPrefix l r) i = prefixRecord r i ∧ pairPrefix l r i = r i := by
  unfold pairPrefix
  split
  · rename_i h
    exact ⟨StationPlacement.prefixRecord_nested r hi.le, ite_eq_left hi⟩
  · exact ⟨rfl, rfl⟩

private theorem pilot_chord_pair_coord (β : P.box) (l : Fin 3) (r : Record) (i : Fin 6)
    (hi : i.val < 2*l.val+2) :
    ‖phaseRead T (pairPrefix l r) i / (divisor T (pairPrefix l r) i : ℂ) -
      cis (-Canonical.Stations.phase S P (T.arms i (pairPrefix l r)) β.val) /
        (divisor T (pairPrefix l r) i : ℂ)‖ =
      pilotConditionalChord S T β i (prefixRecord r i) (r i) := by
  obtain ⟨hpre, hr⟩ := pilot_pairPrefix_before l r i hi
  have ha : T.arms i (pairPrefix l r) = T.arms i (prefixRecord r i) :=
    (T.adaptive i (pairPrefix l r)).trans (congrArg (T.arms i) hpre)
  have hd : divisor T (pairPrefix l r) i = divisor T (prefixRecord r i) i := by
    simp only [divisor, ha]
  simp only [pilotConditionalChord, ← sub_div, Canonical.Stations.phaseRead, hr, ha, hd]

/-- The previous refinement error is measurable at either arm of the
current pair, using the original prediction on the earlier prefix. -/
theorem pilot_previous_error_prefix (T : PilotPlan w P N L C) (β : P.box) (r : Record)
    {l : Fin 3} (hl : 0 < l.val) (i : Fin 6) (hi : leftArm l ≤ i) :
    refinementError T (previousFit l) β (prefixRecord r i) =
      refinementError T (previousFit l) β r := by
  have hp : T.predict (leftArm l) (prefixRecord r i) = T.predict (leftArm l) r := by
    rw [(T.prefixLaw (leftArm l) (prefixRecord r i)).1,
      StationPlacement.prefixRecord_nested r hi, ← (T.prefixLaw (leftArm l) r).1]
  have hcases : l = 1 ∨ l = 2 := by
    have hlt := l.isLt
    rcases (show l.val = 1 ∨ l.val = 2 by omega) with he | he
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (Fin.ext he)
  rcases hcases with rfl | rfl
  · change ‖(T.predict (leftArm 1) (prefixRecord r i)).val - β.val‖ =
      ‖(T.predict (leftArm 1) r).val - β.val‖
    rw [hp]
  · change ‖(T.predict (leftArm 2) (prefixRecord r i)).val - β.val‖ =
      ‖(T.predict (leftArm 2) r).val - β.val‖
    rw [hp]

private theorem pilot_refinementChord_le_sum (β : P.box) (l : Fin 3) (r : Record) :
    refinementChord S T l β r ≤
      pilotConditionalChord S T β (leftArm l) (prefixRecord r (leftArm l)) (r (leftArm l)) +
        pilotConditionalChord S T β (rightArm l) (prefixRecord r (rightArm l)) (r (rightArm l)) := by
  unfold refinementChord
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖phaseRead T (pairPrefix l r) (leftArm l) / (divisor T (pairPrefix l r) (leftArm l) : ℂ) -
      cis (-Canonical.Stations.phase S P (T.arms (leftArm l) (pairPrefix l r)) β.val) /
        (divisor T (pairPrefix l r) (leftArm l) : ℂ)‖ ^ 2 +
    ‖phaseRead T (pairPrefix l r) (rightArm l) / (divisor T (pairPrefix l r) (rightArm l) : ℂ) -
      cis (-Canonical.Stations.phase S P (T.arms (rightArm l) (pairPrefix l r)) β.val) /
        (divisor T (pairPrefix l r) (rightArm l) : ℂ)‖ ^ 2) ≤ _
  rw [pilot_chord_pair_coord (S := S) β l r (leftArm l) (by simp [leftArm]),
    pilot_chord_pair_coord (S := S) β l r (rightArm l) (by simp [rightArm])]
  let u := pilotConditionalChord S T β (leftArm l) (prefixRecord r (leftArm l)) (r (leftArm l))
  let v := pilotConditionalChord S T β (rightArm l) (prefixRecord r (rightArm l)) (r (rightArm l))
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  change Real.sqrt (u ^ 2 + v ^ 2) ≤ u + v
  exact (Real.sqrt_le_left (add_nonneg hu hv)).mpr (by nlinarith [mul_nonneg hu hv])

/-- Sum a prefix-wise inequality on the success event using the actual
terminal law. The event and the bound are evaluated before this residue. -/
theorem pilot_conditioned_chord_le (W : PilotCyclicKernel T) (β : P.box)
    (i : Fin 6) (p : ℕ) (event : Record → Prop) (bound : Record → ℝ)
    (h : ∀ r : ↥(histories T i.val), event r.val →
      (∑ m : Fin (T.arms i r.val).P,
        W.weight i r.val m.val * (pilotConditionalChord S T β i r.val m.val)^p) ≤ bound r.val) :
    (∑ r ∈ T.records, if event (prefixRecord r i) then
      pilotCyclicWeight W r * (pilotConditionalChord S T β i (prefixRecord r i) (r i)) ^ p else 0) ≤
    ∑ r ∈ T.records, if event (prefixRecord r i) then
      pilotCyclicWeight W r * bound (prefixRecord r i) else 0 := by
  let f (r : Record) (m : ℕ) := if event r then (pilotConditionalChord S T β i r m)^p else 0
  let b (r : Record) (_ : ℕ) := if event r then bound r else 0
  have hf := pilot_cyclic_condition W i f
  have hb := pilot_cyclic_condition W i b
  simp only [f, b, mul_ite, mul_zero] at hf hb
  rw [hf, hb]
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (pilot_prefixWeight_nonneg W i.val r.val
    (by
      obtain ⟨q, hq, he⟩ := Finset.mem_image.mp r.property
      rw [← he]
      exact T.paddedRecord q hq i))
  by_cases he : event r.val
  · simpa only [ite_eq_left he, ← Finset.sum_mul, W.normalized, one_mul] using h r he
  · simp only [ite_eq_right he, Finset.sum_const_zero, le_refl]

/-- The two chord factors used in the moment induction. Both observations
must satisfy the local bound on every allowed prefix of that arm. -/
def PilotStepChordBound (W : PilotCyclicKernel T) (S : History → Tangent) (β : P.box)
    (l : Fin 3) (p : ℕ) (event : Record → Prop) (bound : Record → ℝ) : Prop :=
  ∀ i, i = leftArm l ∨ i = rightArm l → ∀ r : ↥(histories T i.val), event r.val →
    (∑ m : Fin (T.arms i r.val).P,
      W.weight i r.val m.val * (pilotConditionalChord S T β i r.val m.val)^p) ≤ bound r.val

/-- The sum of two per-arm moment bounds after Euclidean and secant factors. -/
def pilotPairMomentFactor (Q : PilotFitSecants S T) (l : Fin 3) (p : ℕ) : ℝ :=
  2 * ((2 / Q.lower l)^p * (2 : ℝ)^(p-1))

theorem pilot_pairMomentFactor_nonneg (Q : PilotFitSecants S T) (l : Fin 3) (p : ℕ) :
    0 ≤ pilotPairMomentFactor Q l p := by
  unfold pilotPairMomentFactor
  positivity [Q.lower_pos l]

/-- Apply the separate conditional bounds at both prefix lengths of the
literal padded pair. The law and event remain on the full records. -/
theorem pilot_pair_conditional_moment (W : PilotCyclicKernel T) (Q : PilotFitSecants S T)
    (β : P.box) (l : Fin 3) (p : ℕ) (event : Record → Prop) (bound : Record → ℝ)
    (hpre : ∀ i, i = leftArm l ∨ i = rightArm l → ∀ r : Record,
      (event (prefixRecord r i) ↔ event r) ∧ bound (prefixRecord r i) = bound r)
    (h : PilotStepChordBound W S β l p event bound) :
    recordMomentOn T.records (pilotCyclicWeight W) event (refinementNoise Q l β) p ≤
      pilotPairMomentFactor Q l p *
        ∑ r ∈ T.records, if event r then pilotCyclicWeight W r * bound r else 0 := by
  let k : ℝ := (2 / Q.lower l)^p * (2 : ℝ)^(p-1)
  have hk : 0 ≤ k := by dsimp only [k]; positivity [Q.lower_pos l]
  let a (i : Fin 6) (r : Record) :=
    if event r then pilotCyclicWeight W r * (pilotConditionalChord S T β i (prefixRecord r i) (r i))^p
    else 0
  let z := ∑ r ∈ T.records, if event r then pilotCyclicWeight W r * bound r else 0
  have hOne (i : Fin 6) (hi : i = leftArm l ∨ i = rightArm l) : (∑ r ∈ T.records, a i r) ≤ z := by
    simpa only [a, z, (hpre i hi _).1, (hpre i hi _).2] using
      pilot_conditioned_chord_le W (S := S) β i p event bound (h i hi)
  have hPoint (r : Record) (hr : r ∈ T.records) :
      (if event r then pilotCyclicWeight W r * (refinementNoise Q l β r)^p else 0) ≤
        k * (a (leftArm l) r + a (rightArm l) r) := by
    by_cases he : event r
    · let u := pilotConditionalChord S T β (leftArm l) (prefixRecord r (leftArm l)) (r (leftArm l))
      let v := pilotConditionalChord S T β (rightArm l) (prefixRecord r (rightArm l)) (r (rightArm l))
      have hw := pilot_prefixWeight_nonneg W 6 r hr
      have hpow := add_pow_le (a := u) (b := v) (norm_nonneg _) (norm_nonneg _) p
      have hnoise : (refinementNoise Q l β r)^p ≤ k * (u^p + v^p) := by
        unfold refinementNoise
        rw [mul_pow]
        simpa only [k, mul_assoc] using mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (refinementChord_nonneg S T l β r)
            (pilot_refinementChord_le_sum (S := S) (T := T) β l r) p).trans hpow)
          (by positivity [Q.lower_pos l])
      simp only [a, ite_eq_left he]
      change pilotCyclicWeight W r * (refinementNoise Q l β r)^p ≤
        k * (pilotCyclicWeight W r * u^p + pilotCyclicWeight W r * v^p)
      rw [← mul_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hnoise hw
    · simp only [a, ite_eq_right he, add_zero, mul_zero, le_refl]
  calc
    _ ≤ ∑ r ∈ T.records, k * (a (leftArm l) r + a (rightArm l) r) :=
      Finset.sum_le_sum hPoint
    _ = k * ((∑ r ∈ T.records, a (leftArm l) r) + ∑ r ∈ T.records, a (rightArm l) r) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ k * (z + z) := mul_le_mul_of_nonneg_left
      (add_le_add (hOne _ (Or.inl rfl)) (hOne _ (Or.inr rfl))) hk
    _ = _ := by dsimp only [z, k, pilotPairMomentFactor]; ring

end QG.Scalar.Measurements.Stations
