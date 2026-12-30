import QG.Scalar.Measurements.Stations.Pulses.StationLetterCoefficients

/-! Chronological one-oscillator paths and their entries on the vacuum and letter seeds. -/

noncomputable section
open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares
open private stationLetterLocal_gram stationLetterLocal_second
  from QG.Scalar.Measurements.Stations.Pulses.StationLetterCoefficients

set_option autoImplicit false

def stationMomentStep (s : Bool) (n : ℕ) (up : Bool) : ℂ :=
  (if s then if up then Complex.I else -Complex.I else 1) *
    (Real.sqrt (if up then (n:ℝ)+1 else n) : ℂ)

def stationMomentPath : List Bool → ℕ → ℕ → ℂ
  | [], m, n => if m = n then 1 else 0
  | s :: l, m, n => stationMomentStep s n true * stationMomentPath l m (n+1) +
      stationMomentStep s n false * stationMomentPath l m (n-1)

def stationMomentSeed (a : ℕ) (b : Option Bit) (r : Fin 3) : ℂ :=
  match b with
  | none => if r = 0 then 1 else 0
  | some z => (letterCoeff a z (a*r.val) : ℂ)

def stationMomentEntry (a : ℕ) (b d : Option Bit) (l : List Bool) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, conj (stationMomentSeed a b i) * stationMomentSeed a d j *
    stationMomentPath l (a*i.val) (a*j.val)

def stationMomentCov (a : ℕ) (b : Option Bit) (s t : Bool) : ℂ :=
  if s = t then if b.isSome then 2*(a:ℂ)+1 else 1 else if s then Complex.I else -Complex.I

private theorem stationMomentPath_far (l : List Bool) (m n : ℕ)
    (h : n + l.length < m ∨ m + l.length < n) : stationMomentPath l m n = 0 := by
  induction l generalizing n with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at h
    exact ite_eq_right (by omega)
  | cons s l ih =>
    simp only [List.length_cons] at h
    rw [stationMomentPath, ih (n+1) (by omega), ih (n-1) (by omega), mul_zero, mul_zero, add_zero]

private theorem stationMomentEntry_diagonal {a : ℕ} (ha : 14 ≤ a) (b d : Option Bit)
    {l : List Bool} (hl : l.length ≤ 12) :
    stationMomentEntry a b d l =
      ∑ i : Fin 3, conj (stationMomentSeed a b i) * stationMomentSeed a d i *
        stationMomentPath l (a*i.val) (a*i.val) := by
  unfold stationMomentEntry
  refine Finset.sum_congr rfl fun i _ => Finset.sum_eq_single i ?_ (by simp)
  intro j _ hji
  have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
  have hgap : a*j.val + l.length < a*i.val ∨ a*i.val + l.length < a*j.val := by
    rcases lt_or_gt_of_ne hne with hij | hji'
    · have hmul := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hij)
      rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
    · have hmul := Nat.mul_le_mul_left a (Nat.succ_le_of_lt hji')
      rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hmul
      omega
  rw [stationMomentPath_far l _ _ hgap, mul_zero]

theorem stationMomentEntry_off {a : ℕ} (ha : 14 ≤ a) {b d : Option Bit}
    (h : b.isSome = d.isSome) (hne : b ≠ d) {l : List Bool} (hl : l.length ≤ 12) :
    stationMomentEntry a b d l = 0 := by
  rw [stationMomentEntry_diagonal ha b d hl]
  apply Finset.sum_eq_zero
  intro i _
  cases b with
  | none => cases d <;> simp_all
  | some b =>
    cases d with
    | none => simp at h
    | some d =>
      have hbd : b ≠ d := fun hbd => hne (congrArg some hbd)
      have ha₀ : a ≠ 0 := by omega
      have ha₂ : a ≠ 2*a := by omega
      fin_cases b <;> fin_cases d <;> try exact (hbd rfl).elim
      all_goals
        by_cases hi : a*i.val = a <;>
          simp [stationMomentSeed, letterCoeff, hi, ha₀, ha₂]

private theorem stationMomentSeed_gram {a : ℕ} (ha : 0 < a) (b : Option Bit) :
    (∑ i : Fin 3, conj (stationMomentSeed a b i) * stationMomentSeed a b i) = 1 := by
  cases b with
  | none => simp [stationMomentSeed]
  | some b =>
    have h := congrArg (fun x : ℝ => (x : ℂ)) (stationLetterLocal_gram ha b b)
    simpa only [stationMomentSeed, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul,
      eq_self, ite_true, Complex.ofReal_one] using h

private theorem stationMomentSeed_second {a : ℕ} (ha : 0 < a) (b : Option Bit) :
    (∑ i : Fin 3, (2 * ((a*i.val : ℕ) : ℂ) + 1) *
      (conj (stationMomentSeed a b i) * stationMomentSeed a b i)) =
      if b.isSome then 2*(a:ℂ)+1 else 1 := by
  cases b with
  | none => simp [stationMomentSeed]
  | some b =>
    have h := congrArg (fun x : ℝ => (x : ℂ)) (stationLetterLocal_second ha b b)
    simpa only [stationMomentSeed, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one,
      eq_self, ite_true, Option.isSome_some] using h

private theorem stationMomentPath_one (s : Bool) (n : ℕ) : stationMomentPath [s] n n = 0 := by
  cases n with
  | zero => simp [stationMomentPath, stationMomentStep]
  | succ n =>
    have hup : n.succ ≠ n.succ + 1 := by omega
    have hdown : n.succ ≠ n.succ - 1 := by omega
    simp only [stationMomentPath, ite_eq_right hup, ite_eq_right hdown, mul_zero, add_zero]

private theorem stationMomentPath_two_return (s t : Bool) (n : ℕ) :
    stationMomentPath [s,t] n n =
      stationMomentStep s n true * stationMomentStep t (n+1) false +
      stationMomentStep s n false * stationMomentStep t (n-1) true := by
  cases n with
  | zero => simp [stationMomentPath, stationMomentStep]
  | succ n =>
    have hup : n.succ ≠ n.succ + 1 + 1 := by omega
    have hdown : n + 1 ≠ n - 1 := by omega
    simp only [stationMomentPath, Nat.add_sub_cancel, ite_eq_right hup, ite_eq_right hdown,
      eq_self, ite_true, mul_zero, mul_one, zero_add, add_zero]

private theorem stationMomentSqrt_mul (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hx]

private theorem stationMomentStep_upDown (s t : Bool) (n : ℕ) :
    stationMomentStep s n true * stationMomentStep t (n+1) false =
      ((if s then Complex.I else 1) * (if t then -Complex.I else 1)) * ((n:ℂ)+1) := by
  simp only [stationMomentStep, ite_true, ite_eq_right Bool.false_ne_true, Nat.cast_add, Nat.cast_one]
  rw [mul_mul_mul_comm, stationMomentSqrt_mul _ (by positivity),
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]

private theorem stationMomentStep_downUp (s t : Bool) (n : ℕ) :
    stationMomentStep s n false * stationMomentStep t (n-1) true =
      ((if s then -Complex.I else 1) * (if t then Complex.I else 1)) * (n:ℂ) := by
  cases n with
  | zero => simp [stationMomentStep]
  | succ n =>
    have hcast : ((n.succ - 1 : ℕ) : ℝ) + 1 = (n.succ : ℝ) := by simp
    simp only [stationMomentStep, ite_true, ite_eq_right Bool.false_ne_true, hcast]
    rw [mul_mul_mul_comm, stationMomentSqrt_mul _ (by positivity), Complex.ofReal_natCast]

private theorem stationMomentPath_two (s t : Bool) (n : ℕ) :
    stationMomentPath [s,t] n n =
      if s = t then 2*(n:ℂ)+1 else if s then Complex.I else -Complex.I := by
  rw [stationMomentPath_two_return, stationMomentStep_upDown, stationMomentStep_downUp]
  cases s <;> cases t <;> simp [Complex.I_mul_I] <;> ring

theorem stationMomentEntry_low {a : ℕ} (ha : 14 ≤ a) (b : Option Bit) :
    stationMomentEntry a b b [] = 1 ∧
    (∀ s, stationMomentEntry a b b [s] = 0) ∧
    ∀ s t, stationMomentEntry a b b [s,t] = stationMomentCov a b s t := by
  have ha₀ : 0 < a := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [stationMomentEntry_diagonal ha b b (by simp)]
    simpa only [stationMomentPath, eq_self, ite_true, mul_one] using stationMomentSeed_gram ha₀ b
  · intro s
    rw [stationMomentEntry_diagonal ha b b (by simp)]
    simp [stationMomentPath_one]
  · intro s t
    rw [stationMomentEntry_diagonal ha b b (by simp)]
    unfold stationMomentCov
    by_cases hst : s = t
    · rw [ite_eq_left hst, ← stationMomentSeed_second ha₀ b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [stationMomentPath_two, ite_eq_left hst, mul_comm]
    · simp_rw [stationMomentPath_two, ite_eq_right hst]
      rw [← Finset.sum_mul, stationMomentSeed_gram ha₀ b, one_mul]

theorem stationMomentEntry_bound {a : ℕ} (ha : 14 ≤ a) :
    ∃ C ≥ (1:ℝ), ∀ (b : Option Bit) (l : List Bool), l.length ≤ 12 →
      ‖stationMomentEntry a b b l‖ ≤ C^l.length := by
  let words : Finset (List Bool) := (Finset.univ : Finset (Fin 13)).biUnion fun k =>
    (Finset.univ : Finset (Fin k.val → Bool)).image List.ofFn
  let total := ∑ b : Option Bit, ∑ l ∈ words, ‖stationMomentEntry a b b l‖
  have htotal : 0 ≤ total := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC : 1 ≤ 1 + total := le_add_of_nonneg_right htotal
  refine ⟨1 + total, hC, fun b l hl => ?_⟩
  cases l with
  | nil => simp [(stationMomentEntry_low ha b).1]
  | cons s l =>
    have hmem : s :: l ∈ words := by
      apply Finset.mem_biUnion.mpr
      exact ⟨⟨(s :: l).length, by omega⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(s :: l).get, Finset.mem_univ _, List.ofFn_get _⟩⟩
    calc
      ‖stationMomentEntry a b b (s :: l)‖ ≤ ∑ w ∈ words, ‖stationMomentEntry a b b w‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) hmem
      _ ≤ total := Finset.single_le_sum
        (f := fun d : Option Bit => ∑ w ∈ words, ‖stationMomentEntry a d d w‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ b)
      _ ≤ 1 + total := le_add_of_nonneg_left zero_le_one
      _ ≤ (1 + total)^(s :: l).length := by
        simpa only [pow_one] using pow_le_pow_right₀ hC (show 1 ≤ (s :: l).length by simp)

end QG.Scalar.Measurements.Stations
