import QG.ScalarModel.Motion
import QG.Boson.AmpSpace

/-! The ordered Gaussian phase of finite palindrome commutators. -/

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson

/-- The forward list followed by the same amplitudes in reverse order. -/
def palindromeWord (s : List Amp) : List Amp := s ++ s.reverse

/-- The formal inverse reverses the word and negates every amplitude. -/
def inverseAmplitudeWord (s : List Amp) : List Amp := s.reverse.map (-·)

/-- Finite sums of valid amplitudes are valid. -/
theorem amplitude_list_sum {s : List Amp} (hs : ∀ f ∈ s, Amplitude f) : Amplitude s.sum := by
  induction s with
  | nil => exact zero_amplitude
  | cons f s ih =>
    exact amplitude_add (hs f (List.mem_cons_self ..))
      (ih fun g hg => hs g (List.mem_cons_of_mem _ hg))

private theorem append_valid {s t : List Amp} (hs : ∀ f ∈ s, Amplitude f)
    (ht : ∀ f ∈ t, Amplitude f) : ∀ f ∈ s ++ t, Amplitude f := by
  intro f hf
  exact (List.mem_append.mp hf).elim (hs f) (ht f)

/-- The palindrome preserves validity of every amplitude in the list. -/
theorem palindromeWord_valid {s : List Amp} (hs : ∀ f ∈ s, Amplitude f) :
    ∀ f ∈ palindromeWord s, Amplitude f :=
  append_valid hs fun f hf => hs f (List.mem_reverse.mp hf)

/-- The inverse word preserves validity of every amplitude in the list. -/
theorem inverseAmplitudeWord_valid {s : List Amp} (hs : ∀ f ∈ s, Amplitude f) :
    ∀ f ∈ inverseAmplitudeWord s, Amplitude f := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  exact amplitude_neg (hs g (List.mem_reverse.mp hg))

/-- Reversal does not change the sum, so the palindrome doubles it. -/
theorem palindromeWord_sum (s : List Amp) : (palindromeWord s).sum = (2 : ℝ) • s.sum := by
  rw [palindromeWord, List.sum_append, List.sum_reverse, two_smul]

/-- Pointwise negation negates the total amplitude. -/
theorem amplitude_list_sum_neg (s : List Amp) : (s.map (-·)).sum = -s.sum := by
  induction s with
  | nil => simp
  | cons f s ih => simp [List.sum_cons, ih, add_comm]

/-- The total amplitude of the inverse word is the negative of the original sum. -/
theorem inverseAmplitudeWord_sum (s : List Amp) : (inverseAmplitudeWord s).sum = -s.sum := by
  rw [inverseAmplitudeWord, amplitude_list_sum_neg, List.sum_reverse]

private theorem pairAmp_neg_left (f g : Amp) : pairAmp (-f) g = -pairAmp f g := by
  simpa using pair_smul_left (-1 : ℂ) f g

private theorem pairAmp_neg_right (f g : Amp) : pairAmp f (-g) = -pairAmp f g := by
  simpa using pair_smul_right (-1 : ℂ) f g

private theorem pairAmp_im_swap (f g : Amp) : (pairAmp g f).im = -(pairAmp f g).im := by
  rw [← pair_conj f g, Complex.conj_im]

private theorem pairAmp_im_self (f : Amp) : (pairAmp f f).im = 0 := by
  linarith [pairAmp_im_swap f f]

/-- Concatenation adds the two internal phases and the pairing of their totals. -/
theorem orderedPhase_append {s t : List Amp} (hs : ∀ f ∈ s, Amplitude f)
    (ht : ∀ f ∈ t, Amplitude f) :
    orderedPhase (s ++ t) = orderedPhase s + orderedPhase t + (pairAmp s.sum t.sum).im := by
  induction s with
  | nil => simp [orderedPhase, pairAmp]
  | cons f s ih =>
    have hf := hs f (List.mem_cons_self ..)
    have hs' (g : Amp) (hg : g ∈ s) := hs g (List.mem_cons_of_mem _ hg)
    have hsum := amplitude_list_sum hs'
    have htSum := amplitude_list_sum ht
    simp only [List.cons_append, orderedPhase, List.sum_append, List.sum_cons]
    rw [ih hs', pair_add_right hsum htSum hf, pair_add_left hf hsum htSum]
    simp only [Complex.add_im]
    ring

/-- Reversal negates the ordered phase. -/
theorem orderedPhase_reverse {s : List Amp} (hs : ∀ f ∈ s, Amplitude f) :
    orderedPhase s.reverse = -orderedPhase s := by
  induction s with
  | nil => simp [orderedPhase]
  | cons f s ih =>
    have hs' (g : Amp) (hg : g ∈ s) := hs g (List.mem_cons_of_mem _ hg)
    have hf : ∀ g ∈ [f], Amplitude g := fun g hg => hs g
      (by have he := List.mem_singleton.mp hg; subst g; exact List.mem_cons_self ..)
    rw [List.reverse_cons, orderedPhase_append (fun g hg => hs' g (List.mem_reverse.mp hg)) hf,
      List.sum_reverse, ih hs']
    simp only [orderedPhase, List.sum_nil, List.sum_cons, add_zero]
    have hz : pairAmp f 0 = 0 := by simp [pairAmp]
    rw [hz, Complex.zero_im, add_zero, pairAmp_im_swap f s.sum]
    ring

/-- Negating all letters preserves the ordered phase. -/
theorem orderedPhase_map_neg (s : List Amp) : orderedPhase (s.map (-·)) = orderedPhase s := by
  induction s with
  | nil => rfl
  | cons f s ih =>
    simp only [List.map_cons, orderedPhase, amplitude_list_sum_neg, pairAmp_neg_left,
      pairAmp_neg_right, neg_neg, ih]

/-- The inverse word has the negative ordered phase. -/
theorem orderedPhase_inverseAmplitudeWord {s : List Amp} (hs : ∀ f ∈ s, Amplitude f) :
    orderedPhase (inverseAmplitudeWord s) = -orderedPhase s := by
  rw [inverseAmplitudeWord, orderedPhase_map_neg, orderedPhase_reverse hs]

/-- The internal ordered phase of a palindrome is zero. -/
theorem orderedPhase_palindromeWord {s : List Amp} (hs : ∀ f ∈ s, Amplitude f) :
    orderedPhase (palindromeWord s) = 0 := by
  rw [palindromeWord, orderedPhase_append hs (fun f hf => hs f (List.mem_reverse.mp hf)),
    orderedPhase_reverse hs, List.sum_reverse, pairAmp_im_self, add_neg_cancel, add_zero]

private theorem inverseAmplitudeWord_palindromeWord (s : List Amp) :
    inverseAmplitudeWord (palindromeWord s) = palindromeWord (s.map (-·)) := by
  simp [inverseAmplitudeWord, palindromeWord, List.reverse_append, List.map_append,
    List.map_reverse]

/-- A commutator word has twice the skew pairing of its two total amplitudes. -/
theorem orderedPhase_commutator {s t : List Amp} (hs : ∀ f ∈ s, Amplitude f)
    (ht : ∀ f ∈ t, Amplitude f) :
    orderedPhase (s ++ t ++ inverseAmplitudeWord s ++ inverseAmplitudeWord t) =
      2 * (pairAmp s.sum t.sum).im := by
  have his := inverseAmplitudeWord_valid hs
  have hit := inverseAmplitudeWord_valid ht
  simp only [List.append_assoc]
  rw [orderedPhase_append hs (append_valid ht (append_valid his hit)),
    orderedPhase_append ht (append_valid his hit), orderedPhase_append his hit,
    orderedPhase_inverseAmplitudeWord hs, orderedPhase_inverseAmplitudeWord ht]
  simp only [List.sum_append, inverseAmplitudeWord_sum]
  rw [show t.sum + (-s.sum + -t.sum) = -s.sum by abel,
    pair_add_right (amplitude_neg (amplitude_list_sum hs)) (amplitude_neg (amplitude_list_sum ht))
      (amplitude_list_sum ht)]
  simp only [pairAmp_neg_left, pairAmp_neg_right, neg_neg, Complex.add_im,
    Complex.neg_im, pairAmp_im_self, neg_zero, pairAmp_im_swap s.sum t.sum]
  ring

/-- Surrounding a zero-sum word by an incident inverse and incident word preserves its phase. -/
theorem orderedPhase_surround {s z : List Amp} (hs : ∀ f ∈ s, Amplitude f)
    (hz : ∀ f ∈ z, Amplitude f) (hzero : s.sum = 0) :
    orderedPhase (inverseAmplitudeWord z ++ s ++ z) = orderedPhase s := by
  simp only [List.append_assoc]
  rw [orderedPhase_append (inverseAmplitudeWord_valid hz) (append_valid hs hz),
    orderedPhase_append hs hz, orderedPhase_inverseAmplitudeWord hz,
    List.sum_append, inverseAmplitudeWord_sum, hzero, zero_add, pairAmp_neg_left,
    Complex.neg_im, pairAmp_im_self, neg_zero]
  have hp : pairAmp 0 z.sum = 0 := by simp [pairAmp]
  rw [hp, Complex.zero_im]
  ring

/-- The Gaussian word of the palindrome commutator is the same scalar on every incident word. -/
theorem gaussianWord_palindrome_commutator {x y z : List Amp}
    (hx : ∀ f ∈ x, Amplitude f) (hy : ∀ f ∈ y, Amplitude f) (hz : ∀ f ∈ z, Amplitude f) :
    gaussianWord (z.reverse.map (-·) ++
      (x ++ x.reverse) ++ (y ++ y.reverse) ++
      (x.map (-·) ++ (x.map (-·)).reverse) ++ (y.map (-·) ++ (y.map (-·)).reverse) ++ z) =
      cis (-2 * (pairAmp ((2 : ℝ) • x.sum) ((2 : ℝ) • y.sum)).im) := by
  let s := palindromeWord x
  let t := palindromeWord y
  let w := s ++ t ++ inverseAmplitudeWord s ++ inverseAmplitudeWord t
  have hs := palindromeWord_valid hx
  have ht := palindromeWord_valid hy
  have hw : ∀ f ∈ w, Amplitude f :=
    append_valid (append_valid (append_valid hs ht) (inverseAmplitudeWord_valid hs))
      (inverseAmplitudeWord_valid ht)
  have hzero : w.sum = 0 := by
    simp only [w, List.sum_append, inverseAmplitudeWord_sum]
    abel
  have hphase : orderedPhase w = 2 * (pairAmp ((2 : ℝ) • x.sum) ((2 : ℝ) • y.sum)).im := by
    rw [orderedPhase_commutator hs ht, show s.sum = (2 : ℝ) • x.sum from palindromeWord_sum x,
      show t.sum = (2 : ℝ) • y.sum from palindromeWord_sum y]
  have hsum : (inverseAmplitudeWord z ++ w ++ z).sum = 0 := by
    rw [List.sum_append, List.sum_append, inverseAmplitudeWord_sum, hzero, add_zero, neg_add_cancel]
  change gaussianWord (inverseAmplitudeWord z ++ s ++ t ++
    palindromeWord (x.map (-·)) ++ palindromeWord (y.map (-·)) ++ z) = _
  rw [← inverseAmplitudeWord_palindromeWord x, ← inverseAmplitudeWord_palindromeWord y]
  rw [show inverseAmplitudeWord z ++ s ++ t ++ inverseAmplitudeWord s ++ inverseAmplitudeWord t ++ z =
    inverseAmplitudeWord z ++ w ++ z by simp only [w, List.append_assoc]]
  rw [gaussianWord, orderedPhase_surround hw hz hzero, hphase, hsum, normAmp_zero, cis]
  push_cast
  congr 1
  ring

end QG.Scalar.Fields
