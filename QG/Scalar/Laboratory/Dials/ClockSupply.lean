import QG.Scalar.Fields.Operators.MixedLadders
import QG.Boson.LegActions
import QG.Boson.Products

/-! The ordinary and reflected clock columns form a single canonical
plane orthogonal to the working and spare modes. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {r : ℕ}

private theorem pair_zero_reverse {f g : Amp} (h : pairAmp f g = 0) : pairAmp g f = 0 := by
  rw [← pair_conj, h, map_zero]

/-- Both orientations use the actual bank modes and retain the two
independent clock copies in their orthogonal occupation slots. -/
theorem clockAmp_pair (D : Canonical.Timing.DialBank x r) (i j : Clock r) :
    pairAmp (clockAmp D i) (clockAmp D j) = if i = j then 1 else 0 := by
  rcases i with ⟨⟨a, k⟩, d⟩
  rcases j with ⟨⟨b, l⟩, e⟩
  cases d <;> cases e
  · simpa [clockAmp, Prod.mk.injEq] using (D.distinct a k b l).1
  · simpa [clockAmp] using (D.distinct a k b l).2
  · simpa [clockAmp] using pair_zero_reverse (D.distinct b l a k).2
  · simp only [clockAmp, ite_true, mate_pair, (D.distinct a k b l).1,
      Prod.mk.injEq, and_true]
    split_ifs <;> simp

/-- Both clock copies have a transverse traceless amplitude and no scalar component. -/
theorem clockAmp_valid (D : Canonical.Timing.DialBank x r) (i : Clock r) :
    Amplitude (clockAmp D i) ∧ TensorOnly (clockAmp D i) := by
  rcases i with ⟨⟨a, k⟩, d⟩
  cases d
  · exact ⟨(D.smooth a k).1.1, (D.smooth a k).2⟩
  · refine ⟨mate_valid (D.smooth a k).1.1, ?_⟩
    have h := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
      (D.smooth a k).2
    exact h.mono fun p hp => by simp [clockAmp, realMate, hp]

private theorem clockAmp_modePair (f g : Amp) :
    pairAmp (modeQ f) (modeQ g) = (1 / 2 : ℂ) * pairAmp f g ∧
    pairAmp (modeP f) (modeP g) = (1 / 2 : ℂ) * pairAmp f g ∧
    pairAmp (modeQ f) (modeP g) = (Complex.I / 2) * pairAmp f g := by
  let R : ℂ := (Real.sqrt 2 : ℝ)
  have hR : R ^ 2 = 2 := by
    dsimp only [R]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hRc : conj R = R := Complex.conj_ofReal _
  have hq : conj (Complex.I / R) = -Complex.I / R := by
    rw [map_div₀, Complex.conj_I, hRc]
  have hp : conj (-R⁻¹) = -R⁻¹ := by rw [map_neg, map_inv₀, hRc]
  refine ⟨?_, ?_, ?_⟩
  · change pairAmp ((Complex.I / R) • f) ((Complex.I / R) • g) = _
    rw [pair_smul_left, pair_smul_right, ← mul_assoc, hq, div_mul_div_comm,
      neg_mul, Complex.I_mul_I, neg_neg, ← pow_two, hR]
  · change pairAmp ((-R⁻¹) • f) ((-R⁻¹) • g) = _
    rw [pair_smul_left, pair_smul_right, ← mul_assoc, hp, neg_mul_neg,
      ← mul_inv_rev, ← pow_two, hR, one_div]
  · change pairAmp ((Complex.I / R) • f) ((-R⁻¹) • g) = _
    have hcoef : conj (Complex.I / R) * -R⁻¹ = Complex.I / 2 := by
      rw [hq, neg_div, neg_mul_neg, div_eq_mul_inv, mul_assoc, ← mul_inv_rev,
        ← pow_two, hR, ← div_eq_mul_inv]
    rw [pair_smul_left, pair_smul_right, ← mul_assoc, hcoef]

/-- The true clock quadratures satisfy the finite canonical skew identity. -/
theorem clockAmp_shift (D : Canonical.Timing.DialBank x r) :
    Shift (modeQ ∘ clockAmp D) (modeP ∘ clockAmp D) := by
  refine ⟨fun i => ⟨amplitude_smul _ (clockAmp_valid D i).1,
    amplitude_smul _ (clockAmp_valid D i).1⟩, fun i j => ?_⟩
  obtain ⟨hqq, hpp, hqp⟩ := clockAmp_modePair (clockAmp D i) (clockAmp D j)
  simp only [Function.comp_apply, hqq, hpp, hqp, clockAmp_pair]
  split_ifs <;> norm_num [Complex.div_im]

/-- A canonical working block and a pair of unchanged clock copies
form a joint skew frame when their complex cross pairings vanish. -/
theorem join_clock_shift {ι : Type} {q p : ι → Amp} (hShift : Shift q p)
    (D : Canonical.Timing.DialBank x r)
    (hp : ∀ i j, pairAmp (clockAmp D i) (q j) = 0 ∧ pairAmp (clockAmp D i) (p j) = 0) :
    Shift (Sum.elim q (modeQ ∘ clockAmp D)) (Sum.elim p (modeP ∘ clockAmp D)) := by
  have hclock := clockAmp_shift D
  have hq (i : Clock r) (j : ι) :
      pairAmp (modeQ (clockAmp D i)) (q j) = 0 ∧
      pairAmp (modeQ (clockAmp D i)) (p j) = 0 := by
    simp [modeQ, pair_smul_left, (hp i j).1, (hp i j).2]
  have hm (i : Clock r) (j : ι) :
      pairAmp (modeP (clockAmp D i)) (q j) = 0 ∧
      pairAmp (modeP (clockAmp D i)) (p j) = 0 := by
    simp only [modeP, pair_smul_left, (hp i j).1, (hp i j).2, mul_zero, and_self]
  refine ⟨?_, ?_⟩
  · rintro (i | i)
    · exact hShift.1 i
    · exact hclock.1 i
  · rintro (i | i) (j | j)
    · by_cases h : i = j <;> simpa [h] using hShift.2 i j
    · simp [pair_zero_reverse (hq j i).1, pair_zero_reverse (hm j i).2,
        pair_zero_reverse (hm j i).1]
    · simp [(hq i j).1, (hm i j).2, (hq i j).2]
    · by_cases h : i = j <;> simpa [h] using hclock.2 i j

/-- The spares and both clock copies have the exact joint skew before
cutting, including all cross terms. -/
theorem working_clock_shift {ι : Type} [Fintype ι] {w : Field x} {A : OscFrame w ι}
    {U : Ordinary A} {m : ℕ} (F : Canonical.Spares.Frame U m)
    (D : Canonical.Timing.DialBank x r) (hD : Canonical.Spares.disjointClock F D) :
    Shift (Sum.elim F.q (modeQ ∘ clockAmp D)) (Sum.elim F.p (modeP ∘ clockAmp D)) := by
  apply join_clock_shift F.pairs D
  rintro ⟨⟨a, k⟩, d⟩ j
  cases d
  · exact ⟨(hD a k j).1, (hD a k j).2.1⟩
  · exact (hD a k j).2.2

end QG.Scalar.Laboratory
