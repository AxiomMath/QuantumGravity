import QG.Spectral.Bands

/-! Powers for the varying-band comparison, uniformly across truncations and
their limit. The same diagonal need not serve different family members. -/

noncomputable section
namespace QG.Spectral
open ScalarModel Recognition

variable {ι : Type} {H : Hilbert} {S : Spectrum H}
    {b : HilbertBasis ι ℂ H.E} {T : ι → ι → ℂ} {d : ι → ℝ} {B C M : ℝ}

private theorem graphSucc {A : Spectrum H} (ha : A.nonnegative) (p : ℕ) (x y : H.E) :
    Graph (A.power (↑(p + 1))) x y ↔
      ∃ z, Graph (A.power 1) x z ∧ Graph (A.power p) z y := by
  rw [Nat.cast_succ, add_comm, powerAdd ha 1 (Nat.cast_nonneg p)]

/-- One simultaneous step in the forward and reverse graph inductions. -/
theorem DiagonalComparison.successor (h : DiagonalComparison (S.power 1) b d B)
    (hs : S.nonnegative) (hc : MatrixColumns (S.power 1) b T)
    (p : ℕ) (hM : 0 ≤ M) (ht : RelativeCut T d d p (1 / (2 * B)) M)
    (hC : 0 ≤ C) (hl : PowerEstimate S (weightSpectrum b d) p p C)
    (hu : PowerEstimate (weightSpectrum b d) S p p C) :
    PowerEstimate S (weightSpectrum b d) (↑(p+1)) (↑(p+1)) (B * (2 + M) * C) ∧
    PowerEstimate (weightSpectrum b d) S (↑(p+1)) (↑(p+1)) (B * (2 + M) * C) := by
  have hd := weightNonnegative b d h.weight
  have hB := zero_lt_one.trans_le h.bound
  constructor
  · intro x z hz
    obtain ⟨f, hf, hf'⟩ := (graphSucc hs p _ _).mp hz
    obtain ⟨y, hy⟩ := graphExists.mp (show x ∈ ((weightSpectrum b d).power 1).domain by
      rw [← h.domain]; exact hf.choose)
    obtain ⟨w, hw, hb⟩ := hl _ _ hf'
    obtain ⟨u, hgu, hle⟩ := (h.raise hc h.weight (Nat.cast_nonneg p) hM ht hy hf).1 w hw
    exact ⟨u, (graphSucc hd p x u).mpr ⟨y, hy, hgu⟩,
      hle.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (mul_assoc _ _ _).symm)⟩
  · intro x z hz
    obtain ⟨y, hy, hy'⟩ := (graphSucc hd p _ _).mp hz
    obtain ⟨f, hf⟩ := graphExists.mp (show x ∈ (S.power 1).domain by
      rw [h.domain]; exact hy.choose)
    obtain ⟨w, hw, hb⟩ := (h.raise hc h.weight (Nat.cast_nonneg p) hM ht hy hf).2 z hy'
    obtain ⟨u, hgu, hle⟩ := hu _ _ hw
    exact ⟨u, (graphSucc hs p x u).mpr ⟨f, hf, hgu⟩,
      hle.trans ((mul_le_mul_of_nonneg_left hb hC).trans_eq (by ring))⟩

private theorem BandBounds.integerPowers (e : BandBounds) (hB : 1 ≤ B) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type} {H : Hilbert} {S : Spectrum H}
      {b : HilbertBasis ι ℂ H.E} {T : ι → ι → ℂ} {d : ι → ℝ},
      S.nonnegative → DiagonalComparison (S.power 1) b d B →
      MatrixColumns (S.power 1) b T → e.Represents T d →
      PowerEstimate S (weightSpectrum b d) k k C ∧ PowerEstimate (weightSpectrum b d) S k k C := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro ι H S b T d _ _ _ _
    have hz (A D : Spectrum H) : PowerEstimate A D 0 0 1 := by
      intro v w hw
      exact ⟨w, (powerZero _ _ _).mpr ((powerZero _ _ _).mp hw), by rw [one_mul]⟩
    rw [Nat.cast_zero]
    exact ⟨hz _ _, hz _ _⟩
  | succ k ih =>
    obtain ⟨C, hC, hk⟩ := ih
    obtain ⟨M, hM, ht⟩ := e.relativeCut k (show 0 < 1 / (2 * B) by
      have := zero_lt_one.trans_le hB
      positivity)
    refine ⟨B * (2 + M) * C, one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hB (by linarith)) hC, ?_⟩
    intro ι H S b T d hs h hc he
    obtain ⟨hl, hu⟩ := hk hs h hc he
    exact h.successor hs hc k hM (ht h.weight he) (zero_le_one.trans hC) hl hu

/-- The growing-band estimate. The constant depends only on the first-order comparison, the
common band data and k. This includes nonintegral intermediate orders and the basis graph
core at each order. -/
theorem BandBounds.powers (e : BandBounds) (hB : 1 ≤ B) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type} {H : Hilbert} {S : Spectrum H}
      {b : HilbertBasis ι ℂ H.E} {T : ι → ι → ℂ} {d : ι → ℝ},
      S.nonnegative → DiagonalComparison (S.power 1) b d B →
      MatrixColumns (S.power 1) b T → e.Represents T d →
      ∀ p : ℝ, 0 ≤ p → p ≤ k →
        PowerEstimate S (weightSpectrum b d) p p C ∧
        PowerEstimate (weightSpectrum b d) S p p C ∧
        (S.power p).domain = ((weightSpectrum b d).power p).domain ∧
        IsGraphCore (S.power p) (Submodule.span ℂ (Set.range b) : Set H.E) := by
  obtain ⟨C, hC, hk⟩ := e.integerPowers hB k
  refine ⟨C, hC, ?_⟩
  intro ι H S b T d hs h hc he p hp hpk
  obtain ⟨hl, hu⟩ := hk hs h hc he
  have hd := weightNonnegative b d h.weight
  have hl' := hl.below hs hd hp hpk
  have hu' := hu.below hd hs hp hpk
  rw [max_eq_right hC] at hl' hu'
  obtain ⟨heq, core⟩ := hl'.equiv hu'
  exact ⟨hl', hu', heq, (core _).mpr (weightCore b d p)⟩

end QG.Spectral
