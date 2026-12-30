import QG.Spectral.RelativeCut
import QG.Spectral.SeriesBound
import QG.Spectral.Budget

/-! The growing-band comparison on the increasing bands. A summable envelope on the shifts
suffices. The diagonal part need not be decomposed. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Spectral
open ScalarModel

/-- Common bounds for a family of perturbation series. At each fixed
band k the logarithmic increment is bounded by ω k R above weight R. -/
structure BandBounds where
  N : ℕ → ℕ
  C : ℕ → ℝ
  L : ℕ → ℝ
  ω : ℕ → ℕ → ℝ
  entry : ∀ k, 0 ≤ C k
  log : ∀ k, 0 ≤ L k
  nonneg : ∀ k R, 0 ≤ ω k R
  limit : ∀ k, Tendsto (ω k) atTop (𝓝 0)
  majorant : ∀ p : ℕ, Summable fun k => (N k : ℝ) *
    (C k * (Real.exp ((p : ℝ) * L k) * (p : ℝ) * L k))

namespace BandBounds

/-- The bounds can start after an arbitrary finite prefix. -/
def ofGeometric (N : ℕ → ℕ) (C L : ℕ → ℝ) (ω : ℕ → ℕ → ℝ)
    (hC : ∀ k, 0 ≤ C k) (hL : ∀ k, 0 ≤ L k) (hω : ∀ k R, 0 ≤ ω k R)
    (hl : ∀ k, Tendsto (ω k) atTop (𝓝 0)) (f : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (ht : ∀ᶠ k in atTop, N k ≤ (4*k + 1)^f ∧ C k ≤ ((2 : ℝ)⁻¹)^(k+4) ∧
      L k ≤ K * Real.sqrt k) : BandBounds where
  N := N
  C := C
  L := L
  ω := ω
  entry := hC
  log := hL
  nonneg := hω
  limit := hl
  majorant p := by
    apply (bandMajorant_summable f p K hK).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [ht] with k hk
    have he := hC k
    have hn := hL k
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (by exact_mod_cast hk.1)
      (mul_le_mul hk.2.1 (mul_le_mul
        (mul_le_mul_of_nonneg_right (Real.exp_monotone
          (mul_le_mul_of_nonneg_left hk.2.2 (Nat.cast_nonneg p))) (Nat.cast_nonneg p))
        hk.2.2 hn (by positivity)) (by positivity) (by positivity)) (by positivity) (by positivity)

variable {ι : Type} {T : ι → ι → ℂ} {d : ι → ℝ}

def Represents (b : BandBounds) (T : ι → ι → ℂ) (d : ι → ℝ) : Prop :=
  ∃ E : ℕ → ι → ι → ℂ,
    (∀ i j, i ≠ j → HasSum (fun k => E k i j) (T i j)) ∧
    (∀ k, SparseMatrix (E k) (b.N k)) ∧
    (∀ k i j, ‖E k i j‖ ≤ b.C k * d j) ∧
    ∀ k i j, E k i j ≠ 0 →
      |Real.log (d i) - Real.log (d j)| ≤ b.L k ∧
      ∀ R : ℕ, (R : ℝ) ≤ d j → |Real.log (d i) - Real.log (d j)| ≤ b.ω k R

private theorem scaledLog {x y L w : ℝ} (hy : 0 < y) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (R p : ℕ) {n : ℕ} (hx : |Real.log x - Real.log y| ≤ L)
    (hs : (R : ℝ) ≤ y → |Real.log x - Real.log y| ≤ w) :
    min (y ^ (p : ℝ)) (n : ℝ) * |Real.log x - Real.log y| ≤
      (min L w + L / ((R : ℝ) + 1)) *
        (min (y ^ (p : ℝ)) (n : ℝ) + ((R : ℝ) + 1) ^ (p + 1)) := by
  let u := min (y ^ (p : ℝ)) (n : ℝ)
  have hu : 0 ≤ u := le_min (Real.rpow_nonneg hy.le _) (Nat.cast_nonneg _)
  have ht : 0 ≤ min L w := le_min hL hw
  have hr : (0 : ℝ) < R + 1 := by positivity
  by_cases h : (R : ℝ) ≤ y
  · rw [mul_comm]
    exact mul_le_mul ((le_min hx (hs h)).trans (le_add_of_nonneg_right (by positivity)))
      (le_add_of_nonneg_right (by positivity)) hu (by positivity)
  · have hub : u ≤ ((R : ℝ) + 1) ^ p := by
      apply (min_le_left _ _).trans
      rw [Real.rpow_natCast]
      exact pow_le_pow_left₀ hy.le (by linarith) _
    calc
      _ ≤ ((R : ℝ) + 1) ^ p * L := mul_le_mul hub hx (abs_nonneg _) (by positivity)
      _ = L / ((R : ℝ) + 1) * ((R : ℝ) + 1) ^ (p + 1) := by rw [pow_succ]; field_simp
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left ht) (le_add_of_nonneg_left hu)
        (by positivity) (by positivity)

private theorem entryBound (b : BandBounds) (hd : ∀ i, 1 ≤ d i)
    (p R n k : ℕ) (hn : 0 < n) {E : ι → ι → ℂ} {i j : ι}
    (he : ‖E i j‖ ≤ b.C k * d j)
    (hl : |Real.log (d i) - Real.log (d j)| ≤ b.L k)
    (hs : (R : ℝ) ≤ d j → |Real.log (d i) - Real.log (d j)| ≤ b.ω k R) :
    ‖cutEntry E d p n i j‖ ≤ bandCost b.C b.L b.ω p R k *
      |cutWeight d d p (((R : ℝ) + 1) ^ (p + 1)) n j| := by
  have hpos (i) := zero_lt_one.trans_le (hd i)
  have hC := b.entry k
  have hj := hpos j
  have hvar := powerRatioOfLog (hpos i) hj zero_le_one (Nat.cast_nonneg p)
    hl (le_of_eq (mul_one _))
  rw [mul_one] at hvar
  have hcut := truncation_relative _ _ _ (Real.rpow_pos_of_pos (hpos i) (p : ℝ))
    (Real.rpow_pos_of_pos hj (p : ℝ)) (Nat.cast_pos.mpr hn)
  let u := min (d j ^ (p : ℝ)) (n : ℝ)
  have hu : 0 ≤ u := le_min (Real.rpow_nonneg hj.le _) (Nat.cast_nonneg _)
  let V := Real.exp ((p : ℝ) * b.L k) * (p : ℝ)
  let D := |Real.log (d i) - Real.log (d j)|
  let M := ((R : ℝ) + 1) ^ (p + 1)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hfactor := scaledLog hj (b.log k) (b.nonneg k R) R p (n := n) hl hs
  rw [cutEntry, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ cutWeight d d p M n j from mul_nonneg hj.le (add_nonneg hu hM))]
  calc
    _ ≤ u * (V * D) * (b.C k * d j) :=
      mul_le_mul (hcut.trans (mul_le_mul_of_nonneg_left hvar hu)) he (norm_nonneg _)
        (mul_nonneg hu (mul_nonneg hV (abs_nonneg _)))
    _ = b.C k * V * d j * (u * D) := by ring
    _ ≤ b.C k * V * d j * ((min (b.L k) (b.ω k R) + b.L k / ((R : ℝ) + 1)) * (u + M)) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = _ := by dsimp only [V, M, u, bandCost, cutWeight]; ring

/-- The commutator can be absorbed at every fixed power. The low cost
is chosen before the matrix, the weight, the input and the cutoff. -/
theorem relativeCut (b : BandBounds) (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ι : Type} {T : ι → ι → ℂ} {d : ι → ℝ},
      (∀ i, 1 ≤ d i) → b.Represents T d → RelativeCut T d d p δ M := by
  obtain ⟨hsum, ht⟩ := bandCost_summable_tendsto_zero b.N b.C b.L b.ω p
    b.entry b.log b.nonneg b.limit (b.majorant p)
  obtain ⟨R, hR⟩ := (ht.eventually_le_const hδ).exists
  let M := ((R : ℝ) + 1) ^ (p + 1)
  have hcost (k : ℕ) : 0 ≤ bandCost b.C b.L b.ω p R k :=
    mul_nonneg (b.entry k) (mul_nonneg (by positivity) (add_nonneg
      (le_min (b.log k) (b.nonneg k R)) (div_nonneg (b.log k) (by positivity))))
  refine ⟨M, by unfold M; positivity, ?_⟩
  intro ι T d hd h n hn s t u
  obtain ⟨E, he, hsp, hb, hl⟩ := h
  let F (k : ℕ) := cutEntry (E k) d p n
  have hF (i j : ι) : HasSum (fun k => F k i j) (cutEntry T d p n i j) := by
    by_cases hij : i = j
    · simp [F, cutEntry, hij]
    exact (he i j hij).mul_left _
  have hfs (k : ℕ) : SparseMatrix (F k) (b.N k) :=
    (hsp k).mono fun i j hij hz => hij (by simp [F, cutEntry, hz])
  have hfe (k : ℕ) (i j : ι) :
      ‖F k i j‖ ≤ bandCost b.C b.L b.ω p R k * |cutWeight d d p M n j| := by
    by_cases hz : E k i j = 0
    · simpa only [F, cutEntry, hz, mul_zero, norm_zero] using
        mul_nonneg (hcost k) (abs_nonneg (cutWeight d d p M n j))
    exact b.entryBound hd p R n k hn (hb k i j) (hl k i j hz).1 ((hl k i j hz).2 R)
  have hn' : 0 ≤ ∑' k, (b.N k : ℝ) * bandCost b.C b.L b.ω p R k :=
    tsum_nonneg (fun k => mul_nonneg (Nat.cast_nonneg (b.N k)) (hcost k))
  exact (finiteSeriesBound _ F b.N _ _ hF hfs hcost hfe (hsum R) s t u).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn' hR 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end BandBounds
end QG.Spectral
