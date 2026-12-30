import QG.Scalar.Laboratory.Resets.WeightedCubicGram
import QG.Scalar.Laboratory.Resets.ResetComovingRows
import QG.Scalar.Laboratory.Resets.ResetPhysicalSymbol
import QG.Scalar.Laboratory.Resets.PathResetMomentBasis

/-! The finite-prefix free-energy Gram of the physical comoving reset cubic. -/

noncomputable section

open Set Submodule Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

/-- Coefficients of the installed physical shear evaluated on three
comoving white modes. -/
def comovingResetCoeff {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    (b : WhiteBasis) (i j k : ℕ) : ℝ :=
  A.A (resetDilateReal hL (b i)) (resetDilateReal hL (b j)) (resetDilateReal hL (b k))

/-- The exact maintained physical kernel supplies the uniform cubic Gram
bound on a white basis with a bounded graph projection and regular reset head. -/
theorem comovingResetGram {c : Constants} :
    ∃ C₀ > (0 : ℝ), ∀ (A : Shear c) {L : ℝ} (hL : 0 < L) (b : WhiteBasis)
      (m : ℕ) (t : ℝ) {C : ℝ} (hC : 0 ≤ C)
      (he : ∀ i : ℕ, b i ∈ whiteWeightedDomain (whiteGraphWeight c.hbar))
      (hprefix : WhitePrefixGraphBound (whiteGraphWeight c.hbar) b C)
      (hm : ∀ i < m, ∀ a : Component, Integrable (fun p : Space3 =>
        (1 + ‖p‖ ^ 2) ^ 2 * ‖Boson.frame b i p a‖ ^ 2)),
      let T := comovingResetCoeff A hL b
      let M := ∑ i ∈ Finset.range m, ‖whiteEnergyMap c.hbar ⟨b i, he i⟩‖ ^ 2
      let P := ∑ i : Fin m, ∑ a : Spins 3, resetMoment (Boson.frame b i.val) (a 0)
      ∀ n : ℕ,
        (∑ i : Fin n, ∑ j : Fin n, cylinderEnergyGram b c.hbar i j *
          ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n,
            resetMask T m i.val a.val d.val * resetMask T m j.val a.val d.val : ℝ) : ℂ)).re ≤
          18 * t ^ 2 * ((2 * C ^ 2 * (2 + c.hbar) ^ 2 + M) *
            ((Fintype.card (Spins 3) : ℝ) * resetRowCost C₀ L * P)) := by
  classical
  obtain ⟨C₀, hC₀, hphysical⟩ := resetPhysicalSymbol_exists c
  refine ⟨C₀, hC₀, fun A L hL b m t C hC he hprefix hm => ?_⟩
  dsimp only
  obtain ⟨K, hKm, _, hK, hCoeff⟩ := hphysical A
  let T := comovingResetCoeff A hL b
  let P (i : Fin m) := ∑ a : Spins 3, resetMoment (Boson.frame b i.val) (a 0)
  let D := (Fintype.card (Spins 3) : ℝ) * resetRowCost C₀ L
  let M := ∑ i ∈ Finset.range m, ‖whiteEnergyMap c.hbar ⟨b i, he i⟩‖ ^ 2
  choose u hEq hgraph hscalar using fun i : Fin m => resetComovingSlice A b hL hKm hK hCoeff
    i.val (hm i.val i.isLt)
  have hG (a : Fin m) (n : ℕ) :
      ∑ d ∈ Finset.range n, whiteGraphSize (whiteGraphWeight c.hbar) (u a d) ^ 2 ≤
        (2 + c.hbar) ^ 2 * (D * P a) := by
    simpa only [D, P, mul_assoc] using hgraph a n
  have hS (a : Fin m) (n : ℕ) :
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, T a.val j k ^ 2 ≤ D * P a := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ k ∈ Finset.range n, ‖(u a k).val‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        simpa only [hEq a, Real.norm_eq_abs, sq_abs, T, comovingResetCoeff] using
          b.orthonormal.sum_inner_products_le (s := Finset.range n) (u a k).val
      _ ≤ D * P a := by simpa only [D, P, mul_assoc] using hscalar a n
  intro n
  have h := weightedResetCubicGram_of_slices c.quantum.le b he hC hprefix T m t
    (fun i a d => A.swap₁ _ _ _) (fun i a d => A.swap₂ _ _ _)
    u hEq _ _ hG hS n
  refine h.trans_eq ?_
  change _ = 18 * t ^ 2 * ((2 * C ^ 2 * (2 + c.hbar) ^ 2 + M) * (D * ∑ i, P i))
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The reached reset directions admit one comoving basis and one reset
head, fixed before the physical cut, phase angle, and scale are chosen. -/
theorem pathReset_comovingGram {c : Constants} {l : ScalarModel.Paths.Layout} {r : ℝ}
    (R : ScalarModel.Paths.Reset l r c) :
    ∃ (b : WhiteBasis) (m : ℕ) (C₀ C : ℝ),
      0 < C₀ ∧ 0 ≤ C ∧
      (∀ i : ScalarModel.Paths.Slot,
        let V := span ℝ (b '' Iio m)
        shift (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (R.q i)) ∈ V ∧
        resetMomentum (amplitude c.hbar (ScalarModel.Paths.legLoad l r i)) ∈ V) ∧
      (∀ n : ℕ, ∀ i : Fin n, MemLp (energyMode b c.hbar i) 2 (dm 1)) ∧
      ∃ B ≥ (0 : ℝ), ∀ (A : Shear c) {L : ℝ} (hL : 0 < L) (t : ℝ) (n : ℕ),
        let T := comovingResetCoeff A hL b
        (∑ i : Fin n, ∑ j : Fin n, cylinderEnergyGram b c.hbar i j *
          ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n,
            resetMask T m i.val a.val d.val * resetMask T m j.val a.val d.val : ℝ) : ℂ)).re ≤
          B * (t ^ 2 * resetRowCost C₀ L) := by
  classical
  obtain ⟨b, m, C, hR, he, hm, hC, hprefix⟩ := pathReset_dyadicWhiteBasis_withMoments R
  obtain ⟨C₀, hC₀, hbound⟩ := comovingResetGram (c := c)
  refine ⟨b, m, C₀, C, hC₀, hC, hR,
    fun n i => energyMode_memLp_of_whiteGraph c.quantum.le b i (he i.val), ?_⟩
  let M := ∑ i ∈ Finset.range m, ‖whiteEnergyMap c.hbar ⟨b i, he i⟩‖ ^ 2
  let P := ∑ i : Fin m, ∑ a : Spins 3, resetMoment (Boson.frame b i.val) (a 0)
  let N : ℝ := Fintype.card (Spins 3)
  refine ⟨18 * (2 * C ^ 2 * (2 + c.hbar) ^ 2 + M) * N * P, ?_, ?_⟩
  · have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => by positivity
    have hN : 0 ≤ N := by dsimp [N]; positivity
    positivity
  intro A L hL t n
  exact (hbound A hL b m t hC he hprefix hm n).trans_eq (by
    change 18 * t ^ 2 * ((2 * C ^ 2 * (2 + c.hbar) ^ 2 + M) *
      (N * resetRowCost C₀ L * P)) = _
    ring)

end QG.Scalar.Laboratory
