import QG.Scalar.Measurements.NullFaces.Operators.FaceWickCubic
import QG.Scalar.Measurements.NullFaces.Operators.FaceHighBandPairs

/-! The cubic of the native high-band writer on the original real white slots. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

private theorem faceHighBandSymbol_permutation {h : Space3 → ℝ} (R L : ℝ)
    {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ k a (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (a ∘ σ) = K k a)
    (k : Shell 3) (a : Spins 3) (σ : Equiv.Perm (Fin 3)) :
    faceHighBandSymbol h R L K (k ∘ σ) (a ∘ σ) = faceHighBandSymbol h R L K k a := by
  have hP : (∀ i, R < h ((k ∘ σ) i)) ↔ ∀ i, R < h (k i) :=
    ⟨fun f i => by simpa using f (σ.symm i), fun f i => f (σ i)⟩
  simp only [faceHighBandSymbol, hP, resetComovingSymbol]
  rw [show (fun i => L⁻¹ • (k ∘ σ) i) = (fun i => L⁻¹ • k i) ∘ σ from rfl, hK]

private theorem faceHighBandSymbol_majorant (cut : ShearCut) {C L : ℝ}
    (hC : 0 ≤ C) (hL : 0 < L) {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio cut k)
    (h : Space3 → ℝ) (R : ℝ) :
    ∃ M : Space3 → ℝ, MemLp M 2 volume ∧ ∀ k a i, ‖faceHighBandSymbol h R L K k a‖ ≤ M (k i) := by
  obtain ⟨D, hD, hDyadic⟩ := dyadic_bound
  let b (k : Space3) := shellMajorant cut.first (L⁻¹ • k)
  let E := 6 * (1 / Real.sqrt (L ^ 3)) * (C * D)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hb : MemLp b 2 volume := by
    change MemLp (shellMajorant cut.first ∘ fun k : Space3 => L⁻¹ • k) 2 volume
    apply MemLp.comp_of_map _ (measurable_const_smul L⁻¹).aemeasurable
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hL.ne')]
    exact (shellMajorant_mem cut.first).smul_measure ENNReal.ofReal_ne_top
  refine ⟨fun k => E * b k, hb.const_mul E, fun k a i => ?_⟩
  have hKb := (hK (fun j => L⁻¹ • k j) a).trans
    (mul_le_mul_of_nonneg_left (hDyadic cut (fun j => L⁻¹ • k j) i) hC)
  by_cases hk : ∀ j, R < h (k j)
  · simp only [faceHighBandSymbol, ite_eq_left hk, resetComovingSymbol, norm_mul,
      Complex.norm_real]
    rw [show ‖(6 : ℂ)‖ = 6 by norm_num, Real.norm_of_nonneg (by positivity)]
    dsimp only [E, b]
    calc
      _ ≤ 6 * (1 / Real.sqrt (L ^ 3) * (C * (D * shellMajorant cut.first (L⁻¹ • k i)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKb (by positivity)) (by norm_num)
      _ = _ := by ring
  · rw [faceHighBandSymbol, ite_eq_right hk, norm_zero]
    exact mul_nonneg hE (shellMajorant_nonneg cut.first _)

set_option maxHeartbeats 1000000 in
/-- The primitive used in the right multiplier is the projection of the
original physical primitive in every white slot. Its first contraction
has a square sum on every white frame. -/
theorem faceProjectedWickCubic {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    {K : Shell 3 → Spins 3 → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hKm : ∀ a, Measurable fun k => K k a)
    (hKs : ∀ k a (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (a ∘ σ) = K k a)
    (hKb : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio A.cut k)
    (hK : ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep u) (frameRep v) (frameRep w) p).re)
    {h : Space3 → ℝ} (hm : Measurable h) (he : ∀ k, h (-k) = h k) (R : ℝ) :
    ∃ a : FaceWickCubic, ∀ u v w,
      a.A u v w = A.A (resetDilateReal hL (faceHighBandWhite hm he R u))
        (resetDilateReal hL (faceHighBandWhite hm he R v))
        (resetDilateReal hL (faceHighBandWhite hm he R w)) := by
  obtain ⟨M, hM, hBound⟩ := faceHighBandSymbol_majorant A.cut hC hL hKb h R
  obtain ⟨T, hT, h₁, h₂, hs⟩ := spin_form
    (fun a => faceHighBandSymbol_measurable hm R L (hKm a))
    (faceHighBandSymbol_permutation R L hKs) hM hBound
  let D := (Fintype.card (Spins 3) : ℝ)^2 * (∫ k, M k ^ 2)
  let q : ℝ := 1 / 6
  have hA (u v w : realFrameSpace) : ((q • T) u v) w = q * T u v w := rfl
  let V : WhiteTrilinear := q • T
  have hV (u v w : realFrameSpace) : V u v w = q * T u v w := hA u v w
  have hV₁ (u v w : realFrameSpace) : V u v w = V v u w :=
    (hV u v w).trans ((congrArg (q * ·) (h₁ u v w)).trans (hV v u w).symm)
  have hV₂ (u v w : realFrameSpace) : V u v w = V u w v :=
    (hV u v w).trans ((congrArg (q * ·) (h₂ u v w)).trans (hV u w v).symm)
  refine ⟨⟨V, hV₁, hV₂, q ^ 2 * D, ?_⟩, ?_⟩
  · intro b u
    have h := hs b u
    change Summable (fun ij : ℕ × ℕ => T u (b ij.1) (b ij.2) ^ 2) ∧
      (∑' ij : ℕ × ℕ, T u (b ij.1) (b ij.2) ^ 2) ≤ D * ‖u‖ ^ 2 at h
    simp only [hV, mul_pow, tsum_mul_left, mul_assoc]
    exact ⟨h.1.mul_left _, mul_le_mul_of_nonneg_left h.2 (sq_nonneg q)⟩
  · intro u v w
    change V u v w = _
    rw [hV]
    have ht : T u v w = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => faceHighBandSymbol h R L K k a) (frameRep u) (frameRep v) (frameRep w) p).re :=
      hT u v w
    rw [ht, faceHighBandSymbol_trilinear A hL hK hm he R]
    dsimp [q]
    ring

end QG.Scalar.Laboratory
