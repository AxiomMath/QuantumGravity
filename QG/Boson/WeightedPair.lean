import QG.Boson.WeightedPair.Pointwise
import QG.Boson.PlaneSquare

/-! Uniform square integrability and the Bessel estimate for two removed legs. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Boson
open ScalarModel Recognition WeightedPair

private theorem firstLeg_removedSymbol (a : Component) (K : Shell 3 → ℂ) (f : Amp) :
    firstLeg a (removedSymbol K) f = weightedPairKernel a K f := by
  funext p
  have he : -(-p.1 - p.2) - p.1 = p.2 := by abel
  change K ![-p.1 - p.2, p.1, -(-p.1 - p.2) - p.1] * removalWeight p.1 *
      removalWeight (-(-p.1 - p.2) - p.1) * f (-p.1 - p.2) a =
    K ![-p.1 - p.2, p.1, p.2] * f (-p.1 - p.2) a * removalWeight p.1 * removalWeight p.2
  rw [he]
  ring

private theorem productSq_plane (A B : Space3 → ℝ) (hA : Integrable A) (hB : Integrable B)
    (i : Fin 3) (hi : i ≠ 2) :
    Integrable (fun p => A (planeTriple p i) * B (planeTriple p 2)) ∧
      (∫ p, A (planeTriple p i) * B (planeTriple p 2)) = (∫ k, A k) * ∫ k, B k := by
  let G (p : Space3 × Space3) := A p.1 * B p.2
  have hG : Integrable G := hA.mul_prod hB
  have hT := plane_pair i 2 hi
  refine ⟨hT.integrable_comp_of_integrable hG, ?_⟩
  calc
    _ = ∫ p, G p := plane_integral_comp hT hG.aestronglyMeasurable
    _ = _ := integral_prod_mul A B

private def pairBoundConstant (C : ℝ) : ℝ :=
  (18 * C) ^ 2 * (2 * ∫ k, radialPair k ^ 2) + 1

private theorem pairBoundConstant_pos (C : ℝ) : 0 < pairBoundConstant C := by
  unfold pairBoundConstant
  have h : 0 ≤ ∫ k, radialPair k ^ 2 := integral_nonneg fun _ => sq_nonneg _
  positivity

private theorem weightedPairKernel_mem_bound (C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    {K : Shell 3 → ℂ} (hKm : Measurable K) (hK : ∀ k i, ‖K k‖ ≤ C * shellMajorant n (k i))
    {f : Amp} (hf : Amplitude f) (hwf : Amplitude (weightAmp (labelWeight 0) f))
    (a : Component) :
    MemLp (weightedPairKernel a K f) 2 volume ∧
      (∫ p, ‖weightedPairKernel a K f p‖ ^ 2) ≤
        pairBoundConstant C * normAmp (weightAmp (labelWeight 0) f) ^ 2 := by
  let A : Space3 → ℝ := fun k => radialPair k ^ 2
  let B : Space3 → ℝ := fun k => ‖weightAmp (labelWeight 0) f k a‖ ^ 2
  let G (p : Space3 × Space3) := (18 * C) ^ 2 *
    (A (planeTriple p 0) * B (planeTriple p 2) + A (planeTriple p 1) * B (planeTriple p 2))
  have hA : Integrable A :=
    (memLp_two_iff_integrable_sq radialPair_mem.aestronglyMeasurable).mp radialPair_mem
  have hB : Integrable B := sqInt (hwf.1 a)
  obtain ⟨h0, hI0⟩ := productSq_plane A B hA hB 0 (by decide)
  obtain ⟨h1, hI1⟩ := productSq_plane A B hA hB 1 (by decide)
  have hG : Integrable G := (h0.add h1).const_mul _
  have he : (∫ p, G p) =
      (18 * C) ^ 2 * ((∫ k, A k) * (∫ k, B k) + (∫ k, A k) * (∫ k, B k)) := by
    unfold G
    rw [integral_const_mul, integral_add h0 h1, hI0, hI1]
  have hF := firstLeg_meas a (measurable_removedSymbol hKm) hf
  rw [firstLeg_removedSymbol] at hF
  have hdom (p : Space3 × Space3) : ‖weightedPairKernel a K f p‖ ^ 2 ≤ G p :=
    weightedPairKernel_sq_le C hC n hK f a p
  have hi : MemLp (weightedPairKernel a K f) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hF]
    refine hG.mono' (hF.norm.pow 2) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom p
  refine ⟨hi, (integral_mono (sqInt hi) hG hdom).trans ?_⟩
  let J := (18 * C) ^ 2 * (2 * ∫ k, A k)
  have hJ : 0 ≤ J := by
    have hAA : 0 ≤ ∫ k, A k := integral_nonneg fun _ => sq_nonneg _
    unfold J
    positivity
  calc
    _ = J * ∫ k, B k := by rw [he]; unfold J; ring
    _ ≤ J * normAmp (weightAmp (labelWeight 0) f) ^ 2 :=
      mul_le_mul_of_nonneg_left (component_sq_le a hwf) hJ
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      change J ≤ J + 1
      linarith

/-- The two removal weights preserve square summability on the plane, with
one input label weight and a constant independent of the first dyadic. -/
theorem weightedPair_bound (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (K : Shell 3 → ℂ), Measurable K →
      (∀ k i, ‖K k‖ ≤ C * shellMajorant n (k i)) →
      ∀ (f : Amp), Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
      ∀ a : Component, MemLp (weightedPairKernel a K f) 2 volume ∧
        (∫ p, ‖weightedPairKernel a K f p‖ ^ 2) ≤
          D * normAmp (weightAmp (labelWeight 0) f) ^ 2 ∧
        ∀ (b d : Component) (e : ℕ → Amp), RealFrame e →
          Summable (fun ij : ℕ × ℕ =>
            ‖∫ p, spinTriple a b d (removedSymbol K) f (e ij.1) (e ij.2) p‖ ^ 2) ∧
          (∑' ij : ℕ × ℕ,
            ‖∫ p, spinTriple a b d (removedSymbol K) f (e ij.1) (e ij.2) p‖ ^ 2) ≤
            D * normAmp (weightAmp (labelWeight 0) f) ^ 2 := by
  refine ⟨pairBoundConstant C, pairBoundConstant_pos C, fun n K hKm hK f hf hwf a => ?_⟩
  obtain ⟨hm, hb⟩ := weightedPairKernel_mem_bound C hC.le n hKm hK hf hwf a
  refine ⟨hm, hb, fun b d e he => ?_⟩
  have hfirst : MemLp (firstLeg a (removedSymbol K) f) 2 volume := by
    rwa [firstLeg_removedSymbol]
  obtain ⟨hs, hsum⟩ := spinTriple_hs_of_firstLeg a b d he hfirst
  rw [firstLeg_removedSymbol] at hsum
  exact ⟨hs, hsum.trans hb⟩

end QG.Boson
