import QG.Scalar.Fields.Returns.Closing.RareReturnWickControl

/-! Realizing an already weighted pair kernel in the shifted energy graphs. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Boson.Removal

open ScalarModel
open private realPlane_memLp realPlane_square_le from QG.Boson.Removal.Pair.Plane
open private phasedPlane cost_phasedPlane phasedPlane_eval legValue from QG.Boson.Removal.Pair

private theorem cost_realPlane (m : ℕ) (K : MomentumPair → ℂ) :
    costPlane m (realPlane K) = realPlane (costPlane m K) := by
  funext p
  simp only [costPlane, realPlane, map_mul, Complex.conj_ofReal, reflectPair_apply,
    norm_reflectLeg, removalWeight_reflectLeg]
  ring

private theorem weighted_pairLift {d e : ℕ} (h : d + e = 2) (m : ℕ) (r s : Bool)
    (a b : Component) {K : MomentumPair → ℂ} (hK : MemLp K 2 volume)
    (hw : MemLp (costPlane m K) 2 volume) :
    let L := pairLift h a b (phasedPlane r s a b K)
    MemLp L 2 ((dm d).prod (dm e)) ∧ MemLp (costly m L) 2 ((dm d).prod (dm e)) ∧
      (∫ p, ‖costly m L p‖ ^ 2 ∂(dm d).prod (dm e)) ≤ ∫ p, ‖costPlane m K p‖ ^ 2 := by
  have h₀ := ((realPlane_memLp hK).comp_measurePreserving (reflectPair_preserving r s)).mul_const
    (legPhase r a) |>.mul_const (legPhase s b)
  dsimp only
  refine ⟨pairLift_memLp h a b h₀, ?_, ?_⟩
  · rw [costly_pairLift, cost_phasedPlane, cost_realPlane]
    exact pairLift_memLp h a b (((realPlane_memLp hw).comp_measurePreserving
      (reflectPair_preserving r s)).mul_const (legPhase r a) |>.mul_const (legPhase s b))
  · rw [costly_pairLift, pairLift_normSq]
    simp only [cost_phasedPlane, cost_realPlane, norm_mul, norm_legPhase, mul_one]
    rw [(reflectPair_preserving r s).integral_comp' (fun p => ‖realPlane (costPlane m K) p‖ ^ 2)]
    exact realPlane_square_le hw

/-- The normal-order graph estimates accept a direct cost bound on a pair
kernel without any fixed spectral support radius. -/
theorem realizes_weighted_plane {H : Hilbert} (S : Sectors H) {h s : ℝ}
    (hh : 0 < h) (hs : 0 ≤ s) (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m))
    (hw : InverseWaves S (leg h s) G) (m : ℕ) :
    ∃ C > 0, ∀ (a b : Component) (K : MomentumPair → ℂ) (D : ℝ), 0 ≤ D →
      MemLp K 2 volume → MemLp (costPlane (m + 1) K) 2 volume →
      (∫ p, ‖costPlane (m + 1) K p‖ ^ 2) ≤ D ^ 2 →
      let W (u v : realFrameSpace) : ℂ := ((∫ p, K p * frameRep u p.1 a *
        frameRep v p.2 b).re : ℂ)
      Realizes S G m (fun u v => W u u + -2 * W u v + W v v) (C * D) := by
  obtain ⟨C, hC, hKernel⟩ := realizes_kernel S hh hs G hG hw m
  refine ⟨4 * C, by positivity, fun a b K D hD hK hCost hNorm => ?_⟩
  let K20 := pairLift (d := 2) (e := 0) rfl a b (phasedPlane true true a b K)
  let K11 := pairLift (d := 1) (e := 1) rfl a b (phasedPlane true false a b K)
  let K02 := pairLift (d := 0) (e := 2) rfl a b (phasedPlane false false a b K)
  obtain ⟨h20, hc20, hn20⟩ := weighted_pairLift (d := 2) (e := 0) rfl (m+1) true true a b hK hCost
  obtain ⟨h11, hc11, hn11⟩ := weighted_pairLift (d := 1) (e := 1) rfl (m+1) true false a b hK hCost
  obtain ⟨h02, hc02, hn02⟩ := weighted_pairLift (d := 0) (e := 2) rfl (m+1) false false a b hK hCost
  have r20 := hKernel (show 2 + 0 ≤ 2 by decide) K20 hD h20 hc20 (hn20.trans hNorm)
  have r11 := hKernel (show 1 + 1 ≤ 2 by decide) K11 hD h11 hc11 (hn11.trans hNorm)
  have r02 := hKernel (show 0 + 2 ≤ 2 by decide) K02 hD h02 hc02 (hn02.trans hNorm)
  let W (u v : realFrameSpace) : ℂ := ((∫ p, K p * frameRep u p.1 a * frameRep v p.2 b).re : ℂ)
  have e20 (u v : realFrameSpace) : symbol K20 (configuration u) (configuration v) = W u u := by
    simp only [K20, symbol_pairLift, pairJoin_symm_20]
    simpa [W, legValue, modeProd, Fin.prod_univ_two, mul_assoc] using phasedPlane_eval true true a b hK u u
  have e11 (u v : realFrameSpace) : symbol K11 (configuration u) (configuration v) = W u v := by
    simp only [K11, symbol_pairLift, pairJoin_symm_11]
    simpa [W, legValue, modeProd, Fin.prod_univ_one] using phasedPlane_eval true false a b hK u v
  have e02 (u v : realFrameSpace) : symbol K02 (configuration u) (configuration v) = W v v := by
    simp only [K02, symbol_pairLift, pairJoin_symm_02]
    simpa [W, legValue, modeProd, Fin.prod_univ_two, ← mul_assoc] using phasedPlane_eval false false a b hK v v
  convert (r20.add (r11.smul (-2))).add r02 using 1
  · funext u v
    rw [e20, e11, e02]
  · simp only [norm_neg, Complex.norm_ofNat]
    ring

end QG.Boson.Removal

namespace QG.Boson.WickForm

open ScalarModel Removal

set_option maxHeartbeats 800000 in

/-- A centered quadratic inherits graph bounds directly from all its weighted
two-leg momentum kernels on the ordinary energy scale. -/
theorem graphControl_of_weighted_planes {H : Hilbert} {h : ℝ} (hh : 0 < h)
    (S : Sectors H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧ ∀ (B : WhiteBasis) (P : WickForm) (K : Spins 3 → MomentumPair → ℂ)
      (D : ℕ → ℝ), P.L = 0 → P.r = 0 → (∀ m, 0 ≤ D m) →
      (∀ u v, P.B u v = ∑ i : Spins 3,
        (∫ p, K i p * frameRep u p.1 (i 1) * frameRep v p.2 (i 2)).re) →
      (∀ i, MemLp (K i) 2 volume) → (∀ m i, MemLp (costPlane (m+1) (K i)) 2 volume) →
      (∀ m i, (∫ p, ‖costPlane (m+1) (K i) p‖ ^ 2) ≤ (D m)^2) →
      P.GraphControl S B (S.fock h).energy (fun m => C m * D m) := by
  let E := (S.fock h).energy
  let G := graphInverse E
  have hE := S.energyScale hh
  obtain ⟨s, hs, hw⟩ := hE.inverse
  choose C hC hReal using fun m => realizes_weighted_plane S hh hs G
    (graphInverse_self hE.nonnegative) hw m
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun m => n * C m, fun m => mul_pos hn (hC m), ?_⟩
  intro B P K D hLin hr hD hEval hK hw hCost m
  let W (i : Spins 3) (u v : realFrameSpace) : ℂ := ((∫ p, K i p * frameRep u p.1 (i 1) *
    frameRep v p.2 (i 2)).re : ℂ)
  have hsum (u v : realFrameSpace) : (∑ i, W i u v) = (P.B u v : ℂ) := by
    rw [hEval u v, Complex.ofReal_sum]
  have hR : Realizes S G m (fun u v => ∑ i : Spins 3, (W i u u + -2 * W i u v + W i v v))
      (∑ _ : Spins 3, C m * D m) := by
    apply realizes_sum
    intro i
    exact hReal m (i 1) (i 2) (K i) (D m) (hD m) (hK i) (hw m i) (hCost m i)
  have hR' := hR.smul (-1)
  simp only [Finset.sum_const, nsmul_eq_mul, norm_neg, norm_one, one_mul] at hR'
  rw [← mul_assoc] at hR'
  have hSymbol (u v : realFrameSpace) :
      (P.r : ℂ) - Complex.I * P.L (v-u) - P.B (v-u) (v-u) =
        -1 * ∑ i : Spins 3, (W i u u + -2 * W i u v + W i v v) := by
    simp only [hr, hLin, zero_apply, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub,
      Finset.sum_add_distrib, ← Finset.mul_sum, hsum, map_sub, sub_apply]
    rw [P.symm v u]
    push_cast
    ring
  refine extend_realization (X := P.stoneSpectrum S B) hh hE.nonnegative (hE.core zero_le_one) hR' ?_
  intro v
  obtain ⟨y, hy, hCoeff⟩ := P.coherent_graph S B v
  refine ⟨y, hy, fun u => ?_⟩
  rw [hCoeff, hSymbol]

end QG.Boson.WickForm
