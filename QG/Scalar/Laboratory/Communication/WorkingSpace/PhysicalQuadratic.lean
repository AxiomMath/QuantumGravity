import QG.Scalar.Laboratory.Communication.WorkingSpace.PhysicalPlaneCost
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisLabels
import QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph

/-! On the physical graph the two removal weights cost at most one
power of the dilation. This cancels the inverse scale in the outgoing
plane estimate. The remaining price is polynomial in the dyad. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson Removal Fields
open private integral_firstLeg from QG.Boson.Removal.Spin
open private areaAmp_component_sq_le areaWick_costPlane_memLp
  from QG.Scalar.Measurements.Area.Modular.AreaWickQuadraticGraph

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Hilbert} {c : Constants}

def quadraticLoad (C : ℕ → ℝ) (L : ℝ) (f : Amp) (m : ℕ) : ℝ :=
  C m * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5)) *
    normAmp (weightAmp (labelWeight (2*(m+1)+1)) f)

/-- The same realized quadratic symbol serves the Stone insertion and
the unitary propagation. Its input moment is taken before dilation. -/
theorem physical_quadratic_realizes (A : Shear c) (S : Sectors H) :
    ∃ C : ℕ → ℝ, (∀ m, 0 < C m) ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f → WeightedLabel f →
      ∀ m, Realizes S (graphInverse (S.jointEnergy c.hbar 1)) m
        (fun u v => (A.A (shift (dilate L f)) (v-u) (v-u) : ℂ)) (quadraticLoad C L f m) := by
  have hE := S.jointScale c.quantum zero_le_one
  obtain ⟨s, hs, hw⟩ := hE.inverse
  let G := graphInverse (S.jointEnergy c.hbar 1)
  choose C hC hReal using fun m => realizes_weighted_plane S c.quantum hs G
    (graphInverse_self hE.nonnegative) hw m
  obtain ⟨J, K, hJ, hMeas, _, hKernel, _, hZero, hEval⟩ := rareReturn_supported_shear A
  let D (m : ℕ) : ℝ := 24576 * Real.pi * J^2 * (16 * (2 : ℝ)^(4*m) * (4+(2*m+5 : ℕ))^(2*m+5))
  have hD (m : ℕ) : 0 < D m := by dsimp [D]; positivity [Real.pi_pos]
  let n : ℝ := Fintype.card (Spins 3)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun m => 2 * n * C m * Real.sqrt (D (m+1)), fun m => by positivity [hC m, hD (m+1)], ?_⟩
  intro L hL f hf hfW m
  let d := shift (dilate L f)
  have hL₀ := zero_lt_one.trans_le hL
  let a := dilate L⁻¹ (frameRep d)
  have ha : Amplitude a := dilate_valid (inv_pos.mpr hL₀) (frameRep_real d).1
  let F (i : Spins 3) := firstLeg (i 0) (fun k => K k i) (frameRep d)
  let W (i : Spins 3) (u v : realFrameSpace) : ℂ := ((∫ p, F i p * frameRep u p.1 (i 1) *
    frameRep v p.2 (i 2)).re : ℂ)
  have hSum (u v : realFrameSpace) : (∑ i, W i u v) = (A.A d u v : ℂ) := by
    rw [hEval, Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [W, F, integral_firstLeg]
  let R := Real.sqrt (D (m+1)) * Real.sqrt ((1 + Real.log L)^(2*(m+1)+5))
  let M := normAmp (weightAmp (labelWeight (2*(m+1)+1)) f)
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  obtain ⟨hAWeight, hAWeightNorm⟩ := QG.Scalar.Laboratory.areaWick_comoving_shift_labelWeight hL₀ hf _ (hfW (2*(m+1)+1))
  have hR₂ : R^2 = D (m+1) * (1 + Real.log L)^(2*(m+1)+5) := by
    dsimp only [R]
    rw [mul_pow, Real.sq_sqrt (hD _).le, Real.sq_sqrt (by positivity [Real.log_nonneg hL])]
  have hW (i : Spins 3) : Realizes S G m
      (fun u v => W i u u + -2 * W i u v + W i v v) (C m * (2 * R * M)) := by
    obtain ⟨hi, hb⟩ := QG.Scalar.Laboratory.areaWick_outgoing_removal_bound A.cut hJ.le hMeas hKernel hZero
      hL ha (m+1) hAWeight i
    obtain ⟨hCost, hPrice⟩ := firstLeg_physical_costPlane hL (m+1) (i 0) (hMeas i) (frameRep_real d).1 hi
    refine hReal m (i 1) (i 2) (F i) (2*R*M) (by positivity) ?_ hCost ?_
    · exact areaWick_costPlane_memLp (firstLeg_meas _ (hMeas i) (frameRep_real d).1) hCost
    · refine hPrice.trans ((mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans ?_)
      rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hL₀.ne'), ← hR₂]
      have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hAWeightNorm 2
      refine (mul_le_mul_of_nonneg_left ((areaAmp_component_sq_le hAWeight (i 0)).trans hSq)
        (sq_nonneg R)).trans_eq ?_
      dsimp only [M]
      ring
  have h := realizes_sum (fun i : Spins 3 => hW i)
  have hSymbol (u v : realFrameSpace) :
      (∑ i, (W i u u + -2 * W i u v + W i v v)) = (A.A d (v-u) (v-u) : ℂ) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSum, map_sub, sub_apply]
    rw [A.swap₂ d v u]
    push_cast
    ring
  simp only [hSymbol, Finset.sum_const, nsmul_eq_mul] at h
  change Realizes S G m _ (n * (C m * (2 * R * M))) at h
  convert h using 1
  unfold quadraticLoad R M
  ring

end QG.Scalar.Measurements.Laboratory
