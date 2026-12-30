import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedFlow
import QG.Scalar.Geometry.Radial.Evolution.RadialBandTaper

/-! The signed physical band equation on its actual annulus. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

open private mulAmp mulPhase_apply coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private const_of_zero_deriv from QG.Scalar.Geometry.Flow.CutFlow

/-- The two-sided path has the same lower support as its initial and output taper. -/
theorem radial_band_flow_of_loss_one_at_order (q : ℕ) {L : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-T-1) (T+1)))
    (hB : ∀ s ∈ Icc (-T-1) (T+1), ‖B s‖ ≤ C)
    (hL : ∀ s ∈ Icc (-T-1) (T+1), ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates (q+1) y) = coordinates q (L s y))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : Amp} (hx : X 0 x) :
    let χ := radialBandTaper a b
    ∃ cap : ℕ, ∃ u : ℝ → Amp, u 0 =ᵐ[volume] weightedAmp x χ ∧
      (∀ s, SmoothEnergy (u s) ∧ energyCutoff cap (u s) = u s) ∧
      ∀ s ∈ Icc (-T) T,
        (∀ᵐ k ∂volume, ‖k‖ < a → u s k = 0) ∧
        ∀ m, HasDerivAt (fun r => coordinates m (u r))
          (coordinates m (weightedAmp (L s (weightedAmp (u s) χ)) χ)) s := by
  intro χ
  obtain ⟨cap, hcap⟩ := exists_nat_ge (2*b)
  have hzero (k : Space3) (hk : k ∉ ball (0 : Space3) (cap : ℝ)) : χ k = 0 :=
    radialBandTaper_zero_high a hb (hcap.trans (le_of_not_gt (fun h => hk (mem_ball_zero_iff.mpr h))))
  let S := radialHighRegularizerOfSymbol cap χ
    (radialBandTaper_smooth a b).continuous.measurable (radialBandTaper_mem a b) hzero
  have hS (y : Amp) : S.amp y = weightedAmp y χ := radialHighRegularizerOfSymbol_amp _ _ _ _ _ _
  obtain ⟨u, hStart, hu, hEq⟩ := radial_tapered_flow_at_order q B hT hC hBc hB hL S hx
  let d : Space3 → ℂ := (ball (0 : Space3) a).indicator (fun _ => 1)
  have hd : Measurable d := measurable_const.indicator measurableSet_ball
  have hd₁ (k : Space3) : ‖d k‖ ≤ 1 := by
    by_cases hk : k ∈ ball (0 : Space3) a <;> simp [d,hk]
  let Q := mulPhase hd hd₁
  have hKill (y : Amp) (hy : X 0 (S.amp y)) : Q (coordinates 0 (S.amp y)) = 0 := by
    change mulPhase hd hd₁ (coordinates 0 (S.amp y)) = _
    rw [mulPhase_apply hd hd₁ hy]
    have he : mulAmp d (S.amp y) = 0 := by
      funext k i
      by_cases hk : k ∈ ball (0 : Space3) a
      · have hf := radialBandTaper_zero_low ha b (mem_ball_zero_iff.mp hk).le
        simp [mulAmp,hS,weightedAmp,show χ k = 0 from hf]
      · simp [mulAmp,d,hk]
    rw [he,coordinates_zero]
  have hCut0 : Q (coordinates 0 (u 0)) = 0 := by
    rw [SmallBranch.coordinates_congr ((hu 0).1 0) ((S.supported hx).1 0) hStart]
    exact hKill x ((S.supported hx).1 0)
  have hDer0 (s : ℝ) (hs : s ∈ Icc (-T) T) :
      HasDerivAt (fun r => Q (coordinates 0 (u r))) 0 s := by
    have hs' : s ∈ Icc (-T-1) (T+1) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hY := (S.supported ((hu s).1 0)).1
    have hX := (S.supported ((hL s hs' _ hY).1 0)).1 0
    exact (Q.hasFDerivAt.comp_hasDerivAt s (hEq s hs 0)).congr_deriv
      (hKill _ hX)
  refine ⟨cap,u,?_,hu,fun s hs => ⟨?_,?_⟩⟩
  · simpa only [hS] using hStart
  · have he := (const_of_zero_deriv (convex_Icc (-T) T) hDer0
      (show (0 : ℝ) ∈ Icc (-T) T from ⟨neg_nonpos.mpr hT,hT⟩) hs).trans hCut0
    change mulPhase hd hd₁ (coordinates 0 (u s)) = 0 at he
    have hi (i : Component) : ∀ᵐ k ∂volume, ‖k‖ < a → u s k i = 0 := by
      have hq := mulPhase_ae hd hd₁ (coordinates 0 (u s)) i
      rw [he,Pi.zero_apply] at hq
      filter_upwards [hq,Lp.coeFn_zero (α := Space3) (E := ℂ) (p := 2) (μ := volume),
        coordinates_ae ((hu s).1 0) i] with k hq hk hu hlow
      rw [hk,hu,show d k = 1 from indicator_of_mem (mem_ball_zero_iff.mpr hlow) _,
        one_mul,xWeight,weightedAmp,pow_zero,one_smul] at hq
      exact hq.symm
    filter_upwards [ae_all_iff.mpr hi] with k hk hlow
    exact funext fun i => hk i hlow
  · intro m
    simpa only [hS] using hEq s hs m

/-- Order-zero version of the signed band-flow construction. -/
theorem radial_band_flow_of_loss_one {L : ℝ → Amp → Amp} (B : ℝ → Phase →L[ℝ] Phase)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B s p) (Icc (-T-1) (T+1)))
    (hB : ∀ s ∈ Icc (-T-1) (T+1), ‖B s‖ ≤ C)
    (hL : ∀ s ∈ Icc (-T-1) (T+1), ∀ y, SmoothEnergy y →
      SmoothEnergy (L s y) ∧ B s (coordinates 1 y) = coordinates 0 (L s y))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x : Amp} (hx : X 0 x) :
    let χ := radialBandTaper a b
    ∃ cap : ℕ, ∃ u : ℝ → Amp, u 0 =ᵐ[volume] weightedAmp x χ ∧
      (∀ s, SmoothEnergy (u s) ∧ energyCutoff cap (u s) = u s) ∧
      ∀ s ∈ Icc (-T) T,
        (∀ᵐ k ∂volume, ‖k‖ < a → u s k = 0) ∧
        ∀ m, HasDerivAt (fun r => coordinates m (u r))
          (coordinates m (weightedAmp (L s (weightedAmp (u s) χ)) χ)) s :=
  radial_band_flow_of_loss_one_at_order 0 B hT hC hBc hB hL ha hb hx

end QG.Scalar.Geometry.Dirichlet
