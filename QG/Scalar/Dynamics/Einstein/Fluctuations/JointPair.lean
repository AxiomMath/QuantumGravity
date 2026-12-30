import QG.Scalar.Dynamics.Einstein.Fluctuations.JointPairRemoval
import QG.Boson.Scale
import QG.Boson.Removal.Pair

/-! Two-leg polynomial momentum costs on the joint energy and occupation graph. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open QG.ScalarModel QG.Boson QG.Boson.Removal QG.Spectral
open QG.Scalar.Measurements.Laboratory
open private joint_pair_realizes_kernel from QG.Scalar.Dynamics.Einstein.Fluctuations.JointPairRemoval
open private Sectors.inverse_waves from QG.Boson.Scale
open private realPlane_memLp realPlane_square_le from QG.Boson.Removal.Pair.Plane
open private phasedPlane phasedPlane_eval legValue from QG.Boson.Removal.Pair
open private castModes momenta spinLift spinSet from QG.Boson.Removal.Pair.Lift

/-- The ordinary polynomial weight on each retained momentum leg. -/
def jointPlaneCost (m : ℕ) (K : MomentumPair → ℂ) (p : MomentumPair) : ℂ :=
  K p * (jointLabelWeight m p.1 : ℂ) * (jointLabelWeight m p.2 : ℂ)

private theorem jointCost_pairJoin {d e : ℕ} (h : d + e = 2) (m : ℕ)
    (p : Modes d × Modes e) :
    jointCost m (pairJoin h p) = jointCost m p.1 * jointCost m p.2 := by
  have hcast {n k : ℕ} (hk : n = k) (x : Modes n) :
      jointCost m (castModes hk x) = jointCost m x := by
    subst k
    rfl
  change jointCost m (castModes h (joinEquiv d e p)) = _
  rw [hcast, joinEquiv_apply]
  simp only [jointCost, join, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem jointCost_momenta (m : ℕ) (x : Modes 2) :
    jointCost m x = jointLabelWeight m (momenta x.1).1 * jointLabelWeight m (momenta x.1).2 := by
  simp only [jointCost, Fin.prod_univ_two]
  rfl

private theorem jointCostly_pairLift {d e : ℕ} (h : d + e = 2) (a b : Component)
    (m : ℕ) (L : MomentumPair → ℂ) :
    jointCostly m (pairLift h a b L) = pairLift h a b (jointPlaneCost m L) := by
  funext p
  change spinLift a b L (pairJoin h p) * (jointCost m p.1 : ℂ) * (jointCost m p.2 : ℂ) =
    spinLift a b (jointPlaneCost m L) (pairJoin h p)
  rw [mul_assoc, ← Complex.ofReal_mul, ← jointCost_pairJoin h m p, jointCost_momenta]
  unfold spinLift
  by_cases hp : pairJoin h p ∈ spinSet a b
  · simp only [Set.indicator_of_mem hp, jointPlaneCost, Complex.ofReal_mul]
    ring
  · simp only [Set.indicator_of_notMem hp, zero_mul]

private theorem jointPlaneCost_label_reflect (m : ℕ) (r : Bool) (k : Space3) :
    jointLabelWeight m (reflectLeg r k) = jointLabelWeight m k := by
  simp only [jointLabelWeight, norm_reflectLeg]

private theorem jointPlaneCost_realPlane (m : ℕ) (K : MomentumPair → ℂ) :
    jointPlaneCost m (realPlane K) = realPlane (jointPlaneCost m K) := by
  funext p
  simp only [jointPlaneCost, realPlane, map_mul, Complex.conj_ofReal, reflectPair_apply,
    jointPlaneCost_label_reflect]
  ring

private theorem jointPlaneCost_phasedPlane (m : ℕ) (r s : Bool) (a b : Component)
    (K : MomentumPair → ℂ) :
    jointPlaneCost m (phasedPlane r s a b K) =
      fun p => realPlane (jointPlaneCost m K) (reflectPair r s p) * legPhase r a * legPhase s b := by
  funext p
  rw [← jointPlaneCost_realPlane]
  simp only [jointPlaneCost, phasedPlane, reflectPair_apply, jointPlaneCost_label_reflect]
  ring

private theorem joint_weighted_pairLift {d e : ℕ} (h : d + e = 2) (m : ℕ) (r s : Bool)
    (a b : Component) {K : MomentumPair → ℂ} (hK : MemLp K 2 volume)
    (hw : MemLp (jointPlaneCost m K) 2 volume) :
    let L := pairLift h a b (phasedPlane r s a b K)
    MemLp L 2 ((dm d).prod (dm e)) ∧ MemLp (jointCostly m L) 2 ((dm d).prod (dm e)) ∧
      (∫ p, ‖jointCostly m L p‖ ^ 2 ∂(dm d).prod (dm e)) ≤ ∫ p, ‖jointPlaneCost m K p‖ ^ 2 := by
  have h₀ := ((realPlane_memLp hK).comp_measurePreserving (reflectPair_preserving r s)).mul_const
    (legPhase r a) |>.mul_const (legPhase s b)
  dsimp only
  refine ⟨pairLift_memLp h a b h₀, ?_, ?_⟩
  · rw [jointCostly_pairLift, jointPlaneCost_phasedPlane]
    exact pairLift_memLp h a b (((realPlane_memLp hw).comp_measurePreserving
      (reflectPair_preserving r s)).mul_const (legPhase r a) |>.mul_const (legPhase s b))
  · rw [jointCostly_pairLift, pairLift_normSq]
    simp only [jointPlaneCost_phasedPlane, norm_mul, norm_legPhase, mul_one]
    rw [(reflectPair_preserving r s).integral_comp' (fun p => ‖realPlane (jointPlaneCost m K) p‖ ^ 2)]
    exact realPlane_square_le hw

/-- The centered quadratic with a direct polynomial pair cost, realized on
the shifted physical energy and occupation graphs. -/
theorem realizes_joint_plane {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∃ C > 0, ∀ (a b : Component) (K : MomentumPair → ℂ) (D : ℝ), 0 ≤ D →
      MemLp K 2 volume → MemLp (jointPlaneCost (m + 1) K) 2 volume →
      (∫ p, ‖jointPlaneCost (m + 1) K p‖ ^ 2) ≤ D ^ 2 →
      let W (u v : realFrameSpace) : ℂ := ((∫ p, K p * frameRep u p.1 a *
        frameRep v p.2 b).re : ℂ)
      Realizes S (graphInverse (S.jointEnergy h 1)) m
        (fun u v => W u u + -2 * W u v + W v v) (C * D) := by
  let E := S.jointEnergy h 1
  let G := graphInverse E
  have hE := S.jointScale hh zero_le_one
  have hw : InverseWaves S (leg h 1) G := by
    apply Sectors.inverse_waves S hE.nonnegative hh zero_le_one
    intro n v w hg
    exact ((shellEnergy h 1).spectral_graph S (powerMeas n) v w).mp hg
  obtain ⟨C, hC, hKernel⟩ := joint_pair_realizes_kernel S hh.le G (graphInverse_self hE.nonnegative) hw m
  refine ⟨4 * C, by positivity, fun a b K D hD hK hCost hNorm => ?_⟩
  let K20 := pairLift (d := 2) (e := 0) rfl a b (phasedPlane true true a b K)
  let K11 := pairLift (d := 1) (e := 1) rfl a b (phasedPlane true false a b K)
  let K02 := pairLift (d := 0) (e := 2) rfl a b (phasedPlane false false a b K)
  obtain ⟨h20, hc20, hn20⟩ := joint_weighted_pairLift (d := 2) (e := 0) rfl (m + 1) true true a b hK hCost
  obtain ⟨h11, hc11, hn11⟩ := joint_weighted_pairLift (d := 1) (e := 1) rfl (m + 1) true false a b hK hCost
  obtain ⟨h02, hc02, hn02⟩ := joint_weighted_pairLift (d := 0) (e := 2) rfl (m + 1) false false a b hK hCost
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

end QG.Scalar.Dynamics.Einstein
