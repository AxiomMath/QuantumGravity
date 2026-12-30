import QG.Boson.Removal.Pair.Lift

/-! Fixed-spin pair kernels for the three bidegrees of a quadratic form. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Boson.Removal
open ScalarModel

private def phasedPlane (r s : Bool) (a b : Component) (L : MomentumPair → ℂ)
    (p : MomentumPair) : ℂ :=
  realPlane L (reflectPair r s p) * legPhase r a * legPhase s b

private theorem cost_phasedPlane (m : ℕ) (r s : Bool) (a b : Component) (L : MomentumPair → ℂ) :
    costPlane m (phasedPlane r s a b L) =
      fun p => costPlane m (realPlane L) (reflectPair r s p) * legPhase r a * legPhase s b := by
  funext p
  simp only [costPlane, phasedPlane, reflectPair_apply, norm_reflectLeg, removalWeight_reflectLeg]
  ring

private theorem phasedPlane_bounds (m : ℕ) (r s : Bool) (a b : Component)
    {L : MomentumPair → ℂ} (hL : MemLp L 2 volume) (hw : MemLp (weightedPlane L) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → L p = 0) :
    MemLp (phasedPlane r s a b L) 2 volume ∧
      MemLp (costPlane m (phasedPlane r s a b L)) 2 volume ∧
      (∫ p, ‖costPlane m (phasedPlane r s a b L) p‖ ^ 2) ≤ (3 ^ (2 * m) : ℝ)^2 *
        ∫ p, ‖weightedPlane L p‖ ^ 2 := by
  obtain ⟨hr, hc, hb⟩ := realPlane_bounds m hL hw hs
  refine ⟨((hr.comp_measurePreserving (reflectPair_preserving r s)).mul_const _).mul_const _, ?_, ?_⟩
  · rw [cost_phasedPlane]
    exact ((hc.comp_measurePreserving (reflectPair_preserving r s)).mul_const _).mul_const _
  · simp only [cost_phasedPlane, norm_mul, norm_legPhase, mul_one]
    rw [(reflectPair_preserving r s).integral_comp' (fun p => ‖costPlane m (realPlane L) p‖ ^ 2)]
    exact hb

private theorem pairLift_bounds {d e : ℕ} (h : d + e = 2) (m : ℕ) (r s : Bool)
    (a b : Component) {L : MomentumPair → ℂ} (hL : MemLp L 2 volume)
    (hw : MemLp (weightedPlane L) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → L p = 0) :
    let K := pairLift h a b (phasedPlane r s a b L)
    MemLp K 2 ((dm d).prod (dm e)) ∧ MemLp (costly m K) 2 ((dm d).prod (dm e)) ∧
      (∫ p, ‖costly m K p‖ ^ 2 ∂(dm d).prod (dm e)) ≤ (3 ^ (2 * m) : ℝ)^2 *
        ∫ p, ‖weightedPlane L p‖ ^ 2 := by
  obtain ⟨hK, hc, hb⟩ := phasedPlane_bounds m r s a b hL hw hs
  dsimp only
  rw [costly_pairLift, pairLift_normSq]
  exact ⟨pairLift_memLp h a b hK, pairLift_memLp h a b hc, hb⟩

private def legValue (r : Bool) (u : realFrameSpace) (a : Component) (k : Space3) : ℂ :=
  if r then conj (configuration u k a) else configuration u k a

private theorem phasedPlane_eval (r s : Bool) (a b : Component) {L : MomentumPair → ℂ}
    (hL : MemLp L 2 volume) (u v : realFrameSpace) :
    (∫ p, phasedPlane r s a b L p * legValue r u a p.1 * legValue s v b p.2) =
      ((∫ p, L p * frameRep u p.1 a * frameRep v p.2 b).re : ℂ) := by
  rw [← realPlane_eval hL u v a b]
  let F (p : MomentumPair) := phasedPlane r s a b L p * legValue r u a p.1 * legValue s v b p.2
  change (∫ p, F p) = _
  rw [← (reflectPair_preserving r s).integral_comp' F]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (legPhase_config r u a),
    Measure.quasiMeasurePreserving_snd.ae (legPhase_config s v b)] with p hp hq
  change legPhase r a * legValue r u a (reflectLeg r p.1) = _ at hp
  change legPhase s b * legValue s v b (reflectLeg s p.2) = _ at hq
  calc
    _ = realPlane L p * (legPhase r a * legValue r u a (reflectLeg r p.1)) *
        (legPhase s b * legValue s v b (reflectLeg s p.2)) := by
      simp only [F, phasedPlane, reflectPair_apply, reflectLeg_involutive]
      ring
    _ = _ := by rw [hp, hq]

/-- A compactly supported spin coefficient gives the same weighted norm bound
in each split of the two active legs. The coherent pairings select the
corresponding real quadratic or mixed term. -/
theorem pair_symbols (a b : Component) (m : ℕ) (L : MomentumPair → ℂ)
    (hL : MemLp L 2 volume)
    (hw : MemLp (fun p => L p * (removalWeight p.1 : ℂ) * (removalWeight p.2 : ℂ)) 2 volume)
    (hs : ∀ p, (2 < ‖p.1‖ ∨ 2 < ‖p.2‖) → L p = 0) :
    ∃ (K20 : Modes 2 × Modes 0 → ℂ) (K11 : Modes 1 × Modes 1 → ℂ)
      (K02 : Modes 0 × Modes 2 → ℂ),
      (MemLp K20 2 ((dm 2).prod (dm 0)) ∧
        MemLp (costly m K20) 2 ((dm 2).prod (dm 0)) ∧
        (∫ p, ‖costly m K20 p‖ ^ 2 ∂(dm 2).prod (dm 0)) ≤
          (3 ^ (2 * m) : ℝ)^2 * ∫ p, ‖weightedPlane L p‖ ^ 2) ∧
      (MemLp K11 2 ((dm 1).prod (dm 1)) ∧
        MemLp (costly m K11) 2 ((dm 1).prod (dm 1)) ∧
        (∫ p, ‖costly m K11 p‖ ^ 2 ∂(dm 1).prod (dm 1)) ≤
          (3 ^ (2 * m) : ℝ)^2 * ∫ p, ‖weightedPlane L p‖ ^ 2) ∧
      (MemLp K02 2 ((dm 0).prod (dm 2)) ∧
        MemLp (costly m K02) 2 ((dm 0).prod (dm 2)) ∧
        (∫ p, ‖costly m K02 p‖ ^ 2 ∂(dm 0).prod (dm 2)) ≤
          (3 ^ (2 * m) : ℝ)^2 * ∫ p, ‖weightedPlane L p‖ ^ 2) ∧
      ∀ u v : realFrameSpace,
        symbol K20 (configuration u) (configuration v) =
          ((∫ p, L p * frameRep u p.1 a * frameRep u p.2 b).re : ℂ) ∧
        symbol K11 (configuration u) (configuration v) =
          ((∫ p, L p * frameRep u p.1 a * frameRep v p.2 b).re : ℂ) ∧
        symbol K02 (configuration u) (configuration v) =
          ((∫ p, L p * frameRep v p.1 a * frameRep v p.2 b).re : ℂ) := by
  refine ⟨pairLift rfl a b (phasedPlane true true a b L),
    pairLift rfl a b (phasedPlane true false a b L),
    pairLift rfl a b (phasedPlane false false a b L),
    pairLift_bounds rfl m true true a b hL hw hs,
    pairLift_bounds rfl m true false a b hL hw hs,
    pairLift_bounds rfl m false false a b hL hw hs, ?_⟩
  intro u v
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [symbol_pairLift, pairJoin_symm_20]
    simpa [legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval true true a b hL u u
  · simp_rw [symbol_pairLift, pairJoin_symm_11]
    simpa [legValue, modeProd, Fin.prod_univ_one] using phasedPlane_eval true false a b hL u v
  · simp_rw [symbol_pairLift, pairJoin_symm_02]
    simpa [legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval false false a b hL v v

end QG.Boson.Removal
