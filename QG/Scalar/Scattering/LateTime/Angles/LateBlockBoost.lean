import QG.Scalar.Scattering.Radial.RadialKernelRotation

/-! Lorentz covariance of the angular weights and the active collision blocks. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Boson
open Canonical.ActiveBands

open private reserveRotateFour from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private markFrame_rest markFrame_hard_rest unitDirection_frame
  from QG.Scalar.Scattering.PhaseSpace.CollisionBoostFrame
open private weightedPair_rotation activeMarkEntry_boost
  from QG.Scalar.Scattering.Radial.RadialKernelRotation
open private KernelBoostAt.reverse from QG.Scalar.Scattering.PhaseSpace.CollisionBoostPrescribed

private theorem lateOriginalDistance_boost (L : Lorentz) (p : Shell 2) (q : Shell 3)
    (hP : total p ∈ futureCone) (a : Fin 3) :
    originalDistance (momentumMap L ∘ p) (momentumMap L ∘ q) a = originalDistance p q a := by
  have hsecond := markFrame_hard_rest L hP (q a) (q (a+1))
  dsimp only at hsecond
  simp only [originalDistance, originalCos, ordinary_total_momentumMap, Function.comp_apply]
  rw [hsecond, ← momentum_null L, markFrame_rest L hP]
  simp only [reserveRotateFour, unitDirection_frame, LinearIsometryEquiv.inner_map_map]

private theorem lateHardGap_boost (L : Lorentz) (p : Shell 2) (q : Shell 3)
    (hP : total p ∈ futureCone) (i : Fin 2) (j : Fin 3) :
    hardGap (momentumMap L ∘ p) (momentumMap L ∘ q) i j = hardGap p q i j := by
  simp only [hardGap, commonDirection, ordinary_total_momentumMap, Function.comp_apply,
    ← momentum_null L, markFrame_rest L hP, reserveRotateFour, unitDirection_frame,
    LinearIsometryEquiv.inner_map_map]

/-- Both mark distances are preserved by Lorentz transport of a timelike incoming total. -/
theorem late_mark_distance_boost (L : Lorentz) (original : Bool) (p : Shell 2) (q : Shell 3)
    (hP : total p ∈ futureCone) (a : Fin 3) :
    markDistance original (momentumMap L ∘ p) (momentumMap L ∘ q) a =
      markDistance original p q a := by
  simp only [markDistance, lateOriginalDistance_boost L p q hP, hardDistance,
    lateHardGap_boost L p q hP]

private theorem lateWeightedMark_boost (A : CollisionData) (c : Constants) (original : Bool)
    (weight : ℝ → ℝ) (L : Lorentz) (p : Shell 2) (q : Shell 3)
    (hp : massShell p) (hq : massShell q) (hc : total p = total q) :
    KernelBoostAt (weightedMark A c original weight) L p q := by
  have hP := ordinary_total_future_of_mass_pos p hp.2
  intro i j
  simp only [weightedMark, late_mark_distance_boost L original p q hP, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins 3)))
    (t := (Finset.univ : Finset (Fin 3)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins 2)))
    (t := (Finset.univ : Finset (Fin 3)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := activeMarkEntry_boost A c original L p q hp hq hc a i j
  dsimp only at h
  rw [h]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The active bands intertwine Lorentz spin transport at regular conserving on-shell pairs. -/
theorem late_block_boost {r s : ℕ}
    (d : Canonical.ActiveBands.Data) (A : CollisionData) (c : Constants)
    (j : ℕ) (L : Lorentz)
    (p : Shell r) (q : Shell s) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hp : massShell p) (hq : massShell q) (hc : total p = total q)
    (hreg : Canonical.ActiveBands.OffPairPoles r s p q) :
    KernelBoostAt (Canonical.ActiveBands.block d A c j r s) L p q := by
  cases j with
  | zero =>
    by_cases h : 5 ≤ r + s
    · simpa only [block, KernelBoostAt, ordinary, h, ↓reduceIte] using
        ordinaryBlock_boost A c L p q hr hs hc
    · simp [block, ordinary, h, KernelBoostAt]
  | succ j =>
    obtain ⟨r,rfl⟩ : ∃ n, r = n + 2 := ⟨r-2,by omega⟩
    obtain ⟨s,rfl⟩ : ∃ n, s = n + 2 := ⟨s-2,by omega⟩
    by_cases hj : j % 2 = 0
    · simp only [block, hj, ↓reduceIte]
      rcases r with _ | (_ | r) <;> rcases s with _ | (_ | s)
      · exact weightedPair_rotation A c _ L p q (ordinary_total_future_of_mass_pos p hp.2) hc hreg
      · exact lateWeightedMark_boost A c true _ L p q hp hq hc
      · simp [originalLaw, KernelBoostAt]
      · exact KernelBoostAt.reverse (lateWeightedMark_boost A c true _ L q p hq hp hc.symm)
      all_goals simp [originalLaw, KernelBoostAt]
    · simp only [block, hj, ↓reduceIte]
      rcases r with _ | (_ | r) <;> rcases s with _ | (_ | s)
      · simp [otherLaw, KernelBoostAt]
      · exact lateWeightedMark_boost A c false _ L p q hp hq hc
      · simp [otherLaw, KernelBoostAt]
      · exact KernelBoostAt.reverse (lateWeightedMark_boost A c false _ L q p hq hp hc.symm)
      all_goals simp [otherLaw, KernelBoostAt]

end QG.Scalar.Scattering
