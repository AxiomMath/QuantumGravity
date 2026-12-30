import QG.Scalar.Scattering.PhaseSpace.CollisionBoostPrescribed

/-! Rotation covariance of the angularly weighted active collision blocks. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel hiding block
open Boson
open Canonical.ActiveBands hiding markEntry
open private restSpatialIsometry restFix_apply from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private reserveRotateFour reserve_boost_rotate from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private unitDirection_frame from QG.Scalar.Scattering.PhaseSpace.CollisionBoostFrame
open private boostSpin_lead spinPull_congr from QG.Scalar.Scattering.PhaseSpace.CollisionBoostPair
open private markEntry markEntry_boost from QG.Scalar.Scattering.PhaseSpace.CollisionBoostMarked
open private KernelBoostAt.reverse from QG.Scalar.Scattering.PhaseSpace.CollisionBoostPrescribed

private theorem rotation_rest (L : Lorentz) (hL : L.L (1,0) = (1,0)) (P k : Four) :
    rest (L.L P) (L.L k) = L.L (rest P k) := by
  simpa only [restFix_apply L hL, rest, reserveRotateFour, map_neg] using
    reserve_boost_rotate (restSpatialIsometry L hL) (P.1, -P.2) k

private theorem originalDistance_rotation (L : Lorentz) (hL : L.L (1,0) = (1,0))
    (p : Shell 2) (q : Shell 3) (a : Fin 3) :
    originalDistance (momentumMap L ∘ p) (momentumMap L ∘ q) a = originalDistance p q a := by
  simp only [originalDistance, originalCos, ordinary_total_momentumMap, Function.comp_apply,
    ← momentum_null L, ← map_sub, rotation_rest L hL]
  simp only [restFix_apply L hL, unitDirection_frame, LinearIsometryEquiv.inner_map_map]

private theorem hardGap_rotation (L : Lorentz) (hL : L.L (1,0) = (1,0))
    (p : Shell 2) (q : Shell 3) (i : Fin 2) (j : Fin 3) :
    hardGap (momentumMap L ∘ p) (momentumMap L ∘ q) i j = hardGap p q i j := by
  simp only [hardGap, commonDirection, ordinary_total_momentumMap, Function.comp_apply,
    ← momentum_null L, rotation_rest L hL]
  simp only [restFix_apply L hL, unitDirection_frame, LinearIsometryEquiv.inner_map_map]

private theorem markDistance_rotation (L : Lorentz) (hL : L.L (1,0) = (1,0))
    (original : Bool) (p : Shell 2) (q : Shell 3) (a : Fin 3) :
    markDistance original (momentumMap L ∘ p) (momentumMap L ∘ q) a =
      markDistance original p q a := by
  simp only [markDistance, originalDistance_rotation L hL, hardDistance, hardGap_rotation L hL]

private theorem weightedPair_rotation (A : CollisionData) (c : Constants) (weight : ℝ → ℝ)
    (L : Lorentz) (p q : Shell 2) (hP : total p ∈ futureCone) (hc : total p = total q)
    (hreg : OffPairPoles 2 2 p q) :
    KernelBoostAt (originalLaw A c weight 2 2) L p q := by
  intro i j
  change (weight (pairDistance p q i j) : ℂ) * pairKernel A c true p q i j = _
  let z : ℂ := weight (pairDistance p q i j)
  have hθ : pairCos (momentumMap L ∘ p) (momentumMap L ∘ q) i j = pairCos p q i j := by
    simpa only [one_smul] using pairCos_momentumMap_smul L zero_lt_one p q hP hc i j
  have hz (a b : Spins 2) (ha : boostSpin L p i a ≠ 0) (hb : boostSpin L q j b ≠ 0) :
      originalLaw A c weight 2 2 (momentumMap L ∘ p) (momentumMap L ∘ q) a b =
        z * pairKernel A c true (momentumMap L ∘ p) (momentumMap L ∘ q) a b := by
    have hab : pairCos (momentumMap L ∘ p) (momentumMap L ∘ q) a b = pairCos p q i j := by
      rw [← hθ, pairCos, pairCos, boostSpin_lead ha, boostSpin_lead hb]
    simp only [originalLaw, z, pairDistance, hab]
  rw [spinPull_congr _ _ hz, pairKernel_boost A c true L p q hP hc hreg i j]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    dsimp only [z]
    ring

private theorem activeMarkEntry_boost (A : CollisionData) (c : Constants) (original : Bool)
    (L : Lorentz) (p : Shell 2) (q : Shell 3) (hp : massShell p) (hq : massShell q)
    (hc : total p = total q) (a : Fin 3) :
    KernelBoostAt (fun p q i j => Canonical.ActiveBands.markEntry A c original p q i j a) L p q := by
  cases original
  · have h (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
        Canonical.ActiveBands.markEntry A c false p q i j a =
          markEntry A c true a p q i j - markEntry A c false a p q i j := by
      unfold Canonical.ActiveBands.markEntry markEntry
      rcases j a with ⟨u,v⟩ | ⟨⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp
      · simp
    intro i j
    simp only [h, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [markEntry_boost A c true L p q hp hq hc a i j,
      markEntry_boost A c false L p q hp hq hc a i j]
  · have h (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
        Canonical.ActiveBands.markEntry A c true p q i j a = markEntry A c false a p q i j := by
      unfold Canonical.ActiveBands.markEntry markEntry
      rcases j a with ⟨u,v⟩ | ⟨⟩ <;> simp
    simpa only [KernelBoostAt, h] using markEntry_boost A c false L p q hp hq hc a

private theorem weightedMark_rotation (A : CollisionData) (c : Constants) (original : Bool)
    (weight : ℝ → ℝ) (L : Lorentz) (hL : L.L (1,0) = (1,0)) (p : Shell 2) (q : Shell 3)
    (hp : massShell p) (hq : massShell q) (hc : total p = total q) :
    KernelBoostAt (weightedMark A c original weight) L p q := by
  intro i j
  simp only [weightedMark, markDistance_rotation L hL, Finset.mul_sum, Finset.sum_mul]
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

/-- Each active band intertwines the spin transport of a Lorentz rotation
at a regular conserving pair of on-shell momenta. -/
theorem activeBlock_rotation {r s : ℕ}
    (d : Canonical.ActiveBands.Data) (A : CollisionData) (c : Constants)
    (j : ℕ) (L : Lorentz) (hL : L.L (1,0) = (1,0))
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
      · exact weightedMark_rotation A c true _ L hL p q hp hq hc
      · simp [originalLaw, KernelBoostAt]
      · exact KernelBoostAt.reverse (weightedMark_rotation A c true _ L hL q p hq hp hc.symm)
      all_goals simp [originalLaw, KernelBoostAt]
    · simp only [block, hj, ↓reduceIte]
      rcases r with _ | (_ | r) <;> rcases s with _ | (_ | s)
      · simp [otherLaw, KernelBoostAt]
      · exact weightedMark_rotation A c false _ L hL p q hp hq hc
      · simp [otherLaw, KernelBoostAt]
      · exact KernelBoostAt.reverse (weightedMark_rotation A c false _ L hL q p hq hp hc.symm)
      all_goals simp [otherLaw, KernelBoostAt]

end QG.Scalar.Scattering
