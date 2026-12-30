import QG.Canonical.ActiveBands
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardMargins
import QG.Scalar.Scattering.SoftLimits.Marks.SoftNominalPair
import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardBound
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
import QG.ScalarModel.BlackHoles.Radial

/-! The last-slot band coordinates stay positive uniformly on hard supports. -/

noncomputable section
open Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical.ActiveBands

open private continuousAt_rest_joint continuousAt_unitDirection_of_ne_zero
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private rest_null_spatial_ne_zero from QG.Scalar.Scattering.Shifts.HardShiftGeometry
open private directionFactor nullDifferenceMass from QG.Scalar.Scattering.Collision.Occupation.MarkedRestFrame
open private hardShift_direction_smul from QG.Scalar.Scattering.SoftLimits.Marks.SoftNominal
open private direction_opposite_first from QG.Scalar.Scattering.PhaseSpace.Rest
open private rest_dilate unitDirection_dilate from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
open private nullVec_smul from QG.Scalar.Scattering.SoftLimits.Packets.Hard

private theorem commonDirection_dilate {a : ℝ} (ha : 0 < a) (P : Four) (k : Space3) :
    commonDirection (a • P) (a • k) = commonDirection P k := by
  simp only [commonDirection, nullVec_smul a ha.le, rest_dilate ha, Prod.smul_snd,
    unitDirection_dilate ha]

private theorem hardGap_pos_of_square {p k : Shell 2} (hp : total p ∈ futureCone)
    (i j : Fin 2)
    (hs : squareMass (signedLegs p k) {Sum.inl i, Sum.inr j} ≠ 0) :
    0 < markedAngle p (p i) (k j) := by
  have hij : (Sum.inl i : PairIndex 2 2) ≠ Sum.inr j := by simp
  rw [squareMass, Finset.sum_pair hij] at hs
  change minkowski (nullVec (p i) - nullVec (k j)) (nullVec (p i) - nullVec (k j)) ≠ 0 at hs
  rw [nullDifferenceMass] at hs
  have hnegative : minkowski (nullVec (p i)) (nullVec (k j)) < 0 :=
    lt_of_le_of_ne (minkowski_null_nonpos _ _) (fun hz => hs (by rw [hz, mul_zero, neg_zero]))
  let L := inverseBoost (pairBoost (total p) hp)
  rw [← L.metric (nullVec (p i)) (nullVec (k j)), momentum_null, momentum_null,
    directionFactor] at hnegative
  change -(‖momentumMap L (p i)‖ * ‖momentumMap L (k j)‖ * markedAngle p (p i) (k j)) < 0
    at hnegative
  exact pos_of_mul_pos_right (neg_lt_zero.mp hnegative) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem hardPairGaps_floor {U V : Set (Shell 2)} (hUV : Hard U V)
    {r : ℝ} (hSquare : ∀ p ∈ U, ∀ k ∈ V, dist (total p) (total k) ≤ r →
      ∀ i j : Fin 2, squareMass (signedLegs p k) {Sum.inl i, Sum.inr j} ≠ 0) :
    ∃ μ > (0 : ℝ), ∀ p ∈ U, ∀ k ∈ V, dist (total p) (total k) ≤ r →
      ∀ i j : Fin 2, μ ≤ 2 * markedAngle p (p i) (k j) := by
  classical
  obtain ⟨hU, hV, d, hd, hUfloor, hVfloor, _⟩ := hUV
  let E := Shell 2 × Shell 2
  let K : Set E := (U ×ˢ V) ∩ {z : E | dist (total z.1) (total z.2) ≤ r}
  have hTotal : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  have hNull : Continuous nullVec := by unfold nullVec; fun_prop
  have hK : IsCompact K := (hU.prod hV).inter_right
    (isClosed_le ((hTotal.comp continuous_fst).dist (hTotal.comp continuous_snd)) continuous_const)
  let gap (j : Fin 2 × Fin 2) (z : E) := 2 * markedAngle z.1 (z.1 j.1) (z.2 j.2)
  have hFloor (j : Fin 2 × Fin 2) : ∃ e > (0 : ℝ), ∀ z ∈ K, e ≤ gap j z := by
    refine hK.exists_forall_le' ?_ ?_
    · intro z hz
      have hp := ordinary_total_future_of_mass_pos z.1 (hd.trans_le (hUfloor z.1 hz.1.1).2)
      have hn (i : Fin 2) : z.1 i ≠ 0 :=
        norm_pos_iff.mp (hd.trans_le ((hUfloor z.1 hz.1.1).1 i))
      have hk (i : Fin 2) : z.2 i ≠ 0 :=
        norm_pos_iff.mp (hd.trans_le ((hVfloor z.2 hz.1.2).1 i))
      have hc {f : E → Space3} (hf : Continuous f) (hf₀ : f z ≠ 0) :
          ContinuousAt (fun w : E => commonDirection (total w.1) (f w)) z := by
        have hr : ContinuousAt (fun w : E => rest (total w.1) (nullVec (f w))) z :=
          (continuousAt_rest_joint hp (nullVec (f z))).comp_of_eq
            ((hTotal.comp continuous_fst).continuousAt.prodMk (hNull.comp hf).continuousAt) rfl
        exact (continuousAt_unitDirection_of_ne_zero (rest_null_spatial_ne_zero hp hf₀)).tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp hr.tendsto)
      have hi := hc ((continuous_apply j.1).comp continuous_fst) (hn j.1)
      have hj := hc ((continuous_apply j.2).comp continuous_snd) (hk j.2)
      exact (continuousAt_const.mul (continuousAt_const.sub (hi.inner hj))).continuousWithinAt
    · intro z hz
      have hp := ordinary_total_future_of_mass_pos z.1 (hd.trans_le (hUfloor z.1 hz.1.1).2)
      exact mul_pos (by norm_num)
        (hardGap_pos_of_square hp j.1 j.2 (hSquare z.1 hz.1.1 z.2 hz.1.2 hz.2 j.1 j.2))
  choose e he hbound using hFloor
  let μ := Finset.univ.inf' Finset.univ_nonempty e
  have hμ : 0 < μ := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty e
    change 0 < Finset.univ.inf' Finset.univ_nonempty e
    rw [hj]
    exact he j
  refine ⟨μ, hμ, fun p hp k hk hdist i j => ?_⟩
  exact (Finset.inf'_le e (Finset.mem_univ (i, j))).trans (hbound (i, j) (p, k) ⟨⟨hp, hk⟩, hdist⟩)

/-- A single positive threshold controls the two last-slot band coordinates
on the conserving hard pair/triple data for every positive common dilation. -/
theorem softBandDistance {U V : Set (Shell 2)} (hUV : Hard U V) :
    ∃ δ > (0 : ℝ), ∀ p ∈ U, ∀ q : Shell 3, firstTwo q ∈ V →
      ‖q 2‖ ≤ δ → total p = total q → ∀ a > (0 : ℝ), ∀ orig : Bool,
        δ ≤ Canonical.ActiveBands.markDistance orig (a • p) (a • q) 2 := by
  classical
  obtain ⟨r, hr, P, Q, hPQ, hPnear, hQnear, hMargin⟩ := softHardMargins hUV
  have hVfuture (k : Shell 2) (hk : k ∈ V) : total k ∈ futureCone := by
    obtain ⟨_, _, b, hb, _, hVfloor, _⟩ := hUV
    exact ordinary_total_future_of_mass_pos k (hb.trans_le (hVfloor k hk).2)
  have hPmem (p : Shell 2) (hp : p ∈ U) : p ∈ P :=
    hPnear p hp p (by simpa only [dist_self] using hr.le)
  have hQmem (k : Shell 2) (hk : k ∈ V) : k ∈ Q :=
    hQnear k hk k (by simpa only [dist_self] using hr.le)
  obtain ⟨μ, hμ, hGaps⟩ := hardPairGaps_floor hUV (r := r) (by
    intro p hp k hk hd i j
    have hij : (Sum.inl i : PairIndex 2 2) ≠ Sum.inr j := by simp
    exact abs_pos.mp (hr.trans_le
      (hMargin p (hPmem p hp) k (hQmem k hk) hd _ (Finset.card_pair hij))))
  obtain ⟨C, hC, s, hs, hRecoil⟩ := softNominalPair_recoil V hUV.2.1 hVfuture
  obtain ⟨_, _, e, _, _, he, _, hControl⟩ := scalar_hard_controls BH.units hPQ
  have hCpos : 0 < C + 1 := by linarith
  let δ := min r (min s (min (r / (C + 1)) (min μ (4 * e))))
  have hδ : 0 < δ := lt_min hr (lt_min hs (lt_min (div_pos hr hCpos) (lt_min hμ (by positivity))))
  have hδle : δ ≤ r ∧ δ ≤ s ∧ δ ≤ r / (C + 1) ∧ δ ≤ μ ∧ δ ≤ 4 * e := by
    simpa only [δ, le_min_iff] using (le_rfl : δ ≤ δ)
  obtain ⟨hδr, hδs, hδRecoil, hδOther, hδOrig⟩ := hδle
  refine ⟨δ, hδ, ?_⟩
  intro p hp q hq hmark hcon a ha orig
  have hsum : total q = total (firstTwo q) + nullVec (q 2) := by
    simp [total, firstTwo, Fin.sum_univ_two, Fin.sum_univ_three]
  obtain ⟨hqCone, hdirNorm, hyTotal, hnear⟩ := hRecoil q hq (hmark.trans hδs)
  let y := softNominalPair q
  have hyNear : dist y (firstTwo q) ≤ r := calc
    _ ≤ C * ‖q 2‖ := hnear
    _ ≤ (C + 1) * ‖q 2‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ = ‖q 2‖ * (C + 1) := mul_comm _ _
    _ ≤ r := (le_div_iff₀ hCpos).mp (hmark.trans hδRecoil)
  have hyMem : y ∈ Q := hQnear (firstTwo q) hq y hyNear
  have hSigned : ∑ l, signedLegs p y l = 0 := by
    rw [signedLegs_sum_eq, hyTotal, hcon, sub_self]
  obtain ⟨hpCone, _, _, hFloor⟩ := hControl p (hPmem p hp) y hyMem hSigned
  cases orig
  · have hdist : dist (total p) (total (firstTwo q)) = ‖q 2‖ := by
      rw [hcon, hsum, dist_eq_norm, add_sub_cancel_left, nullVec, Prod.norm_def]
      change max ‖‖q 2‖‖ ‖q 2‖ = ‖q 2‖
      rw [Real.norm_of_nonneg (norm_nonneg (q 2)), max_self]
    change δ ≤ hardDistance (a • p) (a • q) 2
    unfold hardDistance
    apply Finset.le_inf'
    rintro ⟨i, j⟩ hij
    have hj : j ≠ 2 := (Finset.mem_erase.mp (Finset.mem_product.mp hij).2).1
    obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last (n := 2) hj
    have hfirst : firstTwo q l = q l.castSucc := by fin_cases l <;> rfl
    unfold hardGap
    simp only [total_smul a ha.le, Pi.smul_apply, commonDirection_dilate ha, ← hfirst]
    exact hδOther.trans (hGaps p hp (firstTwo q) hq
      (hdist.trans_le (hmark.trans hδr)) i l)
  · let θ : Angle := ⟨Canonical.HardShift.direction q, mem_sphere_zero_iff_norm.mpr hdirNorm⟩
    have hy : y = boostedRestPair (total p) θ := by
      change boostedRestPair (total q) θ = _
      rw [hcon]
    have hNominalDir : commonDirection (total p) (y 0) = Canonical.HardShift.direction q := by
      rw [hy, commonDirection, rest_boostedRestPair_spatial _ hpCone]
      exact direction_opposite_first _ (invariantMass_pos_of_future _ hpCone) θ
    let b := ⟪commonDirection (total p) (p 0), Canonical.HardShift.direction q⟫_ℝ
    have hPairCos : pairCos p y (fun _ => sc) (fun _ => sc) = b := by
      simp only [pairCos, lead, ne_eq, not_true_eq_false, and_false, ite_false]
      change ⟪commonDirection (total p) (p 0), commonDirection (total p) (y 0)⟫_ℝ = b
      rw [hNominalDir]
    change e ≤ (1 - pairCos p y (fun _ => sc) (fun _ => sc)) / 2 *
      (1 - (1 - pairCos p y (fun _ => sc) (fun _ => sc)) / 2) at hFloor
    rw [hPairCos] at hFloor
    have hAngle : 4 * e ≤ 1 - b ^ 2 := by nlinarith only [hFloor]
    have hComplement : total q - nullVec (q 2) ∈ futureCone := by
      rw [hsum, add_sub_cancel_right]
      exact hVfuture _ hq
    have hDir := hardShift_direction_smul ha q hqCone hComplement
    have hConScaled : total (a • p) = total (a • q) := by
      rw [total_smul _ ha.le, total_smul _ ha.le, hcon]
    have hCos : originalCos (a • p) (a • q) 2 = b := by
      change ⟪commonDirection (total (a • p)) ((a • p) 0),
        unitDirection (rest (rest (total (a • p)) (total (a • p) - nullVec ((a • q) 2)))
          (rest (total (a • p)) (nullVec ((a • q) 0)))).2⟫_ℝ = b
      have hOut : unitDirection (rest
          (rest (total (a • p)) (total (a • p) - nullVec ((a • q) 2)))
          (rest (total (a • p)) (nullVec ((a • q) 0)))).2 =
          Canonical.HardShift.direction q := by
        rw [hConScaled]
        exact hDir
      rw [hOut, total_smul _ ha.le, Pi.smul_apply, commonDirection_dilate ha]
    change δ ≤ 1 - originalCos (a • p) (a • q) 2 ^ 2
    rw [hCos]
    exact hδOrig.trans hAngle

end QG.Scalar.Scattering
