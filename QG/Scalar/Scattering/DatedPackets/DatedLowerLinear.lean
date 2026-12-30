import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCountSmoothing
import QG.Scalar.Scattering.LowerClock.FastInsertionColumn
import QG.Scalar.Scattering.Clustering.FastConversionPhysical
import QG.Scalar.Scattering.Clustering.FastShiftTaylor

/-! The dated lower flow and its hard-shift linear term on finite occupations. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private rareReturn_countSlice rareReturn_countSlice_finite_sum rareReturn_countSlice_idem
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCountSmoothing
open private lowerClock_free_finiteCount from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem datedLower_shift_finiteCount (hB : 0 < B) (hb : B ≤ c.mass / 2)
    {N : ℕ} {u : x.H.E} (hu : finiteCount x N u) (t : ℝ) :
    finiteCount x (N+1) (delayFreeConjugate x (hardShiftGatedSkew hB hb) t u) := by
  rw [delayFreeConjugate_apply]
  apply lowerClock_free_finiteCount
  let v := x.F.free t u
  let J : Op x.H := hardShiftGatedSkew hB hb
  let R : Op x.H := hardShiftGatedRaising hB hb
  have hv : finiteCount x N v := lowerClock_free_finiteCount t hu
  have hsum := rareReturn_countSlice_finite_sum v hv
  have hsharp (n : ℕ) :
      x.F.number.P {(n : ℝ)} (rareReturn_countSlice n v) = rareReturn_countSlice n v :=
    rareReturn_countSlice_idem n v
  change finiteCount x (N+1) (J v)
  rw [← hsum, finiteCount]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  change finiteCount x (N+1) (J (rareReturn_countSlice n v))
  have hraise : finiteCount x (N+1) (R (rareReturn_countSlice n v)) :=
    finiteCount_mono (Nat.succ_le_succ hnN)
      (fastSharp_finite (fastShift_raise_sharp hB hb (hsharp n)))
  have hlower : finiteCount x (N+1) (R.adjoint (rareReturn_countSlice n v)) := by
    cases n with
    | zero =>
      have hsmall := finiteCount_mono (by decide : 0 ≤ 2) (fastSharp_finite (hsharp 0))
      change finiteCount x (N+1) ((hardShiftGatedRaising hB hb).adjoint (rareReturn_countSlice 0 v))
      rw [Fields.rareReturn_hardShift_countTwo_adjoint_zero hB hb hsmall]
      simp [finiteCount]
    | succ n =>
      exact finiteCount_mono (by omega : n ≤ N+1)
        (fastSharp_finite (fastShift_lower_sharp hB hb (hsharp (n+1))))
  change finiteCount x (N+1) (R (rareReturn_countSlice n v) - R.adjoint (rareReturn_countSlice n v))
  unfold finiteCount at hraise hlower ⊢
  rw [map_sub, hraise, hlower]

set_option maxHeartbeats 1000000 in
/-- At energy cap `b^5`, the dated lower flow moves a finite-count vector
by order `b^4`. Subtracting the dated hard-shift generator leaves order `b^8`. -/
theorem datedLower_linear (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (gain : LowerGainOrdinaryRows p A) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {u : x.H.E}, boundedEnergy x (b^5) u → finiteCount x N u → ∀ t : ℝ,
      let J := delayFreeConjugate x (hardShiftGatedSkew L.shifts.small.1 hp.half) t
      ‖datedLower L t u - u‖ ≤ C*b^4*‖u‖ ∧
      ‖datedLower L t u - u - J u‖ ≤ C*b^8*‖u‖ := by
  have hB := L.shifts.small.1
  obtain ⟨S,hS,hshift⟩ := fastShift_taylor x hB hp.half (ρ := 1/5) (by norm_num) (by norm_num)
  obtain ⟨η,hη,K,hK,hcol⟩ := fastInsertion_column_count L hp h g gain (N+1)
  let C₀ := S + K + K*S
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨min (c.mass/4) η, by positivity [planck_pos c], C₀ + S, by positivity, ?_⟩
  intro b hb hb₁ hsmall u heu hnu t J
  have hm : 4*b^5 ≤ c.mass := by linarith [hsmall.trans (min_le_left _ _)]
  have hη' := hsmall.trans (min_le_right _ _)
  obtain ⟨hEJ,hJ,hrem⟩ := hshift (pow_pos hb 5) hm heu t
  have hb4 : (b^5)^(1 - (1/5 : ℝ)) = b^4 := by
    rw [← Real.rpow_natCast_mul hb.le]
    norm_num
  have hb8 : (b^5)^(2 - 2*(1/5 : ℝ)) = b^8 := by
    rw [← Real.rpow_natCast_mul hb.le]
    norm_num
  rw [hb4] at hJ
  rw [hb8] at hrem
  let X := delayFreeConjugate x (unitaryOp (L.insert.run 1)) t
  let W := delayFreeConjugate x (unitaryOp (L.shift.run 1)) t
  have hW : ‖W u-u-J u‖ ≤ S*b^8*‖u‖ := by
    dsimp only [W]
    rw [Fields.rareReturn_hardShift_flow_eq_of_data L hB hp.half hp.shifts]
    exact hrem
  have hXnorm (w : x.H.E) : ‖X w‖ = ‖w‖ := by
    change ‖x.F.free (-t) (L.insert.run 1 (x.F.free t w))‖ = ‖w‖
    rw [free_norm, (L.insert.run 1).norm_map, free_norm]
  have hXmove {w : x.H.E} (he : boundedEnergy x (2*b^5) w) (hn : finiteCount x (N+1) w) :
      ‖X w - w‖ ≤ K*b^9*‖w‖ := by
    obtain ⟨y,hy,hyb⟩ := hcol hb hη' he hn t
    exact (fastFlow_displacement L.insert t w hy).trans hyb
  have hPower (i j : ℕ) (hij : i ≤ j) : b^j ≤ b^i :=
    pow_le_pow_of_le_one hb.le hb₁ hij
  have hXu : ‖X u - u‖ ≤ K*b^8*‖u‖ :=
    (hXmove (boundedEnergy_mono (by linarith [pow_pos hb 5]) heu)
      (finiteCount_mono (Nat.le_succ N) hnu)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPower 8 9 (by decide)) hK) (norm_nonneg _))
  have hXJ : ‖X (J u) - J u‖ ≤ (K*S)*b^8*‖u‖ := by
    calc
      _ ≤ K*b^9*‖J u‖ := hXmove hEJ (datedLower_shift_finiteCount hB hp.half hnu t)
      _ ≤ K*b^9 * (S*b^4*‖u‖) := mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = (K*S)*b^13*‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hPower 8 13 (by decide)) (by positivity)) (norm_nonneg _)
  have hExpand : datedLower L t u - u - J u =
      X (W u-u-J u) + (X u-u) + (X (J u)-J u) := by
    rw [show datedLower L t u = X (W u) from rfl, map_sub, map_sub]
    abel
  have hRemainder : ‖datedLower L t u - u - J u‖ ≤ C₀*b^8*‖u‖ := by
    rw [hExpand]
    calc
      _ ≤ (‖X (W u-u-J u)‖ + ‖X u-u‖) + ‖X (J u)-J u‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (S*b^8*‖u‖ + K*b^8*‖u‖) + (K*S)*b^8*‖u‖ := by
        rw [hXnorm]
        exact add_le_add (add_le_add hW hXu) hXJ
      _ = _ := by dsimp only [C₀]; ring
  constructor
  · calc
      _ ≤ ‖datedLower L t u - u - J u‖ + ‖J u‖ := norm_le_norm_sub_add _ _
      _ ≤ C₀*b^8*‖u‖ + S*b^4*‖u‖ := add_le_add hRemainder hJ
      _ ≤ C₀*b^4*‖u‖ + S*b^4*‖u‖ := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPower 4 8 (by decide)) hC₀)
          (norm_nonneg _)) le_rfl
      _ = _ := by ring
  · exact hRemainder.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS.le) (pow_nonneg hb.le 8)) (norm_nonneg _))

end QG.Scalar.Scattering
