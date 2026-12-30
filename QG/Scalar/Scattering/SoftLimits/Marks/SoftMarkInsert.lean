import QG.Scalar.Scattering.DatedPackets.DatedLowerEntry

/-! The signed insertion derivative in the two-date lower pairing. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical

open private datedLower_shift_finiteCount from QG.Scalar.Scattering.DatedPackets.DatedLowerLinear
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B : ℝ}

/-- At energy cap `b^5`, the lower pairing differs from the pure shift
pairing by the signed insertion derivatives, up to an order-`b^13` error. -/
theorem softMark_insert (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (gain : LowerGainOrdinaryRows p A) (N : ℕ) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, 0 < b → b ≤ 1 → b^5 ≤ η →
      ∀ {u v : x.H.E}, boundedEnergy x (b^5) u → boundedEnergy x (b^5) v →
      finiteCount x N u → finiteCount x N v → ∀ t s : ℝ,
      let W := delayFreeConjugate x (unitaryOp (L.shift.run 1))
      let e (r : ℝ) := ⟪x.F.free r v, deriv (fun q => L.insert.run q (x.F.free r u)) 0⟫_ℂ
      ‖⟪datedLower L s v, datedLower L t u⟫_ℂ - ⟪W s v,W t u⟫_ℂ -
        (e t - e s)‖ ≤ C*b^13*‖u‖*‖v‖ := by
  have hB := L.shifts.small.1
  obtain ⟨T, hT, hshift⟩ := fastShift_taylor x hB hp.half (ρ := 1/5) (by norm_num) (by norm_num)
  obtain ⟨η, hη, P, hP, hcol⟩ := fastInsertion_column_count L hp h g gain (N+1)
  refine ⟨min (c.mass/4) η, by positivity [planck_pos c],
    3*P^2 + 8*P*T + 2*(P+1)*T^2, by positivity, ?_⟩
  intro b hb hb₁ hsmall u v heu hev hnu hnv t s W e
  have hmass : 4*b^5 ≤ c.mass := by linarith [hsmall.trans (min_le_left _ _)]
  have hηb := hsmall.trans (min_le_right _ _)
  have henergy : b^5 ≤ 2*b^5 := by linarith [pow_pos hb 5]
  have hpow {i j : ℕ} (hij : i ≤ j) : b^j ≤ b^i := pow_le_pow_of_le_one hb.le hb₁ hij
  have hreduce {D : ℝ} (hD : 0 ≤ D) {q : ℕ} (hq : 13 ≤ q) :
      D*b^q*‖u‖*‖v‖ ≤ D*b^13*‖u‖*‖v‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow hq) hD) (norm_nonneg _))
      (norm_nonneg _)
  have hb₄ : (b^5)^(1 - (1/5 : ℝ)) = b^4 := by
    rw [← Real.rpow_natCast_mul hb.le]
    norm_num
  have hb₈ : (b^5)^(2 - 2*(1/5 : ℝ)) = b^8 := by
    rw [← Real.rpow_natCast_mul hb.le]
    norm_num
  let X := delayFreeConjugate x (unitaryOp (L.insert.run 1))
  let J := delayFreeConjugate x (hardShiftGatedSkew hB hp.half)
  let F (w z : x.H.E) := ⟪X s w, X t z⟫_ℂ - ⟪w,z⟫_ℂ
  have hW : W = delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hp.half).run 1)) := by
    dsimp only [W]
    rw [Fields.rareReturn_hardShift_flow_eq_of_data L hB hp.half hp.shifts]
  have hShift {w : x.H.E} (hw : boundedEnergy x (b^5) w) (r : ℝ) :
      boundedEnergy x (2*b^5) (J r w) ∧ ‖J r w‖ ≤ T*b^4*‖w‖ ∧
        ‖W r w-w-J r w‖ ≤ T*b^8*‖w‖ := by
    have hs := hshift (pow_pos hb 5) hmass hw r
    dsimp only at hs
    rw [hb₄, hb₈] at hs
    simpa only [J, hW] using hs
  have hXnorm (r : ℝ) (w : x.H.E) : ‖X r w‖ = ‖w‖ := by
    change ‖x.F.free (-r) (L.insert.run 1 (x.F.free r w))‖ = ‖w‖
    rw [free_norm, (L.insert.run 1).norm_map, free_norm]
  have hWnorm (r : ℝ) (w : x.H.E) : ‖W r w‖ = ‖w‖ := by
    change ‖x.F.free (-r) (L.shift.run 1 (x.F.free r w))‖ = ‖w‖
    rw [free_norm, (L.shift.run 1).norm_map, free_norm]
  have hFree (r : ℝ) (w z : x.H.E) : ⟪x.F.free r w, x.F.free r z⟫_ℂ = ⟪w,z⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, delay_free_adjoint,
      show x.F.free (-r) (x.F.free r z) = z by
        simpa only [neg_neg] using delay_free_cancel x (-r) z]
  have hXinner (r : ℝ) (w z : x.H.E) : ⟪X r w,X r z⟫_ℂ = ⟪w,z⟫_ℂ := by
    change ⟪x.F.free (-r) (L.insert.run 1 (x.F.free r w)),
      x.F.free (-r) (L.insert.run 1 (x.F.free r z))⟫_ℂ = _
    rw [hFree, (L.insert.run 1).inner_map_map, hFree]
  have hDifference (z : x.H.E) {D : ℝ} (hz : ∀ r, ‖X r z-z‖ ≤ D) :
      ‖X t z-X s z‖ ≤ 2*D := by
    rw [show X t z-X s z = (X t z-z)-(X s z-z) by abel, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hz t) (hz s))
  have hRight (w z : x.H.E) {D : ℝ} (hz : ∀ r, ‖X r z-z‖ ≤ D) :
      ‖F w z‖ ≤ (2*D)*‖w‖ := by
    rw [show F w z = ⟪X s w,X t z-X s z⟫_ℂ by
      simp only [F, inner_sub_right, hXinner]]
    exact (norm_inner_le_norm _ _).trans (by
      rw [hXnorm, mul_comm ‖w‖]
      exact mul_le_mul_of_nonneg_right (hDifference z hz) (norm_nonneg w))
  have hLeft (w z : x.H.E) {D : ℝ} (hw : ∀ r, ‖X r w-w‖ ≤ D) :
      ‖F w z‖ ≤ (2*D)*‖z‖ := by
    rw [show F w z = ⟪X s w-X t w,X t z⟫_ℂ by
      simp only [F, inner_sub_left, hXinner]]
    exact (norm_inner_le_norm _ _).trans (by
      rw [hXnorm, ← norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (hDifference w hw) (norm_nonneg z))
  have hMove {w : x.H.E} (hw : FastFlowColumn L.insert (P*b^9*‖w‖) w) (r : ℝ) :
      ‖X r w-w‖ ≤ P*b^9*‖w‖ := by
    obtain ⟨z, hz, hnorm⟩ := hw r
    exact (fastFlow_displacement L.insert r w hz).trans hnorm
  have huc := hcol hb hηb (boundedEnergy_mono henergy heu)
    (finiteCount_mono (Nat.le_succ N) hnu)
  have hvc := hcol hb hηb (boundedEnergy_mono henergy hev)
    (finiteCount_mono (Nat.le_succ N) hnv)
  have hBase : ‖F v u - (e t - e s)‖ ≤ 3*P^2*b^13*‖u‖*‖v‖ := by
    obtain ⟨yt, hyt, hytb⟩ := huc t
    obtain ⟨zt, hzt, hztb⟩ := hvc t
    obtain ⟨ys, hys, hysb⟩ := huc s
    obtain ⟨zs, hzs, hzsb⟩ := hvc s
    calc
      _ ≤ ‖yt‖*‖zt‖ + ‖ys‖*‖zs‖ + ‖yt‖*‖zs‖ := by
        simpa only [F, e, hyt.deriv, hys.deriv] using
          fastFlow_two_end L.insert t s u v hyt hzt hys hzs
      _ ≤ (P*b^9*‖u‖)*(P*b^9*‖v‖) + (P*b^9*‖u‖)*(P*b^9*‖v‖) +
          (P*b^9*‖u‖)*(P*b^9*‖v‖) := by gcongr
      _ = 3*P^2*b^18*‖u‖*‖v‖ := by ring
      _ ≤ _ := hreduce (by positivity) (by decide)
  let ju := J t u
  let jv := J s v
  let ru := W t u-u-ju
  let rv := W s v-v-jv
  obtain ⟨hEju, hju, hru⟩ := hShift heu t
  obtain ⟨hEjv, hjv, hrv⟩ := hShift hev s
  have hMove_j {w : x.H.E} (hw : finiteCount x N w) {r : ℝ}
      (he : boundedEnergy x (2*b^5) (J r w)) (hn : ‖J r w‖ ≤ T*b^4*‖w‖)
      (q : ℝ) : ‖X q (J r w)-J r w‖ ≤ P*T*b^13*‖w‖ := by
    calc
      _ ≤ P*b^9*‖J r w‖ :=
        hMove (hcol hb hηb he (datedLower_shift_finiteCount hB hp.half hw r)) q
      _ ≤ P*b^9*(T*b^4*‖w‖) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by ring
  have hFull_v : ‖W s v-v‖ ≤ 2*T*b^4*‖v‖ := by
    calc
      _ = ‖jv+rv‖ := by rw [show jv+rv = W s v-v by dsimp only [rv]; abel]
      _ ≤ T*b^4*‖v‖ + T*b^8*‖v‖ := (norm_add_le _ _).trans (add_le_add hjv hrv)
      _ ≤ T*b^4*‖v‖ + T*b^4*‖v‖ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow (show 4 ≤ (8 : ℕ) by decide)) hT.le)
          (norm_nonneg _))
      _ = _ := by ring
  have hFirst : ‖F (W s v-v) u‖ ≤ 4*P*T*b^13*‖u‖*‖v‖ := by
    calc
      _ ≤ (2*(P*b^9*‖u‖))*‖W s v-v‖ := hRight _ _ (hMove huc)
      _ ≤ (2*(P*b^9*‖u‖))*(2*T*b^4*‖v‖) :=
        mul_le_mul_of_nonneg_left hFull_v (by positivity)
      _ = _ := by ring
  have hSecond : ‖F (W s v) ju‖ ≤ 2*P*T*b^13*‖u‖*‖v‖ := by
    calc
      _ ≤ (2*(P*T*b^13*‖u‖))*‖W s v‖ := hRight _ _ (hMove_j hnu hEju hju)
      _ = _ := by rw [hWnorm]; ring
  have hMove_sum (q : ℝ) : ‖X q (v+jv)-(v+jv)‖ ≤ (P+P*T)*b^9*‖v‖ := by
    rw [map_add, show X q v+X q jv-(v+jv) = (X q v-v)+(X q jv-jv) by abel]
    calc
      _ ≤ P*b^9*‖v‖ + P*T*b^13*‖v‖ :=
        (norm_add_le _ _).trans (add_le_add (hMove hvc q) (hMove_j hnv hEjv hjv q))
      _ ≤ P*b^9*‖v‖ + P*T*b^9*‖v‖ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow (show 9 ≤ (13 : ℕ) by decide))
          (by positivity))
          (norm_nonneg _))
      _ = _ := by ring
  have hThird : ‖F (v+jv) ru‖ ≤ 2*(P+P*T)*T*b^13*‖u‖*‖v‖ := by
    calc
      _ ≤ (2*((P+P*T)*b^9*‖v‖))*‖ru‖ := hLeft _ _ hMove_sum
      _ ≤ (2*((P+P*T)*b^9*‖v‖))*(T*b^8*‖u‖) :=
        mul_le_mul_of_nonneg_left hru (by positivity)
      _ = 2*(P+P*T)*T*b^17*‖u‖*‖v‖ := by ring
      _ ≤ _ := hreduce (by positivity) (by decide)
  have hFourth : ‖F rv ru‖ ≤ 2*T^2*b^13*‖u‖*‖v‖ := by
    calc
      _ ≤ ‖X s rv‖*‖X t ru‖ + ‖rv‖*‖ru‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ 2*((T*b^8*‖v‖)*(T*b^8*‖u‖)) := by
        rw [hXnorm, hXnorm, two_mul]
        exact add_le_add (mul_le_mul hrv hru (norm_nonneg _) (by positivity))
          (mul_le_mul hrv hru (norm_nonneg _) (by positivity))
      _ = 2*T^2*b^16*‖u‖*‖v‖ := by ring
      _ ≤ _ := hreduce (by positivity) (by decide)
  have hAddRight (w z z' : x.H.E) : F w (z+z') = F w z+F w z' := by
    simp only [F, map_add, inner_add_right]
    abel
  have hSplitU : F (W s v) (W t u) = F (W s v) u + F (W s v) ju + F (W s v) ru := by
    rw [show W t u = u+ju+ru by dsimp only [ru]; abel, hAddRight, hAddRight]
  have hSplitV : F (W s v) ru = F (v+jv) ru + F rv ru := by
    rw [show W s v = v+jv+rv by dsimp only [rv]; abel]
    simp only [F, map_add, inner_add_left]
    abel
  have hSubV : F (W s v-v) u = F (W s v) u-F v u := by
    simp only [F, map_sub, inner_sub_left]
    abel
  have hExpand : F (W s v) (W t u) - (e t - e s) =
      (F v u - (e t - e s)) + F (W s v-v) u + F (W s v) ju + F (v+jv) ru + F rv ru := by
    rw [hSplitU, hSplitV, hSubV]
    abel
  change ‖F (W s v) (W t u) - (e t - e s)‖ ≤ _
  rw [hExpand]
  calc
    _ ≤ ‖F v u - (e t - e s)‖ + ‖F (W s v-v) u‖ + ‖F (W s v) ju‖ +
        ‖F (v+jv) ru‖ + ‖F rv ru‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ 3*P^2*b^13*‖u‖*‖v‖ + 4*P*T*b^13*‖u‖*‖v‖ + 2*P*T*b^13*‖u‖*‖v‖ +
        2*(P+P*T)*T*b^13*‖u‖*‖v‖ + 2*T^2*b^13*‖u‖*‖v‖ :=
      add_le_add (add_le_add (add_le_add (add_le_add hBase hFirst) hSecond) hThird) hFourth
    _ = _ := by ring

end QG.Scalar.Scattering
