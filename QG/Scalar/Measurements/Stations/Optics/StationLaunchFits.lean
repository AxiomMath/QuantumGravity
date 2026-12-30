import QG.Scalar.Measurements.Stations.Readout.StationReservedPlacement

/-! The predicted reader fits its reserved cell with one band step available for transfer. -/

noncomputable section
open Set Metric

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.Stations QG.Canonical.StationPlacement
open QG.ScalarModel.Stations (Record)
open QG.Canonical.StationRows (Group)

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {w : Field x} {N m : ℕ} {k : Scale N} {b L C : ℝ}
  {χ : Test} {H : Harmonics} {P : Prior e χ b H}

private theorem stationLaunchFits_timing {a d η : ℝ} (T : PilotPlan w P N L C) (cell : Fin m → Cell)
    (G : StationReservedGeometry T cell a d η) (hN : 0 < N)
    (hSmall : 6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d)
    (r : Record) (hr : r ∈ T.records) (i : Group k m) (u t σ : ℝ) :
    let D := P.D (T.estimate r).val
    StationReservedCentre D (cell i.2.2) u →
    t = date D u - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i →
    2*σ = stationReaderWidth k b →
    ∀ v ∈ hits D (cell i.2.2),
      t+σ+(C/2-a-1)*(b/N) ≤ date D v ∧
        date D v-(t-σ) ≤ (C/2+a+1)*(b/N) := by
  intro D hCentre hDate hPulse v hv
  have hb : 0 < b := D.regular.2.2.2.2.1
  let Δ := b/(N:ℝ)
  let off := stationRowOffset (stationReaderWidth k b) i
  have hWidth := stationReaderWidth_pos k hb hN
  have hσ : 0 ≤ σ := by linarith only [hPulse, hWidth]
  have hBudget : 5*(k.s:ℝ)*stationReaderWidth k b ≤ Δ := (stationRowWidth_budget k hb hN hSmall).1
  obtain ⟨hOff₀, hOffWidth⟩ := stationRowOffset_le (stationReaderWidth k b) hWidth.le i
  change 0 ≤ off at hOff₀
  change off + stationReaderWidth k b ≤ _ at hOffWidth
  have hOffσ : off+σ ≤ Δ := by linarith only [hOffWidth, hBudget, hPulse, hσ]
  have hσΔ : σ ≤ Δ := by linarith only [hOff₀, hOffσ]
  have hSchedule : t = date D u - (C/2)*Δ + off := by
    rw [hDate]
    dsimp only [Δ, off]
    ring
  have hDist : |date D v - date D u| ≤ a*Δ := G.distortion r hr i.2.2 u hCentre v hv
  obtain ⟨hLo, hHi⟩ := abs_le.mp hDist
  change t+σ+(C/2-a-1)*Δ ≤ date D v ∧ date D v-(t-σ) ≤ (C/2+a+1)*Δ
  rw [hSchedule, sub_mul, sub_mul, one_mul, add_mul, add_mul, one_mul]
  exact ⟨by linarith only [hLo, hOffσ], by linarith only [hHi, hOff₀, hσΔ]⟩

/-- Every point within one band step of the reserved hit lies after the pulse. -/
theorem stationLaunchAfter {a d η : ℝ} (T : PilotPlan w P N L C) (cell : Fin m → Cell)
    (G : StationReservedGeometry T cell a d η) (hN : 0 < N) (hC : 8*(a+4) ≤ C)
    (hSmall : 6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d)
    (r : Record) (hr : r ∈ T.records) (i : Group k m) (u t σ : ℝ) :
    let D := P.D (T.estimate r).val
    StationReservedCentre D (cell i.2.2) u →
    t = date D u - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i →
    2*σ = stationReaderWidth k b →
    ∀ q : Four, (∃ v ∈ hits D (cell i.2.2), ∃ n : Space3,
      dist q (radialMap D.q (0,v) n) ≤ b/N) → t+σ < q.1 := by
  intro D hCentre hDate hPulse q hClose
  obtain ⟨v, hv, n, hDist⟩ := hClose
  have hΔ : 0 < b/(N:ℝ) := div_pos D.regular.2.2.2.2.1 (Nat.cast_pos.mpr hN)
  have hMargin := mul_lt_mul_of_pos_right (show (1:ℝ) < C/2-a-1 by
    linarith only [hC, G.nonnegative]) hΔ
  have hTiming := (stationLaunchFits_timing T cell G hN hSmall r hr i u t σ
    hCentre hDate hPulse v hv).1
  have hTime : |q.1-date D v| ≤ b/N :=
    (by
      rw [Prod.dist_eq, max_le_iff] at hDist
      simpa only [Real.dist_eq, radialMap, date] using hDist.1)
  linarith only [hTiming, hMargin, (abs_le.mp hTime).1]

private theorem stationLaunchFits_direction {y n : Space3} {R ρ : ℝ} (hρ : 0 < ρ)
    (hR : ρ ≤ R) (hn : ‖n‖ = 1) (hNear : dist y (R • n) < min (ρ/2) (ρ^2/4)) :
    y ≠ 0 ∧ dist (direction y) n < ρ/2 ∧
      dist y (R • direction y) ≤ dist y (R • n) := by
  have hR₀ := hρ.trans_le hR
  have hRNorm : ‖R • n‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR₀.le, hn, mul_one]
  have hRadial := abs_norm_sub_norm_le y (R • n)
  rw [hRNorm, ← dist_eq_norm] at hRadial
  have hy : y ≠ 0 := by
    intro he
    have hClose := hNear.trans_le (min_le_left _ _)
    rw [he, dist_zero_left, hRNorm] at hClose
    linarith only [hρ, hR, hClose]
  have hyNorm := norm_pos_iff.mpr hy
  have hDir : ‖direction y‖ = 1 := by
    rw [direction, norm_smul, norm_inv, Real.norm_of_nonneg hyNorm.le, inv_mul_cancel₀ hyNorm.ne']
  have hScale : y = ‖y‖ • direction y := by
    rw [direction, smul_smul, mul_inv_cancel₀ hyNorm.ne', one_smul]
  have hBest : dist y (R • direction y) ≤ dist y (R • n) := calc
    _ = dist (‖y‖ • direction y) (R • direction y) :=
      congrArg (fun q => dist q (R • direction y)) hScale
    _ = |‖y‖-R| := by rw [dist_eq_norm, ← sub_smul, norm_smul, hDir, mul_one, Real.norm_eq_abs]
    _ ≤ _ := hRadial
  refine ⟨hy, lt_of_mul_lt_mul_left ?_ hR₀.le, hBest⟩
  calc
    R * dist (direction y) n = dist (R • direction y) (R • n) := by
      rw [dist_smul₀, Real.norm_of_nonneg hR₀.le]
    _ ≤ dist (R • direction y) y + dist y (R • n) := dist_triangle _ _ _
    _ ≤ 2*dist y (R • n) := by rw [dist_comm (R • direction y) y]; linarith only [hBest]
    _ < R*(ρ/2) := by
      have hClose := hNear.trans_le (min_le_right _ _)
      have hScaleR := mul_le_mul_of_nonneg_right hR (half_pos hρ).le
      nlinarith only [hClose, hScaleR]

theorem stationLaunchFits {a d η ρ : ℝ} (T : PilotPlan w P N L C) (cell : Fin m → Cell)
    (G : StationReservedGeometry T cell a d η) (hN : 0 < N) (hC : 8*(a+4) ≤ C)
    (hSmall : 6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d)
    (hρ : 0 < ρ) (hSize : C*(b/N) < min (ρ/2) (ρ^2/4))
    (r : Record) (hr : r ∈ T.records) (i : Group k m) (u t σ : ℝ) :
    let D := P.D (T.estimate r).val
    StationReservedCentre D (cell i.2.2) u →
    t = date D u - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i →
    2*σ = stationReaderWidth k b →
    ∀ K : Footprint,
    (∃ ε > (0:ℝ), ∀ s ∈ Icc (t-σ) (t+σ), s ∈ D.slab ∧
      ∀ y ∈ K s, ball (s,y) ε ⊆ D.domain) →
    (∀ s ∈ Icc (t-σ) (t+σ), ∀ y ∈ K s,
      ∃ q : Four, dist y q.2 ≤ 3/2*(q.1-s) ∧
        ∃ v ∈ hits D (cell i.2.2), ∃ n : Space3, ‖n‖ = 1 ∧
          ball n ρ ⊆ (P.disks i.2.1).region ∧ ρ ≤ (D.q (0,v)).2 ∧
          dist q (radialMap D.q (0,v) n) ≤ b/N) →
    fits D D.domain (hits D (cell i.2.2)) (P.disks i.2.1) (C*b/N-b/N)
      (Icc (t-σ) (t+σ)) K := by
  intro D hCentre hDate hPulse K hClear hReach
  obtain ⟨ε, hε, hDomain⟩ := hClear
  let Δ := b/(N:ℝ)
  have hΔ : 0 < Δ := div_pos D.regular.2.2.2.2.1 (Nat.cast_pos.mpr hN)
  have hRoom : (3/2 : ℝ)*(C/2+a+2)+1 ≤ C-1 := by linarith only [hC, G.nonnegative]
  have hLagRoom : C/2+a+1 ≤ C-1 := by linarith only [hC, G.nonnegative]
  have hLagPos : 0 ≤ C/2-a-1 := by linarith only [hC, G.nonnegative]
  have hCoordRoom := mul_le_mul_of_nonneg_right hRoom hΔ.le
  have hTimeRoom := mul_le_mul_of_nonneg_right hLagRoom hΔ.le
  refine ⟨min ε (ρ/2), lt_min hε (half_pos hρ), fun s hs => ⟨(hDomain s hs).1, ?_⟩⟩
  intro y hy
  obtain ⟨q, hSpeed, v, hv, n, hn, hDisk, hR, hClose⟩ := hReach s hs y hy
  let R := (D.q (0,v)).2
  have hTiming := stationLaunchFits_timing T cell G hN hSmall r hr i u t σ hCentre hDate hPulse v hv
  have hAfter : s ≤ date D v := hs.2.trans ((le_add_of_nonneg_right
    (mul_nonneg hLagPos hΔ.le)).trans hTiming.1)
  have hLag : date D v-s ≤ (C/2+a+1)*Δ := by linarith only [hs.1, hTiming.2]
  rw [Prod.dist_eq, max_le_iff] at hClose
  have hTime : |q.1-date D v| ≤ Δ := by
    simpa only [Real.dist_eq, radialMap, date] using hClose.1
  have hSpace : dist q.2 (R • n) ≤ Δ := hClose.2
  have hArrival : q.1-s ≤ (C/2+a+2)*Δ := by
    nlinarith only [hLag, (abs_le.mp hTime).2]
  have hDistance : dist y (R • n) ≤ C*Δ-Δ := by
    have hTri := (dist_triangle y q.2 (R • n)).trans (add_le_add hSpeed hSpace)
    nlinarith only [hCoordRoom, hTri, hArrival]
  have hNear : dist y (R • n) < min (ρ/2) (ρ^2/4) :=
    (hDistance.trans (sub_le_self _ hΔ.le)).trans_lt hSize
  obtain ⟨hy₀, hDir, hBest⟩ := stationLaunchFits_direction hρ hR hn hNear
  change ball (s,y) (min ε (ρ/2)) ⊆ D.domain ∧ y ≠ 0 ∧
    ball (direction y) (min ε (ρ/2)) ⊆ (P.disks i.2.1).region ∧
    ∃ v ∈ hits D (cell i.2.2), dist (s,y) (radialMap D.q (0,v) (direction y)) ≤ C*b/N-b/N
  refine ⟨(ball_subset_ball (min_le_left _ _)).trans ((hDomain s hs).2 y hy), hy₀, ?_,
    v, hv, ?_⟩
  · intro n' hn'
    apply hDisk
    exact mem_ball.mpr ((dist_triangle n' (direction y) n).trans_lt
      (by linarith only [(mem_ball.mp hn').trans_le (min_le_right _ _), hDir]))
  · rw [Prod.dist_eq, max_le_iff, mul_div_assoc]
    change dist s (date D v) ≤ C*Δ-Δ ∧ dist y (R • direction y) ≤ C*Δ-Δ
    refine ⟨?_, hBest.trans hDistance⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hAfter), neg_sub]
    nlinarith only [hLag, hTimeRoom]

end QG.Scalar.Measurements.Stations
