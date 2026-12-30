import QG.Scalar.Integration.Operations.DyadicGainGrowth
import QG.Scalar.Integration.Operations.DyadicStageSelection
import QG.Canonical.BlackHoles.ClockMargins

/-! The same lower gain estimate holds on the entire enlarged clock list. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH QG.Canonical.ClockMargins
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

private theorem dyad_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem dyad_mono : Monotone r := by
  unfold r
  exact pow_right_mono₀ (by norm_num)

private theorem neighbouring_radial_bounds {R : ℝ} {j width : ℕ}
    (h : neighbouring width R j) :
    R ≤ (4 * r width) * r j ∧ r j ≤ (4 * r width) * R := by
  obtain ⟨k, ⟨hL, hU⟩, hj, hk⟩ := h
  have hAdd (l : ℕ) : r (l + width) = r l * r width := pow_add ..
  have h₁ := (dyad_mono hk).trans_eq (hAdd j)
  have h₂ := (dyad_mono hj).trans_eq (hAdd k)
  constructor
  · nlinarith only [hL, h₁]
  · calc
      _ ≤ r k * r width := h₂
      _ ≤ (4 * R) * r width := mul_le_mul_of_nonneg_right hU (dyad_pos width).le
      _ = _ := by ring

private theorem has_neighbouring (width : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    {j | neighbouring width R j}.Nonempty := by
  have hLarge : ∃ j, R ≤ r j := (radialDyad_tendsto.eventually_ge_atTop R).exists
  let j := Nat.find hLarge
  have hJ : R ≤ r j := Nat.find_spec hLarge
  refine ⟨j, active_neighbouring ?_⟩
  refine ⟨by linarith, ?_⟩
  cases hj : j with
  | zero => simpa [r, pow_zero] using (show (1 : ℝ) ≤ 4 * R by linarith)
  | succ k =>
    have hk : k < j := by omega
    have hBelow : r k < R := lt_of_not_ge (Nat.find_min hLarge hk)
    rw [show r k.succ = 2 * r k by simp [r, pow_succ, mul_comm]]
    linarith

private theorem gain_one_le (s : Schedule) (j : ℕ) : 1 ≤ gain s j := by
  unfold gain
  exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)

/-- Growth for the certified enlarged set, with the actual minimum of its
gains and each fixed logarithmic power of the physical radius. -/
theorem StageSchedule.minimumGain_logPower {A : ScheduleInputs} (S : StageSchedule A)
    (s : Schedule) (hm : s.m = S.dyadicDepth) (width p : ℕ) :
    Tendsto (fun R => (1 + Real.log R) ^ p / minimumGain s width R) atTop (𝓝 0) := by
  let C : ℝ := 4 * r width
  have hC : 0 < C := mul_pos (by norm_num) (dyad_pos width)
  have hAt (R : ℝ) (hR : 1 ≤ R) : 1 ≤ minimumGain s width R := by
    apply le_csInf ((has_neighbouring width hR).image (gain s))
    rintro _ ⟨j, _, rfl⟩
    exact gain_one_le s j
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hE : 0 < ε / (2 : ℝ) ^ (p + 1) := by positivity
  have hLate := (S.dyadicGain_logPower s hm p).eventually_lt_const hE
  obtain ⟨N, hN⟩ := eventually_atTop.1 hLate
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C * r N),
    eventually_ge_atTop (C * C)] with R hR hLarge hLog
  let u := 1 + Real.log R
  let M := minimumGain s width R
  have hMp : 0 < M := zero_lt_one.trans_le (hAt R hR)
  have hu : 0 ≤ u := by dsimp [u]; linarith [Real.log_nonneg hR]
  have hPoint (j : ℕ) (hj : neighbouring width R j) :
      u ^ p / (ε / 2) ≤ gain s j := by
    obtain ⟨hBound, _⟩ := neighbouring_radial_bounds hj
    change R ≤ C * r j at hBound
    have hBelow : r N ≤ r j := le_of_mul_le_mul_left (hLarge.trans hBound) hC
    have hIndex : N ≤ j := by
      by_contra! h
      exact (not_lt_of_ge hBelow) (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h)
    have hBig : C ≤ r j := le_of_mul_le_mul_left (hLog.trans hBound) hC
    have hlog := Real.log_le_log (zero_lt_one.trans_le hR) hBound
    rw [Real.log_mul hC.ne' (dyad_pos j).ne'] at hlog
    have hCompare : u ≤ 2 * (1 + Real.log (r j)) := by
      dsimp [u]
      linarith [Real.log_le_log hC hBig]
    have hGain : 0 < gain s j := zero_lt_one.trans_le (gain_one_le s j)
    have hNumer : u ^ p ≤ (2 : ℝ) ^ p * (1 + Real.log (r j)) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hu hCompare _
    have hLow := (div_lt_iff₀ hGain).1 (hN j hIndex)
    apply (div_le_iff₀ (by positivity : 0 < ε / 2)).2
    refine hNumer.trans (le_of_lt ?_)
    calc
      _ < (2 : ℝ) ^ p * (ε / (2 : ℝ) ^ (p + 1) * gain s j) :=
        mul_lt_mul_of_pos_left hLow (by positivity)
      _ = gain s j * (ε / 2) := by rw [pow_succ]; field_simp
  have hMin : u ^ p / (ε / 2) ≤ M := by
    apply le_csInf ((has_neighbouring width hR).image (gain s))
    rintro _ ⟨j, hj, rfl⟩
    exact hPoint j hj
  have hFinal : u ^ p / M ≤ ε / 2 := (div_le_iff₀ hMp).2 (by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < ε / 2)).1 hMin)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg hu _) hMp.le)]
  exact hFinal.trans_lt (by linarith)


private theorem neighbouring_index_le {width j k : ℕ} {R : ℝ}
    (hj : neighbouring width R j) (hk : neighbouring width R k) :
    j ≤ k + (2 * width + 4) := by
  apply le_of_not_gt
  intro h
  have hLess : r (k + (2 * width + 4)) < r j :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h
  have hUpper := (neighbouring_radial_bounds hj).2.trans
    (mul_le_mul_of_nonneg_left (neighbouring_radial_bounds hk).1 (mul_nonneg (by norm_num) (dyad_pos width).le))
  have he : r (k + (2 * width + 4)) = (4 * r width) * ((4 * r width) * r k) := by
    have hPow : r (2 * width + 4) = 16 * r width * r width := by
      unfold r
      rw [show 2 * width + 4 = width + width + 4 by omega, pow_add, pow_add]
      norm_num
      ring
    change (2 : ℝ) ^ (k + (2 * width + 4)) = _
    rw [pow_add]
    change r k * r (2 * width + 4) = _
    rw [hPow]
    ring
  exact (not_lt_of_ge hUpper) (he ▸ hLess)

private theorem depth_le_add_of_near (m : ℕ → ℕ) (hMono : Monotone m)
    (hStep : ∀ j, m (j + 1) ≤ m j + 1) {j k D : ℕ} (h : j ≤ k + D) :
    m j ≤ m k + D := by
  have hAll (q : ℕ) : m (k + q) ≤ m k + q := by
    induction q with
    | zero => simp
    | succ q hq =>
      have h' : m (k + (q + 1)) ≤ m (k + q) + 1 := by
        simpa only [← Nat.add_assoc] using hStep (k + q)
      exact h'.trans (by simpa only [Nat.add_assoc] using Nat.add_le_add_right hq 1)
  exact (hMono h).trans (hAll D)

private theorem minimumGain_attained (s : Schedule) (width : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ k, neighbouring width R k ∧ minimumGain s width R = gain s k := by
  let U := {j | neighbouring width R j}
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (radialDyad_tendsto.eventually_gt_atTop ((4 * r width) * R))
  have hf : U.Finite := (finite_lt_nat N).subset fun j hj => by
    exact lt_of_not_ge fun hjN => (not_lt_of_ge (neighbouring_radial_bounds hj).2) (hN j hjN)
  obtain ⟨k, hk, hMin⟩ := Set.exists_min_image U (gain s) hf (has_neighbouring width hR)
  have hLower : ∀ v ∈ gain s '' U, gain s k ≤ v := by
    rintro _ ⟨j, hj, rfl⟩
    exact hMin j hj
  have hNonempty : (gain s '' U).Nonempty := ⟨_, mem_image_of_mem _ hk⟩
  refine ⟨k, hk, le_antisymm ?_ (le_csInf hNonempty hLower)⟩
  apply csInf_le ⟨gain s k, hLower⟩
  exact mem_image_of_mem _ hk

/-- The upper comparison uses only the bounded depth increase on a fixed
neighbourhood of dyads. The minimum is taken over the certified enlarged
list, which has an actual attaining dyad. -/
theorem StageSchedule.minimumGain_comparable {A : ScheduleInputs} (S : StageSchedule A)
    (s : Schedule) (hm : s.m = S.dyadicDepth)
    (hStep : ∀ j, s.m (j + 1) ≤ s.m j + 1) (width : ℕ) :
    ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ j, neighbouring width R j →
      (minimumGain s width R) ^ (1 - ε) ≤ gain s j ∧
      gain s j ≤ (minimumGain s width R) ^ (1 + ε) := by
  intro ε hε
  let d := 2 * width + 4
  let η := min 1 (ε / 3)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 3 := min_le_right _ _
  have hηsq : (1 + η) ^ 2 ≤ 1 + ε := by
    nlinarith only [hηε, mul_nonneg hη.le (sub_nonneg.mpr hη₁)]
  have hmMono : Monotone s.m := by
    rw [hm]
    exact fun _ _ h => max_le_max le_rfl (S.indexMonotone (dyad_mono h))
  have hmTop : Tendsto (fun j => (s.m j : ℝ)) atTop atTop := by
    rw [hm]
    exact (S.dyadicDepth_spec).1
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((d : ℝ) / η) |>.and
      (hmTop.eventually_ge_atTop ((d : ℝ) / η)))
  let C := 4 * r width
  have hC : 0 < C := mul_pos (by norm_num) (dyad_pos width)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C * r N)] with R hR hLate j hj
  obtain ⟨k, hk, hAttain⟩ := minimumGain_attained s width hR
  have hMin : minimumGain s width R ≤ gain s j := by
    have hMem : gain s j ∈ gain s '' {l | neighbouring width R l} :=
      mem_image_of_mem _ (show j ∈ {l | neighbouring width R l} from hj)
    have hBdd : BddBelow (gain s '' {l | neighbouring width R l}) := by
      refine ⟨1, ?_⟩
      rintro v ⟨l, _, he⟩
      rw [← he]
      exact gain_one_le s l
    exact csInf_le hBdd hMem
  refine ⟨?_, ?_⟩
  · rw [hAttain] at hMin ⊢
    have hLower : (gain s k) ^ (1 - ε) ≤ gain s k := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (gain_one_le s k) (show 1 - ε ≤ 1 by linarith)
    exact hLower.trans hMin
  · have hIndex (l : ℕ) (hl : neighbouring width R l) : N ≤ l := by
      have hBound : R ≤ C * r l := (neighbouring_radial_bounds hl).1
      have hLe := le_of_mul_le_mul_left (hLate.trans hBound) hC
      by_contra! h
      exact (not_lt_of_ge hLe) (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h)
    have hjk : (j : ℝ) ≤ (k : ℝ) + d := by exact_mod_cast (neighbouring_index_le hj hk)
    have hmk : (s.m k : ℝ) ≤ (s.m j : ℝ) + d := by
      exact_mod_cast (depth_le_add_of_near s.m hmMono hStep (neighbouring_index_le hk hj))
    have hDj : (d : ℝ) ≤ (s.m j : ℝ) * η := (div_le_iff₀ hη).1 (hN j (hIndex j hj)).2
    have hDk : (d : ℝ) ≤ (k : ℝ) * η := (div_le_iff₀ hη).1 (hN k (hIndex k hk)).1
    have hJ : (j : ℝ) ≤ (1 + η) * (k : ℝ) := by nlinarith only [hjk, hDk]
    have hD : (s.m k : ℝ) + 16 ≤ (1 + η) * ((s.m j : ℝ) + 16) := by
      nlinarith only [hmk, hDj, hη]
    have hDenomJ : 0 < (s.m j : ℝ) + 16 := by positivity
    have hDenomK : 0 < (s.m k : ℝ) + 16 := by positivity
    have hRate : (j : ℝ) / ((s.m j : ℝ) + 16) ≤
        (1 + ε) * ((k : ℝ) / ((s.m k : ℝ) + 16)) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hDenomJ hDenomK).2
      calc
        _ ≤ ((1 + η) * (k : ℝ)) * ((1 + η) * ((s.m j : ℝ) + 16)) :=
          mul_le_mul hJ hD hDenomK.le (by positivity)
        _ = (1 + η) ^ 2 * (k : ℝ) * ((s.m j : ℝ) + 16) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hηsq (Nat.cast_nonneg _))
          hDenomJ.le
    have hGain (l : ℕ) : Real.log (gain s l) = Real.log 2 * ((l : ℝ) / ((s.m l : ℝ) + 16)) := by
      rw [gain, Real.log_rpow (dyad_pos l), r, Real.log_pow]
      ring
    rw [hAttain]
    apply (Real.log_le_log_iff (zero_lt_one.trans_le (gain_one_le s j))
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (gain_one_le s k)) _)).1
    rw [Real.log_rpow (zero_lt_one.trans_le (gain_one_le s k)), hGain, hGain]
    calc
      _ ≤ Real.log 2 * ((1 + ε) * ((k : ℝ) / ((s.m k : ℝ) + 16))) :=
        mul_le_mul_of_nonneg_left hRate (Real.log_nonneg (by norm_num))
      _ = _ := by ring


/-- The separated common stage selection supplies all the gain and step
conditions for the certified neighbourhood. Monotonicity of the
installed threshold is the remaining schedule input here. -/
def StageSchedule.clockScheduleBounds {A : ScheduleInputs} (S : StageSchedule A)
    (p : ℕ → ℕ) (hStart : ∀ n, S.start n = r (p n))
    (hGap : ∀ n, p n + 12 ≤ p (n + 1)) (s : Schedule) (hm : s.m = S.dyadicDepth)
    (hThreshold : Monotone s.Λ) (width : ℕ) (hw : 0 < width) :
    ScheduleBounds s where
  neighbours := width
  includesAdjacent := hw
  thresholds := hThreshold
  steps := by rw [hm]; exact (S.dyadicDepth_spacing p hStart hGap).1
  separated := by rw [hm]; exact (S.dyadicDepth_spacing p hStart hGap).2
  growth := S.minimumGain_logPower s hm width
  comparableGains := S.minimumGain_comparable s hm (fun j => by
    have h := (S.dyadicDepth_spacing p hStart hGap).1 j
    rw [hm]
    omega) width

end QG.Scalar.Integration
