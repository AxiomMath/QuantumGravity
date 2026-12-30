import QG.Scalar.Integration.Operations.RegisteredClockControls
import QG.Scalar.Integration.Operations.InstalledDyadicClockSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt

/-! An explicit base schedule and its installation on the selected dyads. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH QG.Canonical.ClockMargins
open QG.Scalar.Barriers (apertureStep apertureStep_spec)

private theorem radius_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem log_radius (j : ℕ) : Real.log (r j) = (j : ℝ) * Real.log 2 := by
  rw [r, Real.log_pow]

/-- A slow, positive height, also available as a threshold or bandwidth. -/
def registeredClockGrowth (j : ℕ) : ℝ := 100 + j

theorem registeredClockGrowth_slow :
    Tendsto registeredClockGrowth atTop atTop ∧ subpower atTop r registeredClockGrowth 0 ∧
      ∀ j, 0 < registeredClockGrowth j := by
  have hNat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨tendsto_atTop_mono (fun j => by unfold registeredClockGrowth; linarith) hNat,
    ?_, fun j => by unfold registeredClockGrowth; positivity⟩
  intro ε hε
  let c := ε * Real.log 2
  have hc : 0 < c := mul_pos hε (Real.log_pos (by norm_num))
  have h₀ := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 c hc).comp hNat).const_mul 100
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hNat
  have hLim : Tendsto (fun j : ℕ => registeredClockGrowth j * Real.exp (-c * (j : ℝ)))
      atTop (𝓝 0) := by
    convert h₀.add h₁ using 1
    · ext j
      simp only [Function.comp_apply, Real.rpow_zero, Real.rpow_one, one_mul, registeredClockGrowth]
      ring
    · ring_nf
  filter_upwards [hLim.eventually_lt_const zero_lt_one] with j hj
  rw [abs_of_pos (by unfold registeredClockGrowth; positivity), zero_add,
    Real.rpow_def_of_pos (radius_pos j), log_radius, show (j : ℝ) * Real.log 2 * ε = c * j by
      unfold c; ring]
  have hExp : Real.exp (-c * (j : ℝ)) = (Real.exp (c * (j : ℝ)))⁻¹ := by
    rw [show -c * (j : ℝ) = -(c * (j : ℝ)) by ring, Real.exp_neg]
  rw [hExp, ← div_eq_mul_inv] at hj
  exact ((div_lt_iff₀ (Real.exp_pos _)).1 hj).le.trans_eq (one_mul _)

theorem registeredClockGrowth_monotone : Monotone registeredClockGrowth := by
  intro j k hjk
  exact add_le_add_right (Nat.cast_le.mpr hjk : (j : ℝ) ≤ (k : ℝ)) 100

theorem registeredClockGrowth_aperture (j : ℕ) :
    1 + Real.log (r j) ≤ registeredClockGrowth j := by
  rw [log_radius, registeredClockGrowth]
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) j)
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem growth_adjacent (j : ℕ) :
    registeredClockGrowth (j + 1) / registeredClockGrowth j ∈ Icc 1 1.02 := by
  have hp := registeredClockGrowth_slow.2.2 j
  refine ⟨(le_div_iff₀ hp).2 ?_, (div_le_iff₀ hp).2 ?_⟩
  · simpa only [one_mul] using registeredClockGrowth_monotone (Nat.le_succ j)
  · simp only [registeredClockGrowth, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) j]

private def baseDepth (j : ℕ) : ℕ := Nat.sqrt j + 1

private theorem baseDepth_slow :
    Tendsto (fun j => (baseDepth j : ℝ)) atTop atTop ∧
      subpower atTop r (fun j => (baseDepth j : ℝ)) 0 ∧ ∀ j, 0 < (baseDepth j : ℝ) := by
  refine ⟨tendsto_natCast_atTop_atTop.comp ?_, ?_, fun j => by unfold baseDepth; positivity⟩
  · apply tendsto_atTop.2
    intro b
    exact (eventually_ge_atTop (b ^ 2)).mono fun j hj =>
      (Nat.le_sqrt'.2 hj).trans (Nat.le_succ _)
  · intro ε hε
    filter_upwards [registeredClockGrowth_slow.2.1 ε hε] with j hj
    have hDepth : (baseDepth j : ℝ) ≤ registeredClockGrowth j := by
      have h : (Nat.sqrt j : ℝ) ≤ j := Nat.cast_le.mpr (Nat.sqrt_le_self j)
      simp only [baseDepth, registeredClockGrowth, Nat.cast_add, Nat.cast_one]
      linarith
    rw [abs_of_nonneg (Nat.cast_nonneg (baseDepth j))]
    exact hDepth.trans ((le_abs_self _).trans hj)

private def unroundedBaseClock (floor : ℕ) (Λ band : ℕ → ℝ)
    (hΛ : Tendsto Λ atTop atTop ∧ subpower atTop r Λ 0 ∧ ∀ j, 0 < Λ j)
    (hBand : Tendsto band atTop atTop ∧ subpower atTop r band 0 ∧ ∀ j, 0 < band j)
    (hAperture : ∀ j, 1 + Real.log (r j) ≤ band j) : Schedule where
  floor := floor
  h := registeredClockGrowth
  Λ := Λ
  band := band
  m := baseDepth
  ζ := fun _ => 1 / 8
  slow := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact registeredClockGrowth_slow
    · exact hΛ
    · exact hBand
    · exact baseDepth_slow
  adjacent := growth_adjacent
  aperture := hAperture
  χ := dyadicGate floor
  support := dyadicGate_support floor
  unit := dyadicGate_unit floor
  lowχ := dyadicLowGate floor
  inactive := dyadicGate_inactive floor
  q := apertureStep 1 2
  b := apertureStep (5 / 2) 3
  trigger := ⟨apertureStep_spec (by norm_num), apertureStep_spec (by norm_num)⟩
  B := registeredClockSpeed
  speed := registeredClockSpeed_spec
  clip := registeredClockClip
  security := registeredClockClip_spec

/-- Construct the base clock without any supplied schedule, preserving
the earlier bandwidth and starting threshold as literal fields. -/
def registeredBaseClock (floor : ℕ) (Λ band : ℕ → ℝ)
    (hΛ : Tendsto Λ atTop atTop ∧ subpower atTop r Λ 0 ∧ ∀ j, 0 < Λ j)
    (hBand : Tendsto band atTop atTop ∧ subpower atTop r band 0 ∧ ∀ j, 0 < band j)
    (hAperture : ∀ j, 1 + Real.log (r j) ≤ band j) : Schedule :=
  withRoundedClockMesh (unroundedBaseClock floor Λ band hΛ hBand hAperture)

private theorem baseDepth_gain_tendsto (s : Schedule) (hDepth : s.m = baseDepth) :
    Tendsto (gain s) atTop atTop := by
  let u (j : ℕ) := Real.sqrt (j : ℝ)
  have hu : Tendsto u atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hc : 0 < Real.log 2 / 18 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hExp := Real.tendsto_exp_atTop.comp (hu.const_mul_atTop hc)
  apply tendsto_atTop_mono' atTop ?_ hExp
  filter_upwards [hu.eventually_ge_atTop 1] with j hOne
  have hNat : (Nat.sqrt j : ℝ) ≤ u j :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' j)
  have hDen : (baseDepth j : ℝ) + 16 ≤ 18 * u j := by
    simp only [baseDepth, Nat.cast_add, Nat.cast_one]
    linarith
  have hDenPos : 0 < (baseDepth j : ℝ) + 16 := by positivity
  have hQuot : u j / 18 ≤ (j : ℝ) / ((baseDepth j : ℝ) + 16) := by
    apply (div_le_div_iff₀ (by norm_num) hDenPos).2
    calc
      u j * ((baseDepth j : ℝ) + 16) ≤ u j * (18 * u j) :=
        mul_le_mul_of_nonneg_left hDen (Real.sqrt_nonneg (j : ℝ))
      _ = (j : ℝ) * 18 := by
        rw [← mul_assoc, mul_comm (u j) 18, mul_assoc,
          show u j * u j = (j : ℝ) from Real.mul_self_sqrt (Nat.cast_nonneg j), mul_comm]
  change Real.exp (Real.log 2 / 18 * u j) ≤ gain s j
  rw [gain, hDepth, Real.rpow_def_of_pos (radius_pos j), log_radius]
  apply Real.exp_le_exp.mpr
  calc
    Real.log 2 / 18 * u j = u j / 18 * Real.log 2 := by ring
    _ ≤ (j : ℝ) / ((baseDepth j : ℝ) + 16) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hQuot (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    _ = (j : ℝ) * Real.log 2 * (1 / ((baseDepth j : ℝ) + 16)) := by ring

theorem registeredBaseClock_mesh (floor : ℕ) (Λ band : ℕ → ℝ)
    (hΛ : Tendsto Λ atTop atTop ∧ subpower atTop r Λ 0 ∧ ∀ j, 0 < Λ j)
    (hBand : Tendsto band atTop atTop ∧ subpower atTop r band 0 ∧ ∀ j, 0 < band j)
    (hAperture : ∀ j, 1 + Real.log (r j) ≤ band j) :
    mesh (registeredBaseClock floor Λ band hΛ hBand hAperture) :=
  withRoundedClockMesh_mesh _ (baseDepth_gain_tendsto _ rfl)

variable {A : ScheduleInputs} (S : StageSchedule A)

/-- Install the common dyadic depth and heights on the constructed base. -/
def StageSchedule.registeredDyadicClock (p : ℕ → ℕ) (hStart : ∀ n, S.start n = r (p n))
    (hGap : ∀ n, p n + 12 ≤ p (n + 1)) (floor : ℕ) (Λ band : ℕ → ℝ)
    (hΛ : Tendsto Λ atTop atTop ∧ subpower atTop r Λ 0 ∧ ∀ j, 0 < Λ j)
    (hBand : Tendsto band atTop atTop ∧ subpower atTop r band 0 ∧ ∀ j, 0 < band j)
    (hAperture : ∀ j, 1 + Real.log (r j) ≤ band j) : Schedule :=
  S.installedDyadicClockSchedule (registeredBaseClock floor Λ band hΛ hBand hAperture)
    (S.dyadicDepth_spacing p hStart hGap).1

theorem StageSchedule.registeredDyadicClock_spec (p : ℕ → ℕ)
    (hStart : ∀ n, S.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1))
    (floor : ℕ) (Λ band : ℕ → ℝ)
    (hΛ : Tendsto Λ atTop atTop ∧ subpower atTop r Λ 0 ∧ ∀ j, 0 < Λ j)
    (hBand : Tendsto band atTop atTop ∧ subpower atTop r band 0 ∧ ∀ j, 0 < band j)
    (hAperture : ∀ j, 1 + Real.log (r j) ≤ band j)
    (hThreshold : Monotone Λ) (width : ℕ) (hw : 0 < width) :
    let σ := S.registeredDyadicClock p hStart hGap floor Λ band hΛ hBand hAperture
    σ.floor = floor ∧ σ.Λ = Λ ∧ σ.band = band ∧ σ.m = S.dyadicDepth ∧
      mesh σ ∧ Nonempty (ScheduleBounds σ) := by
  exact ⟨rfl, rfl, rfl, rfl,
    S.installedDyadicClockSchedule_spec p hStart hGap
      (registeredBaseClock floor Λ band hΛ hBand hAperture) hThreshold width hw⟩

end QG.Scalar.Integration
