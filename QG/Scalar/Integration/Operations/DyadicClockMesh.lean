import QG.Scalar.Integration.Operations.Schedule
import QG.ScalarModel.BlackHoles.ClockScale
import Mathlib.Analysis.SpecificLimits.Basic

/-! Choose the exact reciprocal mesh after selecting the common gain. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH

private theorem radialDyad_pos (j : ℕ) : 0 < r j := by unfold r; positivity

private theorem radialDyad_one_le (j : ℕ) : 1 ≤ r j :=
  one_le_pow₀ (by norm_num)

private theorem radialDyad_tendsto : Tendsto r atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- Count the whole mesh units above the positive continuous target. -/
def roundedClockMeshCount (s : Schedule) (j : ℕ) : ℕ :=
  ⌈r j / (8 * gain s j ^ 4)⌉₊

def roundedClockMesh (s : Schedule) (j : ℕ) : ℝ :=
  1 / (8 * roundedClockMeshCount s j)

private theorem clockGain_pos (s : Schedule) (j : ℕ) : 0 < gain s j :=
  Real.rpow_pos_of_pos (radialDyad_pos j) _

/-- The continuous number of mesh units grows even before imposing the
clock-speed estimate. The fourth power of the gain costs at most a
quarter of the dyadic exponent. -/
private theorem meshTarget_tendsto (s : Schedule) :
    Tendsto (fun j => r j / (8 * gain s j ^ 4)) atTop atTop := by
  have hLower : Tendsto (fun j => r j ^ (3 / 4 : ℝ) / 8) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp radialDyad_tendsto)
      |>.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono (fun j => ?_) hLower
  have hr := radialDyad_pos j
  have hg := clockGain_pos s j
  have hE : 1 / ((s.m j : ℝ) + 16) * 4 ≤ (1 / 4 : ℝ) := by
    have hM : (0 : ℝ) ≤ s.m j := Nat.cast_nonneg _
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hPow : gain s j ^ 4 ≤ r j ^ (1 / 4 : ℝ) := by
    unfold gain
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hr.le]
    exact Real.rpow_le_rpow_of_exponent_le (radialDyad_one_le j) (by simpa using hE)
  have hprod : r j ^ (3 / 4 : ℝ) * gain s j ^ 4 ≤ r j := calc
    _ ≤ r j ^ (3 / 4 : ℝ) * r j ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg hr.le _)
    _ = r j := by rw [← Real.rpow_add hr, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  apply (le_div_iff₀ (by positivity : 0 < 8 * gain s j ^ 4)).2
  calc
    _ = r j ^ (3 / 4 : ℝ) * gain s j ^ 4 := by ring
    _ ≤ r j := hprod

private theorem roundedClockMeshCount_pos (s : Schedule) (j : ℕ) :
    0 < roundedClockMeshCount s j := by
  unfold roundedClockMeshCount
  rw [Nat.ceil_pos]
  exact div_pos (radialDyad_pos j) (mul_pos (by norm_num) (pow_pos (clockGain_pos s j) 4))

/-- The reciprocal mesh is positive, partitions one eighth exactly and
has the required fitted mesh asymptotic. -/
theorem roundedClockMesh_spec (s : Schedule) :
    Tendsto (fun j => roundedClockMesh s j * r j / (gain s j)^4) atTop (𝓝 1) ∧
      ∀ j, 0 < roundedClockMesh s j ∧ ∃ n : ℕ, (n : ℝ) * roundedClockMesh s j = 1/8 := by
  constructor
  · let q (j : ℕ) := r j / (8 * gain s j ^ 4)
    have hq : Tendsto q atTop atTop := meshTarget_tendsto s
    have hRatio := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp hq
    have hInv := hRatio.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simp only [inv_one] at hInv
    apply hInv.congr
    intro j
    have hN : (roundedClockMeshCount s j : ℝ) ≠ 0 := by
      exact_mod_cast (roundedClockMeshCount_pos s j).ne'
    have hG := (clockGain_pos s j).ne'
    change ((roundedClockMeshCount s j : ℝ) / q j)⁻¹ = _
    unfold q roundedClockMesh
    field_simp
  · intro j
    have hN : (0 : ℝ) < roundedClockMeshCount s j := by
      exact_mod_cast roundedClockMeshCount_pos s j
    refine ⟨div_pos zero_lt_one (by positivity), roundedClockMeshCount s j, ?_⟩
    unfold roundedClockMesh
    field_simp

/-- Fix the rounded physical clock mesh on the same gain and dyadic
schedule, before selecting any of the fitted rows. -/
def withRoundedClockMesh (s : Schedule) : Schedule where
  __ := s
  ζ := roundedClockMesh s

theorem withRoundedClockMesh_mesh (s : Schedule) (h : Tendsto (gain s) atTop atTop) :
    mesh (withRoundedClockMesh s) :=
  ⟨(roundedClockMesh_spec s).1, h, (roundedClockMesh_spec s).2⟩

/-- Evaluate the selected stage on the certified physical dyads. The
positive first stage only affects a bounded initial piece. -/
def StageSchedule.dyadicDepth {A : ScheduleInputs} (S : StageSchedule A) (j : ℕ) : ℕ :=
  max 1 (S.index (r j))

private theorem StageSchedule.dyadicDepth_eventually {A : ScheduleInputs} (S : StageSchedule A) :
    ∀ᶠ j in atTop, S.dyadicDepth j = S.index (r j) :=
  ((S.indexTop.comp radialDyad_tendsto).eventually_ge_atTop 1).mono
    fun _ hj => max_eq_right hj

/-- One dyadic sampling of the common stage provides the positivity,
growth and subpower conditions for the canonical clock depth. -/
theorem StageSchedule.dyadicDepth_spec {A : ScheduleInputs} (S : StageSchedule A) :
    Tendsto (fun j => (S.dyadicDepth j : ℝ)) atTop atTop ∧
      subpower atTop r (fun j => (S.dyadicDepth j : ℝ)) 0 ∧
      ∀ j, 0 < (S.dyadicDepth j : ℝ) := by
  refine ⟨?_, ?_, fun j => Nat.cast_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))⟩
  · exact (tendsto_natCast_atTop_atTop.comp (S.indexTop.comp radialDyad_tendsto)).congr'
      (S.dyadicDepth_eventually.mono fun j hj => by
        change (S.index (r j) : ℝ) = (S.dyadicDepth j : ℝ)
        rw [hj])
  · intro ε hε
    filter_upwards [S.dyadicDepth_eventually, radialDyad_tendsto.eventually (S.indexSubpower ε hε)]
      with j hj hsub
    simpa [hj] using hsub

/-- The selected stage exponent forces the gain to diverge on the same
dyads, so the rounded clock mesh can be installed on this schedule. -/
theorem StageSchedule.dyadicGain_tendsto {A : ScheduleInputs} (S : StageSchedule A)
    (s : Schedule) (hm : s.m = S.dyadicDepth) :
    Tendsto (gain s) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [S.dyadicDepth_eventually, radialDyad_tendsto.eventually S.indexEventually,
    (tendsto_natCast_atTop_atTop.comp (S.indexTop.comp radialDyad_tendsto)).eventually_ge_atTop b]
    with j hj hs hb
  have hOrder : ScheduleInputs.exponent (S.index (r j)) ≤ 1 / ((S.index (r j) : ℝ) + 16) := by
    let z : ℝ := (S.index (r j) : ℝ) + 16
    have hz : 1 ≤ z := by
      dsimp [z]
      linarith [Nat.cast_nonneg (α := ℝ) (S.index (r j))]
    change 1 / z ^ 2 ≤ 1 / z
    apply one_div_le_one_div_of_le (zero_lt_one.trans_le hz)
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z from (zero_le_one.trans hz))]
  rw [gain, hm, hj]
  exact hb.trans (hs.2.2.2.2.trans (Real.rpow_le_rpow_of_exponent_le hs.1 hOrder))

end QG.Scalar.Integration
