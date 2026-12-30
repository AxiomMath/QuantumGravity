import QG.Scalar.Geometry.Radial.Mesh.RadialCompactProjection
import QG.Canonical.BlackHoles.MassClock

/-! Growing subslabs of the original dyadic schedule and the actual activation horizon. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH QG.Canonical.BH

private theorem r_tendsto_atTop : Tendsto r atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- The true relative activation slabs escape every fixed compact time interval. -/
theorem activation_relative_dyadic_tendsto_atTop (s : Schedule) :
    Tendsto (fun j => 2 * activation s (r j) / r j) atTop atTop := by
  have ht : Tendsto (fun j => 200 * s.h j) atTop atTop := by
    simpa only [mul_comm] using
      (s.slow s.h (by simp)).1.atTop_mul_const (show (0 : ℝ) < 200 by norm_num)
  refine tendsto_atTop_mono (fun j => ?_) ht
  have hr : 0 < r j := by unfold r; positivity
  have hA : active (r j) j := by
    exact ⟨by linarith, by linarith⟩
  have hB : BddAbove (s.h '' {k | active (r j) k}) := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 (r_tendsto_atTop.eventually_gt_atTop (4 * r j))
    have hsub : {k | active (r j) k} ⊆ Iio K := by
      intro k hk
      exact lt_of_not_ge (fun h => (not_lt_of_ge hk.2) (hK k h))
    exact ((finite_Iio K).subset hsub).image _ |>.bddAbove
  have h := le_csSup hB ⟨j, hA, rfl⟩
  unfold activation
  calc
    200 * s.h j ≤ 200 * sSup (s.h '' {k | active (r j) k}) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by field_simp; ring

/-- The original schedule admits a common growing relative date range for
both references on which one inverse eighth-power bound holds. The
auxiliary range is obtained from compact estimates by choosing late dyads. -/
theorem referencePath_native_projection_growing {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (s : Schedule) :
    ∃ T : ℕ → ℕ, Monotone T ∧ Tendsto T atTop atTop ∧
      ∀ᶠ j in atTop, ∀ i : Bool, ∀ t ∈ Icc 0 (T j : ℝ), ∀ R, active R j →
        ∀ x : Space3, ‖x‖ ≤ s.band j →
        let z := DS.translate x (native R j (QG.Canonical.ClockMargins.referencePath a i t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          1 / s.band j ^ (8 : ℕ) := by
  let Q (n j : ℕ) := ∀ i : Bool, ∀ t ∈ Icc 0 (n : ℝ), ∀ R, active R j →
    ∀ x : Space3, ‖x‖ ≤ s.band j →
    let z := DS.translate x (native R j (QG.Canonical.ClockMargins.referencePath a i t))
    lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
      1 / s.band j ^ (8 : ℕ)
  have hLate (n : ℕ) : ∀ᶠ j in atTop, Q n j := by
    have hOne (i : Bool) : ∀ᶠ j in atTop, ∀ t ∈ Icc 0 (n : ℝ), ∀ R, active R j →
        ∀ x : Space3, ‖x‖ ≤ s.band j →
        let z := DS.translate x (native R j (QG.Canonical.ClockMargins.referencePath a i t))
        lpNorm (fun k => nativeRadialPhysicalProject s j z k sc - z k sc) 2 volume ≤
          1 / s.band j ^ (8 : ℕ) := by
      let A := (a.ref i).evolution
      let t₀ := A.launch 8
      obtain ⟨C, _, j₀, h⟩ := continuation_compact_native_projection A
        (I := Icc t₀ (t₀ + n)) isCompact_Icc s (p := 9) (by decide)
      filter_upwards [eventually_ge_atTop j₀, (s.slow s.band (by simp)).1.eventually_ge_atTop C]
        with j hj hC t ht R hR x hx
      have hPos := (s.slow s.band (by simp)).2.2 j
      have ht' : t₀ + t ∈ Icc t₀ (t₀ + n) :=
        ⟨le_add_of_nonneg_right ht.1, by linarith only [ht.2]⟩
      refine (h j hj (t₀ + t) ht' R hR x hx).trans ?_
      calc
        C / s.band j ^ (9 : ℕ) ≤ s.band j / s.band j ^ (9 : ℕ) :=
          div_le_div_of_nonneg_right hC (by positivity)
        _ = 1 / s.band j ^ (8 : ℕ) := by
          rw [show (9 : ℕ) = 8 + 1 by rfl, pow_succ]
          field_simp
    filter_upwards [hOne false, hOne true] with j hFalse hTrue i
    cases i
    · exact hFalse
    · exact hTrue
  choose start hstart using fun n => eventually_atTop.1 (hLate n)
  classical
  let D (j : ℕ) := (Finset.range (j + 1)).filter (fun n => start n ≤ j)
  let T (j : ℕ) := (D j).sup id
  have hMon : Monotone T := by
    intro j k hjk
    apply Finset.sup_mono
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hn'.1).trans_le
      (Nat.add_le_add_right hjk 1)), hn'.2.trans hjk⟩
  have hTop : Tendsto T atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (max n (start n))] with j hj
    have hm : n ∈ D j := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left _ _).trans hj)),
        (le_max_right _ _).trans hj⟩
    exact Finset.le_sup (f := id) hm
  refine ⟨T, hMon, hTop, ?_⟩
  filter_upwards [eventually_ge_atTop (start 0)] with j hj
  have hD₀ : 0 ∈ D j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), hj⟩
  have hT : T j ∈ D j := by
    obtain ⟨n, hn, he⟩ := Finset.sup_mem_of_nonempty (f := id) ⟨0, hD₀⟩
    change n = T j at he
    rwa [← he]
  exact hstart (T j) j (Finset.mem_filter.mp hT).2

end QG.Scalar.Geometry
