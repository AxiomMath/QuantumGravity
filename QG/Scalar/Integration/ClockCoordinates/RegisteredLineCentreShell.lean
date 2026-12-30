import QG.Scalar.Integration.ClockCoordinates.RegisteredLineCentreUnitary

/-! The annulus between the original and spatial radii contributes infinitely
many orthogonal directions to the added spatial summand. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open QG.Scalar.Microscopic.ReleasedClockResolution (productCentreMomentum)

set_option autoImplicit false

local instance centreShellMeasurableSpace : MeasurableSpace completedHilbert.E := borel _
local instance centreShellBorelSpace : BorelSpace completedHilbert.E := ⟨rfl⟩

private def shellRadius (j n : ℕ) : ℝ :=
  r j / 100 + (r j / 100) / ((n : ℝ) + 1)

private theorem dyadRadius_pos (j : ℕ) : 0 < r j / 100 := by
  unfold r
  positivity

private theorem shellRadius_strictAnti (j : ℕ) : StrictAnti (shellRadius j) := by
  intro n m hnm
  have hCast : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
  exact add_lt_add_right
    (div_lt_div_of_pos_left (dyadRadius_pos j) (by positivity)
      (add_lt_add_left hCast 1)) (r j / 100)

private def centreShell (j n : ℕ) : Set Space3 :=
  {p | shellRadius j (n + 1) < ‖p‖ ∧ ‖p‖ < shellRadius j n}

private theorem centreShell_bounds {j n : ℕ} {p : Space3} (hp : p ∈ centreShell j n) :
    r j / 100 < ‖p‖ ∧ ‖p‖ < r j / 50 := by
  have hLow : r j / 100 ≤ shellRadius j (n + 1) :=
    le_add_of_nonneg_right (div_nonneg (dyadRadius_pos j).le (by positivity))
  have hHigh : shellRadius j n ≤ r j / 50 := by
    calc
      _ ≤ shellRadius j 0 := (shellRadius_strictAnti j).antitone (Nat.zero_le n)
      _ = _ := by simp [shellRadius]; ring
  exact ⟨hLow.trans_lt hp.1, hp.2.trans_le hHigh⟩

private theorem centreShell_open (j n : ℕ) : IsOpen (centreShell j n) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem centreShell_pos (j n : ℕ) : 0 < (volume : Measure Space3) (centreShell j n) := by
  apply (centreShell_open j n).measure_pos (volume : Measure Space3)
  let m := (shellRadius j (n + 1) + shellRadius j n) / 2
  have hmid := shellRadius_strictAnti j (Nat.lt_succ_self n)
  have haxis : ‖axis 0‖ = 1 := by
    change ‖PiLp.single 2 (β := fun _ : Axis => ℝ) 0 1‖ = 1
    rw [PiLp.norm_single, norm_one]
  refine ⟨m • axis 0, ?_⟩
  have hn (k : ℕ) : 0 ≤ shellRadius j k :=
    add_nonneg (dyadRadius_pos j).le (div_nonneg (dyadRadius_pos j).le (by positivity))
  have hm : 0 ≤ m := div_nonneg (add_nonneg (hn _) (hn _)) (by positivity)
  change shellRadius j (n + 1) < ‖m • axis 0‖ ∧ ‖m • axis 0‖ < shellRadius j n
  rw [norm_smul, Real.norm_of_nonneg hm, haxis, mul_one]
  dsimp [m]
  constructor <;> linarith

private theorem centreShell_lt_top (j n : ℕ) : (volume : Measure Space3) (centreShell j n) < ∞ := by
  have h : centreShell j n ⊆ Metric.ball (0 : Space3) (r j / 50) :=
    fun p hp => by simpa [Metric.mem_ball, dist_zero_right] using (centreShell_bounds hp).2
  exact (measure_mono h).trans_lt measure_ball_lt_top

private theorem centreShell_disjoint (j : ℕ) : Pairwise (Disjoint on centreShell j) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro p hn hm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact (not_lt_of_ge ((shellRadius_strictAnti j).antitone (Nat.succ_le_of_lt h)))
      (hn.1.trans hm.2)
  · exact (not_lt_of_ge ((shellRadius_strictAnti j).antitone (Nat.succ_le_of_lt h)))
      (hm.1.trans hn.2)

private def shellEvent (j n : ℕ) : Set (Front.Fine × Space3) :=
  {q | q.1.1 = j} ×ˢ centreShell j n

private theorem shellEvent_measurable (j n : ℕ) : MeasurableSet (shellEvent j n) :=
  (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).prod
    (centreShell_open j n).measurableSet

private def centreShellVacuum : completedHilbert.E := (elementaryInputs BH.units).witness.o

private theorem centreShellVacuum_norm : ‖centreShellVacuum‖ = 1 :=
  QG.Cutoffs.vacuumNorm (elementaryInputs BH.units).witness.D

variable (μ : Measure Front.Fine)
local notation "spatial" => (μ.prod (volume : Measure Space3))
local notation "V" => Lp completedHilbert.E 2 spatial

private theorem shellEvent_measure (j n : ℕ) :
    spatial (shellEvent j n) = μ {q | q.1.1 = j} * (volume : Measure Space3) (centreShell j n) :=
  Measure.prod_prod _ _

variable [IsFiniteMeasure μ]

private theorem shellEvent_ne_top (j n : ℕ) : spatial (shellEvent j n) ≠ ∞ := by
  rw [shellEvent_measure]
  exact ENNReal.mul_ne_top (measure_ne_top μ _) (centreShell_lt_top j n).ne

private def shellProfile (j n : ℕ) : V :=
  indicatorConstLp 2 (shellEvent_measurable j n) (shellEvent_ne_top μ j n) centreShellVacuum

private theorem shellProfile_ne_zero (j n : ℕ) (hμ : 0 < μ {q | q.1.1 = j}) :
    shellProfile μ j n ≠ 0 := by
  have hpos : 0 < spatial (shellEvent j n) := by
    rw [shellEvent_measure]
    exact ENNReal.mul_pos hμ.ne' (centreShell_pos j n).ne'
  have hReal := ENNReal.toReal_pos hpos.ne' (shellEvent_ne_top μ j n)
  apply norm_ne_zero_iff.mp
  unfold shellProfile
  rw [norm_indicatorConstLp (by norm_num) (by simp), centreShellVacuum_norm, one_mul]
  exact (Real.rpow_pos_of_pos hReal _).ne'

private theorem shellProfile_support (j n : ℕ) :
    ∀ᵐ q ∂spatial, shellProfile μ j n q ≠ 0 → q ∈ shellEvent j n := by
  have h := indicatorConstLp_coeFn (p := 2) (hs := shellEvent_measurable j n)
    (hμs := shellEvent_ne_top μ j n) (c := centreShellVacuum)
  filter_upwards [h] with q hq hn
  by_contra hmiss
  exact hn (hq.trans (indicator_of_notMem hmiss _))

omit [IsFiniteMeasure μ] in
private theorem inner_zero_of_disjoint_support {u v : V}
    (h : ∀ᵐ q ∂spatial, u q ≠ 0 → v q ≠ 0 → False) : ⟪u,v⟫_ℂ = 0 := by
  rw [L2.inner_def, ← integral_zero (α := Front.Fine × Space3) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [h] with q hq
  by_cases hu : u q = 0
  · rw [hu, inner_zero_left]
  · have hv : v q = 0 := not_ne_iff.mp (hq hu)
    rw [hv, inner_zero_right]

/-- On each populated dyad the spatial summand has an infinite-dimensional
orthogonal complement to any original read with the smaller momentum radius. -/
theorem spatialSpace_inf_complement (j : ℕ) (hμ : 0 < μ {q | q.1.1 = j})
    (R : completedHilbert.E →L[ℂ] V)
    (hR : ∀ v, ∀ᵐ q ∂spatial, productCentreMomentum (R v) q ≠ 0 → ‖q.2‖ ≤ r j / 100) :
    ¬ FiniteDimensional ℂ ↥(spatialSpace μ j ⊓ R.rangeᗮ) := by
  let U := productCentreUnitary μ
  let g (n : ℕ) := shellProfile μ j n
  let f (n : ℕ) := U.symm (g n)
  have hU (n : ℕ) : productCentreMomentum (f n) = g n :=
    (productCentreUnitary_apply μ (f n)).symm.trans (U.apply_symm_apply _)
  have hMember (n : ℕ) : f n ∈ spatialSpace μ j ⊓ R.rangeᗮ := by
    constructor
    · apply (mem_spatialSpace μ j _).mpr
      change ∀ᵐ q ∂spatial, productCentreMomentum (f n) q ≠ 0 →
        q.1.1.1 = j ∧ ‖q.2‖ ≤ r j / 50
      rw [hU]
      filter_upwards [shellProfile_support μ j n] with q hq hn
      exact ⟨(hq hn).1, (centreShell_bounds (hq hn).2).2.le⟩
    · apply (Submodule.mem_orthogonal _ _).mpr
      rintro _ ⟨v, rfl⟩
      change ⟪R v, f n⟫_ℂ = 0
      calc
        ⟪R v, f n⟫_ℂ = ⟪U (R v), U (f n)⟫_ℂ := (U.inner_map_map _ _).symm
        _ = ⟪productCentreMomentum (R v), g n⟫_ℂ :=
          congrArg₂ (inner ℂ) (productCentreUnitary_apply μ (R v)) (U.apply_symm_apply _)
        _ = 0 := by
          apply inner_zero_of_disjoint_support μ
          filter_upwards [hR v, shellProfile_support μ j n] with q hr hs hrv hsv
          exact (not_lt_of_ge (hr hrv)) (centreShell_bounds (hs hsv).2).1
  let z (n : ℕ) : ↥(spatialSpace μ j ⊓ R.rangeᗮ) := ⟨f n, hMember n⟩
  have hLI : LinearIndependent ℂ z := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro n hn
      have hf : f n = 0 := congrArg Subtype.val hn
      have hg : g n = 0 := by
        simpa only [f, U.apply_symm_apply, map_zero] using congrArg U hf
      exact shellProfile_ne_zero μ j n hμ hg
    · intro n m hnm
      change ⟪f n, f m⟫_ℂ = 0
      rw [← U.inner_map_map, U.apply_symm_apply, U.apply_symm_apply]
      apply inner_zero_of_disjoint_support μ
      filter_upwards [shellProfile_support μ j n, shellProfile_support μ j m] with q hn hm hnz hmz
      exact Set.disjoint_left.mp (centreShell_disjoint j hnm) (hn hnz).2 (hm hmz).2
  intro hdim
  exact Module.Finite.not_linearIndependent_of_infinite z hLI

end QG.Scalar.Integration.RegisteredClockBlocks
