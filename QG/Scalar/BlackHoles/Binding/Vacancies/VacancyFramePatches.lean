import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyLegMargin

/-! The explicit vacancy seeds and orbit patches in the proper-frame carrier. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators Classical

namespace QG.Scalar.Binding

private def vacancyFrameIntegerLeg {n : ℕ} (v : Fin n → Fin 3 → ℤ) (i : Fin n) : Space3 :=
  WithLp.toLp 2 fun a => (v i a : ℝ)

private def vacancyFrameIntegerScale {n : ℕ} (v : Fin n → Fin 3 → ℤ) : ℝ :=
  (∑ i, ‖vacancyFrameIntegerLeg v i‖)⁻¹

private def vacancyFrameFiveInteger : Fin 5 → Fin 3 → ℤ :=
  ![![1001, -1, 2], ![308, 954, 2], ![-806, 590, 2], ![-808, -591, 3], ![305, -952, -9]]

private def vacancyFrameSixInteger : Fin 6 → Fin 3 → ℤ :=
  ![![997, -1, 3], ![500, 869, -1], ![-500, 868, -3], ![-997, -2, 2], ![-498, -863, -1], ![498, -871, 0]]

private def vacancyFrameIntegerMinor {n : ℕ} (v : Fin n → Fin 3 → ℤ) (i j : Fin n) : ℤ :=
  v i 0 * v j 1 - v i 1 * v j 0

private theorem vacancyFrameFiveInteger_minor :
    ∀ i j, i ≠ j → vacancyFrameIntegerMinor vacancyFrameFiveInteger i j ≠ 0 := by decide

private theorem vacancyFrameSixInteger_minor :
    ∀ i j, i ≠ j → vacancyFrameIntegerMinor vacancyFrameSixInteger i j ≠ 0 := by decide

private theorem vacancyFrameSeed_pair_independent {n : ℕ}
    {v : Fin n → Fin 3 → ℤ} {t : ℝ} {y : Shell n}
    (hr : VacancyRegular y) (hy : y = fun i => t • vacancyFrameIntegerLeg v i)
    (hminor : ∀ i j, i ≠ j → vacancyFrameIntegerMinor v i j ≠ 0)
    {i j : Fin n} (hij : i ≠ j) : LinearIndependent ℝ ![y i, y j] := by
  have hn : y i ≠ 0 :=
    norm_ne_zero_iff.mp (((by norm_num : (0 : ℝ) < 165 / 1000).trans (hr.1 i).1).ne')
  have ht : t ≠ 0 := by
    intro hz
    apply hn
    simp [hy, hz]
  rw [LinearIndependent.pair_iff' hn]
  intro r h
  have h' : r • vacancyFrameIntegerLeg v i = vacancyFrameIntegerLeg v j := by
    apply smul_right_injective Space3 ht
    simpa only [hy, smul_comm r t] using h
  have h0 := congrArg (fun w : Space3 => w.ofLp 0) h'
  have h1 := congrArg (fun w : Space3 => w.ofLp 1) h'
  change r * (v i 0 : ℝ) = (v j 0 : ℝ) at h0
  change r * (v i 1 : ℝ) = (v j 1 : ℝ) at h1
  have hzero : (vacancyFrameIntegerMinor v i j : ℝ) = 0 := by
    unfold vacancyFrameIntegerMinor
    push_cast
    rw [← h0, ← h1]
    ring
  exact hminor i j hij (by exact_mod_cast hzero)

theorem vacancyFive_pair_independent {i j : Fin 5} (hij : i ≠ j) :
    LinearIndependent ℝ ![vacancyFive i, vacancyFive j] :=
  vacancyFrameSeed_pair_independent vacancyFive_regular
    (show vacancyFive = fun i => vacancyFrameIntegerScale vacancyFrameFiveInteger •
      vacancyFrameIntegerLeg vacancyFrameFiveInteger i from rfl)
    vacancyFrameFiveInteger_minor hij

theorem vacancySix_pair_independent {i j : Fin 6} (hij : i ≠ j) :
    LinearIndependent ℝ ![vacancySix i, vacancySix j] :=
  vacancyFrameSeed_pair_independent vacancySix_regular
    (show vacancySix = fun i => vacancyFrameIntegerScale vacancyFrameSixInteger •
      vacancyFrameIntegerLeg vacancyFrameSixInteger i from rfl)
    vacancyFrameSixInteger_minor hij

private theorem vacancyFrameCarrier_of_pairs {m : ℕ} {y : Shell (m + 2)}
    (hy : VacancyRegular y) (hpair : ∀ i j, i ≠ j → LinearIndependent ℝ ![y i, y j]) :
    y ∈ vacancyFrameCarrier m := by
  obtain ⟨i, j, hij, hlegs, _, _⟩ := vacancyLeadingLegs_spec hy
  apply (vacancyFrameCarrier_iff y).mpr
  exact ⟨hy, by rw [hlegs]; exact hpair i j hij⟩

theorem vacancyFive_mem_frameCarrier : vacancyFive ∈ vacancyFrameCarrier 3 :=
  vacancyFrameCarrier_of_pairs vacancyFive_regular (fun _ _ => vacancyFive_pair_independent)

theorem vacancySix_mem_frameCarrier : vacancySix ∈ vacancyFrameCarrier 4 :=
  vacancyFrameCarrier_of_pairs vacancySix_regular (fun _ _ => vacancySix_pair_independent)

/-- A common seed radius preserving both the frame and the tight physical leg bounds. -/
theorem vacancyFrame_commonRadius : ∃ r : ℝ, 0 < r ∧
    Metric.ball vacancyFive r ⊆ vacancyNearEqual 5 ∩ vacancyFrameCarrier 3 ∧
    Metric.ball vacancySix r ⊆ vacancyNearEqual 6 ∩ vacancyFrameCarrier 4 := by
  have h5 : IsOpen (vacancyNearEqual 5 ∩ vacancyFrameCarrier 3) :=
    (vacancyNearEqual_isOpen 5).inter (vacancyFrameCarrier_isOpen 3)
  have h6 : IsOpen (vacancyNearEqual 6 ∩ vacancyFrameCarrier 4) :=
    (vacancyNearEqual_isOpen 6).inter (vacancyFrameCarrier_isOpen 4)
  obtain ⟨r₅, hpos₅, hb₅⟩ := Metric.isOpen_iff.mp h5 vacancyFive
    ⟨vacancyFive_nearEqual, vacancyFive_mem_frameCarrier⟩
  obtain ⟨r₆, hpos₆, hb₆⟩ := Metric.isOpen_iff.mp h6 vacancySix
    ⟨vacancySix_nearEqual, vacancySix_mem_frameCarrier⟩
  exact ⟨min r₅ r₆, lt_min hpos₅ hpos₆,
    (Metric.ball_subset_ball (min_le_left _ _)).trans hb₅,
    (Metric.ball_subset_ball (min_le_right _ _)).trans hb₆⟩

def vacancyFrameRadius : ℝ := Classical.choose vacancyFrame_commonRadius

theorem vacancyFrameRadius_pos : 0 < vacancyFrameRadius :=
  (Classical.choose_spec vacancyFrame_commonRadius).1

theorem vacancyFrameRadius_five :
    Metric.ball vacancyFive vacancyFrameRadius ⊆ vacancyNearEqual 5 ∩ vacancyFrameCarrier 3 :=
  (Classical.choose_spec vacancyFrame_commonRadius).2.1

theorem vacancyFrameRadius_six :
    Metric.ball vacancySix vacancyFrameRadius ⊆ vacancyNearEqual 6 ∩ vacancyFrameCarrier 4 :=
  (Classical.choose_spec vacancyFrame_commonRadius).2.2

private def vacancyFrameInv (R : VacancyRotation) : VacancyRotation :=
  ⟨R.val.symm, by
    have h : R.val.symm.toLinearEquiv.toLinearMap.comp R.val.toLinearEquiv.toLinearMap =
        LinearMap.id := by ext x; simp
    have hd := congrArg LinearMap.det h
    rwa [LinearMap.det_comp, R.property, mul_one, LinearMap.det_id] at hd⟩

private theorem vacancyFrame_nearEqualCarrier_of_saturation {m : ℕ}
    {U : Set (Shell (m + 2))} (hU : U ⊆ vacancyNearEqual (m + 2) ∩ vacancyFrameCarrier m)
    {y : Shell (m + 2)} (hy : y ∈ vacancySaturation U) :
    y ∈ vacancyNearEqual (m + 2) ∩ vacancyFrameCarrier m := by
  obtain ⟨R, π, h⟩ := hy
  constructor
  · intro i
    simpa only [vacancyAct_norm, Equiv.apply_symm_apply] using (hU h).1 (π.symm i)
  · have he : vacancyAct (vacancyFrameInv R) π.symm (vacancyAct R π y) = y := by
      funext i
      simp [vacancyAct, vacancyFrameInv]
    rw [← he]
    exact vacancyFrameCarrier_act (hU h).2 (vacancyFrameInv R) π.symm

private theorem vacancyFrame_nearEqualCarrier_neg {m : ℕ} {y : Shell (m + 2)}
    (hy : y ∈ vacancyNearEqual (m + 2) ∩ vacancyFrameCarrier m) :
    -y ∈ vacancyNearEqual (m + 2) ∩ vacancyFrameCarrier m := by
  refine ⟨?_, vacancyFrameCarrier_neg hy.2⟩
  intro i
  simpa only [Pi.neg_apply, norm_neg] using hy.1 i

/-- A tight vacancy family whose sides and mates all admit the proper-frame coordinates. -/
structure VacancyFrameFamily (m : ℕ) extends VacancyNearEqualFamily (m + 2) where
  framed : ∀ j, (patch j).shapes ⊆ vacancyFrameCarrier m

/-- Select all patches in the saturation of a prescribed open seed neighbourhood. -/
theorem vacancyFrameFamilyNear {m : ℕ} (hm : 4 ≤ m + 2) {y : Shell (m + 2)}
    (hy : y ∈ normalizedShapeSpace (m + 2)) (hr : VacancyRegular y)
    (ho : ∀ a : Fin 4 → Fin (m + 2), Function.Injective a → vacancyOrientation (y ∘ a) ≠ 0)
    {U : Set (Shell (m + 2))} (hU : IsOpen U) (hyU : y ∈ U)
    (hsub : U ⊆ vacancyNearEqual (m + 2) ∩ vacancyFrameCarrier m) :
    ∃ F : VacancyFrameFamily m, ∀ j, (F.patch j).side ⊆ vacancySaturation U := by
  obtain ⟨O, hO⟩ := vacancyOrbitFamilyNear hm hy hr ho hU hyU
  have hBoth (j : ℕ) : (O.patch j).shapes ⊆ vacancyNearEqual (m + 2) ∩ vacancyFrameCarrier m := by
    intro z hz
    rcases hz with hz | ⟨w, hw, rfl⟩
    · exact vacancyFrame_nearEqualCarrier_of_saturation hsub (hO j hz)
    · exact vacancyFrame_nearEqualCarrier_neg (vacancyFrame_nearEqualCarrier_of_saturation hsub (hO j hw))
  exact ⟨⟨⟨O, fun j _ hz => (hBoth j hz).1⟩, fun j _ hz => (hBoth j hz).2⟩, hO⟩

private theorem vacancyFrameFive_exists :
    ∃ F : VacancyFrameFamily 3,
      ∀ j, (F.patch j).side ⊆ vacancySaturation (Metric.ball vacancyFive vacancyFrameRadius) :=
  vacancyFrameFamilyNear (by decide) ⟨vacancyFive_balanced.1, vacancyFive_balanced.2.1⟩
    vacancyFive_regular vacancyFive_orientation Metric.isOpen_ball
    (Metric.mem_ball_self vacancyFrameRadius_pos) vacancyFrameRadius_five

private theorem vacancyFrameSix_exists :
    ∃ F : VacancyFrameFamily 4,
      ∀ j, (F.patch j).side ⊆ vacancySaturation (Metric.ball vacancySix vacancyFrameRadius) :=
  vacancyFrameFamilyNear (by decide) ⟨vacancySix_balanced.1, vacancySix_balanced.2.1⟩
    vacancySix_regular vacancySix_orientation Metric.isOpen_ball
    (Metric.mem_ball_self vacancyFrameRadius_pos) vacancyFrameRadius_six

def vacancyFrameFive : VacancyFrameFamily 3 :=
  Classical.choose vacancyFrameFive_exists

def vacancyFrameSix : VacancyFrameFamily 4 :=
  Classical.choose vacancyFrameSix_exists

theorem vacancyFrameFive_near (j : ℕ) :
    (vacancyFrameFive.patch j).side ⊆ vacancySaturation (Metric.ball vacancyFive vacancyFrameRadius) :=
  Classical.choose_spec vacancyFrameFive_exists j

theorem vacancyFrameSix_near (j : ℕ) :
    (vacancyFrameSix.patch j).side ⊆ vacancySaturation (Metric.ball vacancySix vacancyFrameRadius) :=
  Classical.choose_spec vacancyFrameSix_exists j

private theorem vacancyFrameMate_near {n : ℕ} {S : Set (Shell n)} {y : Shell n} {r : ℝ}
    (hS : S ⊆ vacancySaturation (Metric.ball y r)) :
    (fun q : Shell n => -q) '' S ⊆ vacancySaturation (Metric.ball (-y) r) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨R, π, h⟩ := hS hz
  refine ⟨R, π, ?_⟩
  rw [vacancyAct_neg]
  simp only [Metric.mem_ball, dist_eq_norm] at h ⊢
  rw [show -(vacancyAct R π z) - -y = -(vacancyAct R π z - y) by abel, norm_neg]
  exact h

theorem vacancyFrameFive_mate_near (j : ℕ) :
    (fun q : Shell 5 => -q) '' (vacancyFrameFive.patch j).side ⊆
      vacancySaturation (Metric.ball (-vacancyFive) vacancyFrameRadius) :=
  vacancyFrameMate_near (vacancyFrameFive_near j)

theorem vacancyFrameSix_mate_near (j : ℕ) :
    (fun q : Shell 6 => -q) '' (vacancyFrameSix.patch j).side ⊆
      vacancySaturation (Metric.ball (-vacancySix) vacancyFrameRadius) :=
  vacancyFrameMate_near (vacancyFrameSix_near j)

/-- The selected five- and six-particle vacancy patches. -/
def vacancyFramePatch {c : Constants} (x : Realized c) (I : Set ℝ) (j : ℕ) : Vacancy x I :=
  ⟨vacancyFrameFive.patch j, vacancyFrameSix.patch j⟩

theorem vacancyFramePatch_apart {c : Constants} (x : Realized c) (I J : Set ℝ)
    {j k : ℕ} (h : j ≠ k) : (vacancyFramePatch x I j).apart (vacancyFramePatch x J k) :=
  ⟨vacancyFrameFive.apart h, vacancyFrameSix.apart h⟩

/-- Every point in either side of the insertion support carries the physical frame. -/
theorem VacancyFrameFamily.insertSupport_framed {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ) :
    (F.toVacancyOrbitFamily.insertSupport j).side ∪ (F.toVacancyOrbitFamily.insertSupport j).mate ⊆
      vacancyPhysicalFrameCarrier m := by
  rw [F.toVacancyOrbitFamily.insertSupport_union]
  exact fun _ hk => F.framed j hk

/-- The selected framed five-particle insertion supplies the full canonical reads. -/
theorem vacancyFrameFive_reads {c : Constants} (x : Realized c) (j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) (f : vacancyCoefficients I) :
    (vacancyFramePatch x I j).reads (vacancyFrameFive.toVacancyOrbitFamily.physicalInsert x j hI f) := by
  let O := vacancyFrameFive.toVacancyOrbitFamily
  refine ⟨fun n hn _ => O.physicalInsert_other x j hI f n hn,
    vacancyFrameFive.toVacancyNearEqualFamily.physicalInsert_wave (Or.inl rfl) x j hI f, ?_⟩
  have hzero := O.physicalInsert_other x j hI f 6 (by decide)
  filter_upwards [hzero] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

/-- The selected framed six-particle insertion supplies the full canonical reads. -/
theorem vacancyFrameSix_reads {c : Constants} (x : Realized c) (j : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) (f : vacancyCoefficients I) :
    (vacancyFramePatch x I j).reads (vacancyFrameSix.toVacancyOrbitFamily.physicalInsert x j hI f) := by
  let O := vacancyFrameSix.toVacancyOrbitFamily
  refine ⟨fun n _ hn => O.physicalInsert_other x j hI f n hn,
    ?_, vacancyFrameSix.toVacancyNearEqualFamily.physicalInsert_wave (Or.inr rfl) x j hI f⟩
  have hzero := O.physicalInsert_other x j hI f 5 (by decide)
  filter_upwards [hzero] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

end QG.Scalar.Binding
