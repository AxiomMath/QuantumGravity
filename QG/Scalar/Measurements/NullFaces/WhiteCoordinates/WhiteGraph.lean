import QG.Boson.Basis
import QG.Boson.LabelBounds

/-! The real white graph norm is the ordinary momentum Lebesgue L² norm
with finite spin fibre and multiplication by the one-body weight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson

private abbrev whiteVal (u : realFrameSpace) (p : Space3) : RealFrameFibre :=
  (u : RealFrameAmbient) p

private theorem whiteVal_add (u v : realFrameSpace) :
    whiteVal (u + v) =ᵐ[volume] fun p => whiteVal u p + whiteVal v p :=
  Lp.coeFn_add (u : RealFrameAmbient) (v : RealFrameAmbient)

private theorem whiteVal_smul (a : ℝ) (u : realFrameSpace) :
    whiteVal (a • u) =ᵐ[volume] fun p => a • whiteVal u p :=
  Lp.coeFn_smul a (u : RealFrameAmbient)

private theorem whiteVal_zero : whiteVal (0 : realFrameSpace) =ᵐ[volume] 0 :=
  Lp.coeFn_zero RealFrameFibre 2 (volume : Measure Space3)

/-- Domain of the real multiplier on the white space. The fibre has the
Euclidean norm with the sum over all physical spin entries. -/
def whiteWeightedDomain (w : Space3 → ℝ) : Submodule ℝ realFrameSpace where
  carrier := {u | MemLp (fun p => w p • whiteVal u p) 2 volume}
  zero_mem' := by
    refine (MemLp.zero : MemLp (0 : Space3 → RealFrameFibre) 2 volume).ae_eq ?_
    filter_upwards [whiteVal_zero] with p hp
    simp [hp]
  add_mem' {u v} hu hv := by
    refine (hu.add hv).ae_eq ?_
    filter_upwards [whiteVal_add u v] with p hp
    simp only [Pi.add_apply, hp, smul_add]
  smul_mem' a u hu := by
    refine (hu.const_smul a).ae_eq ?_
    filter_upwards [whiteVal_smul a u] with p hp
    simp only [Pi.smul_apply, hp, smul_comm a (w p)]

private theorem whiteWeighted_mem (w : Space3 → ℝ) (u : whiteWeightedDomain w) :
    MemLp (fun p => w p • whiteVal u.val p) 2 volume := u.property

private def whiteWeightedValue (w : Space3 → ℝ) (u : whiteWeightedDomain w) : RealFrameAmbient :=
  (whiteWeighted_mem w u).toLp _

private theorem whiteWeightedValue_ae (w : Space3 → ℝ) (u : whiteWeightedDomain w) :
    ⇑(whiteWeightedValue w u) =ᵐ[volume] fun p => w p • whiteVal u.val p :=
  (whiteWeighted_mem w u).coeFn_toLp

private theorem whiteWeightedValue_add (w : Space3 → ℝ) (u v : whiteWeightedDomain w) :
    whiteWeightedValue w (u + v) = whiteWeightedValue w u + whiteWeightedValue w v := by
  apply Lp.ext
  filter_upwards [whiteWeightedValue_ae w (u + v), whiteWeightedValue_ae w u,
    whiteWeightedValue_ae w v, whiteVal_add u.val v.val,
    Lp.coeFn_add (whiteWeightedValue w u) (whiteWeightedValue w v)] with p h1 h2 h3 h4 h5
  calc
    _ = w p • (whiteVal u.val p + whiteVal v.val p) := h1.trans (congrArg (w p • ·) h4)
    _ = _ := (smul_add _ _ _).trans ((congrArg₂ (· + ·) h2 h3).symm.trans h5.symm)

private theorem whiteWeightedValue_smul (w : Space3 → ℝ) (a : ℝ) (u : whiteWeightedDomain w) :
    whiteWeightedValue w (a • u) = a • whiteWeightedValue w u := by
  apply Lp.ext
  filter_upwards [whiteWeightedValue_ae w (a • u), whiteWeightedValue_ae w u,
    whiteVal_smul a u.val, Lp.coeFn_smul a (whiteWeightedValue w u)] with p h1 h2 h3 h4
  calc
    _ = w p • (a • whiteVal u.val p) := h1.trans (congrArg (w p • ·) h3)
    _ = _ := (smul_comm _ _ _).trans ((congrArg (a • ·) h2).symm.trans h4.symm)

/-- Multiplication by the graph weight on its full one-body domain. -/
def whiteWeightedMap (w : Space3 → ℝ) : whiteWeightedDomain w →ₗ[ℝ] RealFrameAmbient where
  toFun := whiteWeightedValue w
  map_add' := whiteWeightedValue_add w
  map_smul' := whiteWeightedValue_smul w

theorem whiteWeightedMap_ae (w : Space3 → ℝ) (u : whiteWeightedDomain w) :
    ⇑(whiteWeightedMap w u) =ᵐ[volume] fun p => w p • whiteVal u.val p :=
  whiteWeightedValue_ae w u

/-- White vectors supported in a measurable momentum band, in the a.e. sense. -/
def WhiteSupported (s : Set Space3) (u : realFrameSpace) : Prop :=
  ∀ᵐ p ∂volume, p ∉ s → whiteVal u p = 0

/-- Comparison of two physical weights on the support of a white vector.
It gives domain transfer as well as the norm bound. -/
theorem whiteWeighted_of_support {w v : Space3 → ℝ} {s : Set Space3}
    (hw : Measurable w) {C : ℝ} (hC : 0 ≤ C)
    (hcmp : ∀ p ∈ s, |w p| ≤ C * |v p|)
    (u : whiteWeightedDomain v) (hu : WhiteSupported s u.val) :
    ∃ hwU : u.val ∈ whiteWeightedDomain w,
      ‖whiteWeightedMap w ⟨u.val, hwU⟩‖ ≤ C * ‖whiteWeightedMap v u‖ := by
  have hdom : ∀ᵐ p ∂volume, ‖w p • whiteVal u.val p‖ ≤ ‖C • (v p • whiteVal u.val p)‖ := by
    filter_upwards [hu] with p hp
    by_cases hs : p ∈ s
    · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hC, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcmp p hs) (norm_nonneg _)
    · simp [hp hs]
  have huLp : MemLp (fun p => w p • whiteVal u.val p) 2 volume :=
    ((whiteWeighted_mem v u).const_smul C).norm.mono'
      (hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (u.val : RealFrameAmbient))) hdom
  refine ⟨huLp, ?_⟩
  rw [← Real.norm_of_nonneg hC, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [whiteWeightedMap_ae w ⟨u.val, huLp⟩, whiteWeightedMap_ae v u,
    Lp.coeFn_smul C (whiteWeightedMap v u), hdom] with p hp hq hr hd
  simpa only [hp, hr, Pi.smul_apply, hq] using hd

private theorem whiteWeighted_const_mem (C : ℝ) (u : realFrameSpace) :
    u ∈ whiteWeightedDomain (fun _ => C) := (Lp.memLp (u : RealFrameAmbient)).const_smul C

private theorem whiteWeighted_const (C : ℝ) (u : realFrameSpace)
    (h : u ∈ whiteWeightedDomain (fun _ => C)) :
    whiteWeightedMap (fun _ => C) ⟨u, h⟩ = C • (u : RealFrameAmbient) := by
  apply Lp.ext
  exact (whiteWeightedMap_ae _ ⟨u, h⟩).trans (Lp.coeFn_smul C (u : RealFrameAmbient)).symm

/-- Signed dyadic bands, disjoint up to the choice of half-open endpoint. -/
def whiteDyadicBand (j : ℤ) : Set Space3 :=
  {p | (2 : ℝ) ^ j ≤ ‖p‖ ∧ ‖p‖ < (2 : ℝ) ^ (j + 1)}

theorem measurableSet_whiteDyadicBand (j : ℤ) : MeasurableSet (whiteDyadicBand j) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

def whiteGraphWeight (hbar : ℝ) (p : Space3) : ℝ :=
  Real.sqrt (1 + hbar * ‖p‖)

private theorem whiteGraphWeight_measurable (hbar : ℝ) : Measurable (whiteGraphWeight hbar) := by
  unfold whiteGraphWeight
  fun_prop

private def whiteBandWeight (hbar : ℝ) (j : ℤ) : ℝ :=
  Real.sqrt (1 + hbar * (2 : ℝ) ^ j)

private theorem whiteBandWeight_nonneg (hbar : ℝ) (j : ℤ) : 0 ≤ whiteBandWeight hbar j :=
  Real.sqrt_nonneg _

private theorem dyadicWeight_bounds {hbar : ℝ} (hh : 0 ≤ hbar) {j : ℤ} {p : Space3}
    (hp : p ∈ whiteDyadicBand j) :
    whiteBandWeight hbar j ≤ whiteGraphWeight hbar p ∧
      whiteGraphWeight hbar p ≤ Real.sqrt 2 * whiteBandWeight hbar j := by
  refine ⟨Real.sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left hp.1 hh) 1), ?_⟩
  rw [whiteGraphWeight, whiteBandWeight, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  have hx := mul_le_mul_of_nonneg_left hp.2.le hh
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hx
  linarith

set_option maxHeartbeats 1000000 in
/-- Every vector supported in a dyadic band is in the one-body graph.
Both bounds are independent of the number of modes in the band. -/
theorem whiteWeighted_dyadic_vector {hbar : ℝ} (hh : 0 ≤ hbar) {j : ℤ}
    (u : realFrameSpace) (hu : WhiteSupported (whiteDyadicBand j) u) :
    ∃ hU : u ∈ whiteWeightedDomain (whiteGraphWeight hbar),
      whiteBandWeight hbar j * ‖u‖ ≤ ‖whiteWeightedMap _ ⟨u, hU⟩‖ ∧
      ‖whiteWeightedMap _ ⟨u, hU⟩‖ ≤ (Real.sqrt 2 * whiteBandWeight hbar j) * ‖u‖ := by
  let B := whiteBandWeight hbar j
  have hB : 0 ≤ B := whiteBandWeight_nonneg hbar j
  have hG (p : Space3) : 0 ≤ whiteGraphWeight hbar p := Real.sqrt_nonneg _
  have h1 := whiteWeighted_const_mem 1 u
  have hhigh (p : Space3) (hp : p ∈ whiteDyadicBand j) :
      |whiteGraphWeight hbar p| ≤ (Real.sqrt 2 * B) * |(1 : ℝ)| := by
    rw [abs_of_nonneg (hG p), abs_one, mul_one]
    exact (dyadicWeight_bounds hh hp).2
  obtain ⟨hw, huw⟩ := whiteWeighted_of_support (whiteGraphWeight_measurable hbar)
    (mul_nonneg (Real.sqrt_nonneg 2) hB) (s := whiteDyadicBand j) hhigh ⟨u, h1⟩ hu
  have hlow (p : Space3) (hp : p ∈ whiteDyadicBand j) :
      |B| ≤ 1 * |whiteGraphWeight hbar p| := by
    rw [abs_of_nonneg hB, one_mul, abs_of_nonneg (hG p)]
    exact (dyadicWeight_bounds hh hp).1
  obtain ⟨hcB, hc⟩ := whiteWeighted_of_support (measurable_const (a := B))
    (show (0 : ℝ) ≤ 1 by norm_num) (s := whiteDyadicBand j) hlow ⟨u, hw⟩ hu
  rw [whiteWeighted_const B u hcB, norm_smul, Real.norm_eq_abs, abs_of_nonneg hB, one_mul] at hc
  rw [whiteWeighted_const 1 u h1, one_smul] at huw
  exact ⟨hw, hc, huw⟩

end QG.Scalar.Laboratory
