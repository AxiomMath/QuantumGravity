import QG.Scalar.Fields.SplitStress.LabSplitFourier
import QG.Scalar.Fields.SplitStress.LabSplitGraph

/-! Theorem 6 · The commuting shifts of the resolved split-row axes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson
open Boson.Labels (transformSchwartz_apply)

set_option autoImplicit false

/-- A spatial axis is a scalar momentum label, so its commuting shift vanishes. -/
theorem labSplitAxes_spatial_commutingShift (c : Constants) (h : Mat3) (u : Test) (j : Axis) :
    commutingShift (labSplitAxes c h u j.succ) = 0 := by
  funext k i
  rcases i with ij | a
  · simp [commutingShift, labSplitAxes, sc, fourierSlice]
    change transform (0 : Test) k = 0
    rw [← transformSchwartz_apply, map_zero, zero_apply]
  · cases a
    simp [commutingShift, labSplitAxes, sc, fourierSlice_zero]

/-- The spatial cut field is a Stone generator of the ordinary displacement line. -/
theorem labSplitAxes_spatial_stone {H : Hilbert} {c : Constants} (a : Shear c)
    (S : Sectors H) (b : WhiteBasis) (h : Mat3) (u : Test) (j : Axis) :
    Stone (a.field S b (labSplitAxes c h u j.succ))
      (fun t => S.displacement (t • amplitude c.hbar (labSplitAxes c h u j.succ))) := by
  let z := labSplitAxes c h u j.succ
  have hShift : shift (amplitude c.hbar z) = 0 :=
    shift_zero_of_commuting c.quantum (labSplitAxes_spatial_commutingShift c h u j)
  have hLine : (fun t : ℝ => (a.twist S b (t • shift (amplitude c.hbar z))).trans
      (S.displacement (t • amplitude c.hbar z))) =
      fun t => S.displacement (t • amplitude c.hbar z) := by
    funext t
    ext v
    change S.displacement (t • amplitude c.hbar z) (a.twist S b (t • shift (amplitude c.hbar z)) v) = _
    rw [hShift, smul_zero, a.twist_zero S b]
  rw [← hLine]
  exact a.stone_product_line S b z

/-- On the physical identification, the entire spatial-axis graph is the
graph of the ordinary Stone generator. -/
theorem labSplitAxes_spatial_graph {c : Constants} {x : Realized c}
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
    (h : Mat3) (u : Test) (j : Axis) (v y : x.H.E) :
    Graph (generators a S b (amplitude c.hbar (labSplitAxes c h u j.succ))).2.operator v y ↔
      Graph (x.D.field (labSplitAxes c h u j.succ)).operator (x.J v) (x.J y) := by
  let z := labSplitAxes c h u j.succ
  have hCut := labSplitAxes_spatial_stone a S b h u j
  have hOrd := (generators_spec a S b (amplitude_valid c.quantum z)).2
  exact ((hOrd.2 v y).symm.trans (hCut.2 v y)).trans (labSplitGraph_transport a S b hx z v y)

/-- The time-axis shift is supported on the scalar component and has the
full frequency and inverse-volume factors. -/
theorem labSplitAxes_time_commutingShift (c : Constants) (h : Mat3) (u : Test)
    (k : Space3) (i : Component) :
    commutingShift (labSplitAxes c h u 0) k i =
      if i = sc then (‖k‖ : ℂ) * ((-c.hbar / Real.sqrt h.det : ℝ) : ℂ) * transform u k
      else 0 := by
  rcases i with ij | a
  · simp [commutingShift, labSplitAxes, sc, fourierSlice_zero]
  · cases a
    simp only [sc, commutingShift, labSplitAxes, Fin.cases_zero, ite_true,
      fourierSlice, Sum.elim_inr]
    rw [← transformSchwartz_apply, map_smul, smul_apply, Complex.real_smul,
      transformSchwartz_apply, mul_assoc]

/-- A constant depending only on the physical constants bounds the time
shift by one power of the momentum, uniformly in admissible metrics and bumps. -/
theorem labSplitBump_time_commutingShift_norm_le (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (R : Smoothing) (h : Mat3), h.PosDef →
      (∀ i j, |h i j - (1 : Mat3) i j| ≤ 3 / 16) →
      ∀ (n : ℕ) (r k : Space3) (i : Component),
        ‖commutingShift (labSplitAxes c h (labSplitBump R n r) 0) k i‖ ≤ C * ‖k‖ := by
  obtain ⟨B, hB, hPrice⟩ := labSplit_frame_price
  have hκ : 0 ≤ labSplitFourierNormalization := by
    unfold labSplitFourierNormalization
    positivity
  refine ⟨c.hbar * B * labSplitFourierNormalization,
    mul_nonneg (mul_nonneg c.quantum.le hB) hκ, ?_⟩
  intro R h hh hclose n r k i
  rw [labSplitAxes_time_commutingShift]
  by_cases hi : i = sc
  · simp only [hi, ite_true, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (norm_nonneg k), abs_of_nonneg c.quantum.le,
      div_eq_mul_inv, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg h.det))]
    have hMetric := mul_le_mul_of_nonneg_left (hPrice h hh hclose).1 c.quantum.le
    calc
      _ ≤ ‖k‖ * (c.hbar * B) * labSplitFourierNormalization :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMetric (norm_nonneg k))
          (labSplitBump_transform_norm_le R n r k) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (mul_nonneg c.quantum.le hB))
      _ = _ := by ring
  · rw [ite_eq_right hi, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg c.quantum.le hB) hκ) (norm_nonneg _)

/-- At every momentum and component the time shift converges to the point profile with the
Fourier normalization. -/
theorem labSplitBump_time_commutingShift_tendsto (c : Constants) (h : Mat3) (R : Smoothing)
    (r k : Space3) (i : Component) :
    Tendsto (fun n => commutingShift (labSplitAxes c h (labSplitBump R n r) 0) k i) atTop
      (𝓝 (if i = sc then (‖k‖ : ℂ) * ((-c.hbar / Real.sqrt h.det : ℝ) : ℂ) *
        (labSplitTranslationPhase k r * (labSplitFourierNormalization : ℂ)) else 0)) := by
  simp_rw [labSplitAxes_time_commutingShift]
  by_cases hi : i = sc
  · simpa only [ite_eq_left hi] using (labSplitBump_transform_tendsto R r k).const_mul
      ((‖k‖ : ℂ) * ((-c.hbar / Real.sqrt h.det : ℝ) : ℂ))
  · simp only [ite_eq_right hi]
    exact tendsto_const_nhds

end QG.Scalar.Fields
