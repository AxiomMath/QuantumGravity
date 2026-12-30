import QG.Scalar.Fields.SplitStress.LabSplitFramePrice
import QG.Scalar.Fields.SplitStress.LabSplitPairCut
import QG.Scalar.Laboratory.Communication.Probes.SplitFrame

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Fields Canonical.AppliedStress
open private labSplitPairAt labSplitPairAt_continuousOn from QG.Scalar.Fields.SplitStress.LabSplitPairCut

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}
    (V : Label → x.H.E) (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
    (hVc : Continuous V)
    (hTc : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))

theorem flat_pairs
    (bilinear : ∀ s v, ∃ B : Label →ₗ[ℝ] Label →ₗ[ℝ] x.H.E,
      ∀ z w, B z w = labSplitPair V T s z w v) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (p : SplitFrame) (j : Index),
      ∃ a : Index → ℝ, (∑ k, |a k|) ≤ D ∧ ∀ (R : Smoothing) (r : Space3) (n : ℕ),
        labSplitPairCut V T hVc hTc R p.positive p.posDef n r 0 j =
          ∑ k, a k • labSplitPairCut V T hVc hTc R p.positive
            (Matrix.PosDef.one : (1 : Mat3).PosDef) n r 0 k := by
  obtain ⟨B, hB, frameBound⟩ := labSplit_frame_price
  refine ⟨max 1 (4 * (B * B)), le_max_left _ _, fun p j => ?_⟩
  let d : ℝ := (Real.sqrt p.h.det)⁻¹
  let w : Index → Index → ℝ :=
    Fin.cases (Fin.cases d (fun _ : Axis => 0))
      (fun i : Axis => Fin.cases 0 (labSplitFrame p.h i))
  let a (k : Index) : ℝ := d * w j k
  obtain ⟨hd, hw⟩ := frameBound p.h p.posDef p.margin
  have hd₀ : 0 ≤ d := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have habs (i k : Index) : |w i k| ≤ B := by
    cases i using Fin.cases <;> cases k using Fin.cases <;>
      simp only [w, Fin.cases_zero, Fin.cases_succ, abs_zero, abs_of_nonneg hd₀]
    · exact hd
    · exact hB
    · exact hB
    · exact hw _ _
  have hCoeff : (∑ k, |a k|) ≤ max 1 (4 * (B * B)) := by
    calc
      (∑ k, |a k|) ≤ ∑ _ : Index, B * B := by
        apply Finset.sum_le_sum
        intro k _
        rw [show a k = d * w j k from rfl, abs_mul, abs_of_nonneg hd₀]
        exact mul_le_mul hd (habs j k) (abs_nonneg _) hB
      _ = 4 * (B * B) := by simp [Index, nsmul_eq_mul]
      _ ≤ _ := le_max_right _ _
  refine ⟨a, hCoeff, fun R r n => ?_⟩
  have flatFrame : labSplitFrame (1 : Mat3) = 1 := by
    simp [labSplitFrame]
  let putSpatial : Test →ₗ[ℝ] Label :=
    (LinearMap.inr ℝ Slice Slice).comp
      ((LinearMap.inr ℝ TT Test).comp ((-c.hbar) • LinearMap.id))
  have flatAxis (u : Test) (k : Axis) :
      labSplitAxes c (1 : Mat3) u k.succ = putSpatial (QG.Geometry.testD k u) := by
    have hSum : (∑ i : Axis, (1 : Mat3) k i • QG.Geometry.testD i u) =
        QG.Geometry.testD k u := by
      classical
      simp [Matrix.one_apply, ite_smul]
    change (0, (0, (-c.hbar) • ∑ i : Axis, labSplitFrame 1 k i • QG.Geometry.testD i u)) = _
    rw [flatFrame, hSum]
    rfl
  have timeAxis (u : Test) :
      labSplitAxes c p.h u 0 = d • labSplitAxes c (1 : Mat3) u 0 := by
    change ((0, (-c.hbar / Real.sqrt p.h.det) • u), 0) =
      d • ((0, (-c.hbar / Real.sqrt (1 : Mat3).det) • u), 0)
    simp only [Matrix.det_one, Real.sqrt_one, div_one, Prod.smul_mk, smul_zero, smul_smul, d]
    rw [div_eq_mul_inv, mul_comm (-c.hbar)]
  have axes (u : Test) (i : Index) :
      labSplitAxes c p.h u i = ∑ k, w i k • labSplitAxes c (1 : Mat3) u k := by
    cases i using Fin.cases with
    | zero =>
      simpa only [Fin.sum_univ_succ, w, Fin.cases_zero, Fin.cases_succ, zero_smul,
        Finset.sum_const_zero, add_zero] using timeAxis u
    | succ i =>
      rw [Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ, zero_smul, zero_add, flatAxis]
      change putSpatial (∑ k : Axis, labSplitFrame p.h i k • QG.Geometry.testD k u) = _
      simp only [map_sum, map_smul]
  apply LinearMap.ext
  intro v
  have pairAt (q : ℝ × Space3) :
      labSplitPairAt V T R n 0 j p.h q.1 q.2 v =
        ∑ k, a k • labSplitPairAt V T R n 0 k (1 : Mat3) q.1 q.2 v := by
    let u := labSplitBump R n q.2
    obtain ⟨L, hL⟩ := bilinear q.1 v
    change labSplitPair V T q.1 (labSplitAxes c p.h u 0) (labSplitAxes c p.h u j) v =
      ∑ k, a k • labSplitPair V T q.1 (labSplitAxes c 1 u 0) (labSplitAxes c 1 u k) v
    simp_rw [← hL]
    rw [timeAxis, axes, map_smul, LinearMap.smul_apply, map_sum]
    simp only [map_smul, Finset.smul_sum, smul_smul, a]
  let weight (q : ℝ × Space3) := timeBump R p.ρ q.1 * centerBump R p.ρ r q.2
  let F (k : Index) (q : ℝ × Space3) :=
    weight q • labSplitPairAt V T R n 0 k (1 : Mat3) q.1 q.2 v
  have hInt (k : Index) : Integrable (F k) :=
    labSplitIntegrable (R := R) (F := fun h s a => labSplitPairAt V T R n 0 k h s a v)
      p.positive (labSplitPairAt_continuousOn V T hVc hTc R n 0 k v)
      (Matrix.PosDef.one : (1 : Mat3).PosDef) r
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change (∫ q, weight q • labSplitPairAt V T R n 0 j p.h q.1 q.2 v) =
    ∑ k, a k • (∫ q, F k q)
  calc
    _ = ∫ q, ∑ k, a k • F k q := by
      apply integral_congr_ae (ae_of_all _ fun q => ?_)
      rw [pairAt, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    _ = ∑ k, ∫ q, a k • F k q :=
      integral_finsetSum (f := fun k q => a k • F k q) Finset.univ
        (fun k _ => (hInt k).smul (a k))
    _ = _ := by simp only [integral_smul]

end QG.Scalar.Measurements.Laboratory
