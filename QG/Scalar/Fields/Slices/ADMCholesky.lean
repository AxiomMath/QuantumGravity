import QG.Scalar.Fields.Reconstruction.CausalCone
import QG.Scalar.Fields.Slices.ADMWaitSupport
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A smooth three-dimensional frame for a positive spatial inverse metric. -/

noncomputable section

open Matrix Set
open scoped Matrix ContDiff

namespace QG.Scalar.Fields

open ScalarModel

private def cholPivot (G : Mat3) : ℝ := G 1 1 - G 0 1 ^ 2 / G 0 0

private def cholCross (G : Mat3) : ℝ := G 1 2 - G 0 1 * G 0 2 / G 0 0

private def cholLast (G : Mat3) : ℝ := G 2 2 - G 0 2 ^ 2 / G 0 0 - cholCross G ^ 2 / cholPivot G

/-- Upper triangular factor of the inverse spatial metric. -/
def admCholesky (G : Mat3) : Mat3 :=
  !![Real.sqrt (G 0 0), G 0 1 / Real.sqrt (G 0 0), G 0 2 / Real.sqrt (G 0 0);
     0, Real.sqrt (cholPivot G), cholCross G / Real.sqrt (cholPivot G);
     0, 0, Real.sqrt (cholLast G)]

@[simp]
theorem admCholesky_one : admCholesky (1 : Mat3) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [admCholesky, cholLast, cholCross, cholPivot,
    Matrix.one_apply]

private theorem cholPivots_pos {G : Mat3} (hG : G.PosDef) :
    0 < G 0 0 ∧ 0 < cholPivot G ∧ 0 < cholLast G := by
  have hs := isHermitian_iff_isSymm.mp hG.1
  have h10 : G 1 0 = G 0 1 := hs.apply 0 1
  have h20 : G 2 0 = G 0 2 := hs.apply 0 2
  have h21 : G 2 1 = G 1 2 := hs.apply 1 2
  have hpos (v : Axis → ℝ) (hv : v ≠ 0) : 0 < v ⬝ᵥ G *ᵥ v := by
    simpa only [star_trivial] using hG.dotProduct_mulVec_pos hv
  have h0 : 0 < G 0 0 := by
    have hp := hpos ![1, 0, 0] (by
      intro h
      have he := congrFun h 0
      norm_num at he)
    simpa [dotProduct, mulVec, Fin.sum_univ_three] using hp
  have h1 : 0 < cholPivot G := by
    have hp := hpos ![-G 0 1 / G 0 0, 1, 0] (by
      intro h
      have he := congrFun h 1
      norm_num at he)
    simp [dotProduct, mulVec, Fin.sum_univ_three, h10] at hp
    convert hp using 1
    unfold cholPivot
    field_simp [h0.ne']
    ring
  have h2 : 0 < cholLast G := by
    let y := -cholCross G / cholPivot G
    let x := -(G 0 1 * y + G 0 2) / G 0 0
    have hp := hpos ![x, y, 1] (by
      intro h
      have he := congrFun h 2
      norm_num at he)
    simp [dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21] at hp
    have hquad :
        x * (G 0 0 * x + G 0 1 * y + G 0 2) +
          y * (G 0 1 * x + G 1 1 * y + G 1 2) + (G 0 2 * x + G 1 2 * y + G 2 2) =
        cholPivot G * y ^ 2 + 2 * cholCross G * y + (G 2 2 - G 0 2 ^ 2 / G 0 0) := by
      dsimp [x, cholPivot, cholCross]
      field_simp [h0.ne']
      ring
    rw [hquad] at hp
    convert hp using 1
    dsimp [y, cholLast]
    field_simp [h1.ne']
    ring
  exact ⟨h0, h1, h2⟩

theorem admCholesky_transpose_mul {G : Mat3} (hG : G.PosDef) :
    (admCholesky G)ᵀ * admCholesky G = G := by
  obtain ⟨h0, h1, h2⟩ := cholPivots_pos hG
  have hs := isHermitian_iff_isSymm.mp hG.1
  have h10 : G 1 0 = G 0 1 := hs.apply 0 1
  have h20 : G 2 0 = G 0 2 := hs.apply 0 2
  have h21 : G 2 1 = G 1 2 := hs.apply 1 2
  have hr0 := Real.sq_sqrt h0.le
  have hr1 := Real.sq_sqrt h1.le
  have hr2 := Real.sq_sqrt h2.le
  have hn0 := (Real.sqrt_pos.mpr h0).ne'
  have hn1 := (Real.sqrt_pos.mpr h1).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [admCholesky, Matrix.mul_apply, Fin.sum_univ_three, ← pow_two, hr0, hr1, hr2, h10, h20, h21]
  all_goals
    field_simp [hn0, hn1] <;> simp only [hr0, hr1]
    all_goals
      first
      | (unfold cholLast; field_simp [h0.ne', h1.ne'] ; ring)
      | (simp only [cholPivot, cholCross]; field_simp [h0.ne'] ; ring)

theorem admCholesky_det_pos {G : Mat3} (hG : G.PosDef) : 0 < (admCholesky G).det := by
  obtain ⟨h0, h1, h2⟩ := cholPivots_pos hG
  rw [Matrix.det_fin_three]
  simp [admCholesky, Real.sqrt_pos_of_pos h0, Real.sqrt_pos_of_pos h1,
    Real.sqrt_pos_of_pos h2]

theorem admCholesky_contDiffOn {G : Four → Mat3} {S : Set Four}
    (hG : ∀ p ∈ S, (G p).PosDef)
    (h : ∀ a b, ContDiffOn ℝ ∞ (fun p => G p a b) S) (a b : Axis) :
    ContDiffOn ℝ ∞ (fun p => admCholesky (G p) a b) S := by
  have h0 (p : Four) (hp : p ∈ S) := (cholPivots_pos (hG p hp)).1
  have h1 (p : Four) (hp : p ∈ S) := (cholPivots_pos (hG p hp)).2.1
  have h2 (p : Four) (hp : p ∈ S) := (cholPivots_pos (hG p hp)).2.2
  have hd : ContDiffOn ℝ ∞ (fun p => cholPivot (G p)) S :=
    (h 1 1).sub (((h 0 1).pow 2).div (h 0 0) fun p hp => (h0 p hp).ne')
  have he : ContDiffOn ℝ ∞ (fun p => cholCross (G p)) S :=
    (h 1 2).sub (((h 0 1).mul (h 0 2)).div (h 0 0) fun p hp => (h0 p hp).ne')
  have hf : ContDiffOn ℝ ∞ (fun p => cholLast (G p)) S :=
    ((h 2 2).sub (((h 0 2).pow 2).div (h 0 0) fun p hp => (h0 p hp).ne')).sub
      ((he.pow 2).div hd fun p hp => (h1 p hp).ne')
  have hr0 := (h 0 0).sqrt fun p hp => (h0 p hp).ne'
  have hr1 := hd.sqrt fun p hp => (h1 p hp).ne'
  have hr2 := hf.sqrt fun p hp => (h2 p hp).ne'
  fin_cases a <;> fin_cases b
  all_goals
    first
    | exact hr0
    | exact hr1
    | exact hr2
    | exact contDiffOn_const
    | exact (h 0 1).div hr0 fun p hp => (Real.sqrt_pos.mpr (h0 p hp)).ne'
    | exact (h 0 2).div hr0 fun p hp => (Real.sqrt_pos.mpr (h0 p hp)).ne'
    | exact he.div hr1 fun p hp => (Real.sqrt_pos.mpr (h1 p hp)).ne'


/-- The Cholesky frame and its inverse are smooth on the actual open wait. -/
theorem wait_cholesky_frame {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length) :
    let R := fun p => admCholesky (waitSpatialMetric e d i p)⁻¹
    (∀ p ∈ interior d i ×ˢ (univ : Set Space3),
      (R p)ᵀ * R p = (waitSpatialMetric e d i p)⁻¹ ∧ 0 < (R p).det) ∧
    (∀ a b, ContDiffOn ℝ ∞ (fun p => R p a b) (interior d i ×ˢ univ)) ∧
    (∀ a b, ContDiffOn ℝ ∞ (fun p => (R p)⁻¹ a b) (interior d i ×ˢ univ)) := by
  intro R
  have hpos (p : Four) (hp : p ∈ interior d i ×ˢ (univ : Set Space3)) :
      ((waitSpatialMetric e d i p)⁻¹).PosDef :=
    (wait_ADM_positive e hd hi hp.1).1.inv
  have hdet (p : Four) (hp : p ∈ interior d i ×ˢ (univ : Set Space3)) :
      0 < (R p).det := admCholesky_det_pos (hpos p hp)
  have hSmooth (a b : Axis) :
      ContDiffOn ℝ ∞ (fun p => R p a b) (interior d i ×ˢ univ) :=
    admCholesky_contDiffOn hpos (wait_inverseSpatial_smooth e hd hi) a b
  exact ⟨fun p hp => ⟨admCholesky_transpose_mul (hpos p hp), hdet p hp⟩, hSmooth,
    inv_contDiffOn_entries hSmooth fun p hp => (hdet p hp).ne'⟩

end QG.Scalar.Fields
