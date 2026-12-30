import QG.Scalar.Laboratory.Dials.LabRotationLocal

/-! A uniform bound on differences of physical rotations from the three
plane-generator graph norms on the same input column. -/

noncomputable section
open Matrix
open scoped InnerProductSpace BigOperators NNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson QG.Scalar.Laboratory.LabTriangle QG.Scalar.Laboratory.LabTriangle.RotationPlanes
open private axis_norm axis_inner centre_edge_first centre_edge_second lorentz_ext
  from QG.Scalar.Laboratory.Dials.LabTriangleCalibration
open private spatial_inner from QG.Scalar.Laboratory.Dials.LabRotationPlanes
open private sectors boost_eq from QG.Scalar.Laboratory.Dials.LabTriangleMoved

set_option autoImplicit false

private theorem proper_frame_eq_of_two_columns {A B : Mat3}
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hAd : A.det = 1) (hBd : B.det = 1)
    (h₀ : ∀ i, A i 0 = B i 0) (h₁ : ∀ i, A i 1 = B i 1) : A = B := by
  let C := Aᵀ * B
  have hAt : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
  have hC : Cᵀ * C = 1 := by
    dsimp only [C]
    rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc A Aᵀ, hAt, one_mul, hB]
  have hCd : C.det = 1 := by simp only [C, det_mul, det_transpose, hAd, hBd, one_mul]
  have hC₀ (i : Axis) : C i 0 = (1 : Mat3) i 0 := by
    have h := congrArg (fun M : Mat3 => M i 0) hA
    simpa only [C, Matrix.mul_apply, h₀] using h
  have hC₁ (i : Axis) : C i 1 = (1 : Mat3) i 1 := by
    have h := congrArg (fun M : Mat3 => M i 1) hA
    simpa only [C, Matrix.mul_apply, h₁] using h
  have hC₀₂ : C 0 2 = 0 := by
    have h := congrArg (fun M : Mat3 => M 0 2) hC
    norm_num [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, hC₀, Matrix.one_apply] at h
    exact h
  have hC₁₂ : C 1 2 = 0 := by
    have h := congrArg (fun M : Mat3 => M 1 2) hC
    norm_num [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, hC₁, Matrix.one_apply] at h
    exact h
  have hC₂₂ : C 2 2 = 1 := by
    simpa [Matrix.det_fin_three, hC₀, hC₁, hC₀₂, hC₁₂, Matrix.one_apply] using hCd
  have hCeq : C = 1 := by
    ext i j
    fin_cases j
    · exact hC₀ i
    · exact hC₁ i
    · fin_cases i <;> norm_num [hC₀₂, hC₁₂, hC₂₂, Matrix.one_apply]
  calc
    A = A * C := by rw [hCeq, mul_one]
    _ = B := by
      dsimp only [C]
      rw [← mul_assoc, hAt, one_mul]

private def placedCentres (g : Mat3) (i : Fin 40) : Space3 :=
  g.toEuclideanLin (centres i)

private theorem placedCentres_frame {g : Mat3} (hO : gᵀ * g = 1) (hDet : g.det = 1) :
    placedCentres g ∈ good ∧ QG.Scalar.Laboratory.LabTriangle.frame (placedCentres g) = g := by
  let Z := placedCentres g
  have he (b : Bool) : edge Z b = g.toEuclideanLin (edge centres b) := by
    exact (map_sub g.toEuclideanLin _ _).symm
  have he₀ : edge Z false = g.toEuclideanLin (axis 0) := (he false).trans
    (congrArg g.toEuclideanLin centre_edge_first)
  have he₁ : edge Z true = g.toEuclideanLin (axis 1) := (he true).trans
    (congrArg g.toEuclideanLin centre_edge_second)
  have hinner (p q : Space3) :
      ⟪g.toEuclideanLin p, g.toEuclideanLin q⟫_ℝ = ⟪p,q⟫_ℝ := spatial_inner g hO p q
  have hn (p : Space3) : ‖g.toEuclideanLin p‖ = ‖p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using hinner p p
  have hn₀ : ‖edge Z false‖ = 1 := by rw [he₀, hn, axis_norm]
  have hn₁ : ‖edge Z true‖ = 1 := by rw [he₁, hn, axis_norm]
  have hi : ⟪edge Z false, edge Z true⟫_ℝ = 0 := by rw [he₀, he₁, hinner, axis_inner]
  have hgood : Z ∈ good := by
    change 0 < determinant (gram Z)
    norm_num [determinant, Lab.gram, hn₀, hn₁, hi]
  have hfirst : first Z = edge Z false := by simp [first, hn₀]
  have hresidual : QG.Scalar.Laboratory.LabTriangle.residual Z = edge Z true := by
    simp [QG.Scalar.Laboratory.LabTriangle.residual, hfirst, hi]
  have hsecond : second Z = edge Z true := by simp [second, hresidual, hn₁]
  have hcol (j i : Axis) : g.toEuclideanLin (axis j) i = g i j := by
    change (g.mulVec (Pi.single j 1)) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hfcol (j i : Axis) :
      QG.Scalar.Laboratory.LabTriangle.frame Z i j = frameAxis Z j i := rfl
  refine ⟨hgood, proper_frame_eq_of_two_columns (frame_orthogonal hgood) hO
    (frame_det hgood) hDet ?_ ?_⟩
  · intro i
    rw [hfcol]
    change first Z i = _
    rw [hfirst, he₀, hcol]
  · intro i
    rw [hfcol]
    change second Z i = _
    rw [hsecond, he₁, hcol]

private theorem pose_good_of_cutoff {X : Forty} (hX : triangle.ζ (gram X) ≠ 0) :
    X ∈ good := by
  have hdet : (1 : ℝ) / 4 < determinant (gram X) :=
    lt_of_not_ge fun h => hX (cutoff_zero _ (Or.inl h))
  exact (by norm_num : (0 : ℝ) < 1/4).trans hdet

private theorem exists_relative_placement {X Y : Forty} (hX : X ∈ good) (hY : Y ∈ good) :
    ∃ Z : Forty, composeBoost (triangle.pose Y) (triangle.pose Z) = triangle.pose X ∧
      ‖Z - centres‖ ≤ ‖boostMatrix (triangle.pose X) - boostMatrix (triangle.pose Y)‖ := by
  let A := QG.Scalar.Laboratory.LabTriangle.frame X
  let B := QG.Scalar.Laboratory.LabTriangle.frame Y
  let G := Bᵀ * A
  have hA : Aᵀ * A = 1 := frame_orthogonal hX
  have hB : Bᵀ * B = 1 := frame_orthogonal hY
  have hBt : B * Bᵀ = 1 := mul_eq_one_comm.mp hB
  have hG : Gᵀ * G = 1 := by
    dsimp only [G]
    rw [transpose_mul, transpose_transpose, mul_assoc, ← mul_assoc B Bᵀ, hBt, one_mul, hA]
  have hGd : G.det = 1 := by
    simp only [G, det_mul, det_transpose, show A.det = 1 from frame_det hX,
      show B.det = 1 from frame_det hY, one_mul]
  obtain ⟨hZ, hFrame⟩ := placedCentres_frame hG hGd
  have hBG : B * G = A := by
    dsimp only [G]
    rw [← mul_assoc, hBt, one_mul]
  refine ⟨placedCentres G, ?_, ?_⟩
  · apply lorentz_ext
    apply LinearEquiv.ext
    intro p
    change (pose Y).L ((pose (placedCentres G)).L p) = (pose X).L p
    rw [pose_on_good hZ, pose_on_good hY, pose_on_good hX, hFrame]
    change (p.1, B.toEuclideanLin (G.toEuclideanLin p.2)) = (p.1, A.toEuclideanLin p.2)
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hBG]
  · let N := ‖boostMatrix (triangle.pose X) - boostMatrix (triangle.pose Y)‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    let p := centres i
    have hp : ‖p‖ ≤ 1 := by
      dsimp only [p, centres]
      split_ifs <;> simp [axis_norm]
    have hInv : Bᵀ.toEuclideanLin (B.toEuclideanLin p) = p := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hB, Matrix.toLpLin_one]
      rfl
    have hNorm (q : Space3) : ‖Bᵀ.toEuclideanLin q‖ = ‖q‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have hBt' : Bᵀᵀ * Bᵀ = 1 := by simpa only [transpose_transpose] using hBt
      have hInner : ⟪Bᵀ.toEuclideanLin q, Bᵀ.toEuclideanLin q⟫_ℝ = ⟪q, q⟫_ℝ :=
        spatial_inner Bᵀ hBt' q q
      simpa only [real_inner_self_eq_norm_sq] using hInner
    have hstep : G.toEuclideanLin p - p =
        Bᵀ.toEuclideanLin (A.toEuclideanLin p - B.toEuclideanLin p) := by
      dsimp only [G]
      rw [map_sub, hInv, Matrix.toLpLin_mul_same]
      rfl
    change ‖G.toEuclideanLin p - p‖ ≤ N
    rw [hstep, hNorm]
    calc
      _ ≤ ‖(boostMatrix (triangle.pose X) - boostMatrix (triangle.pose Y)) (0, p)‖ := by
        change ‖A.toEuclideanLin p - B.toEuclideanLin p‖ ≤
          ‖(pose X).L (0, p) - (pose Y).L (0, p)‖
        rw [pose_on_good hX, pose_on_good hY]
        exact le_max_right _ _
      _ ≤ N * ‖((0, p) : Four)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ N := by
        apply mul_le_of_le_one_right (norm_nonneg _)
        exact max_le (by simp) hp

/-- Uniform control of the physical rotations on the range of the unit ball
under the dial, using the sum of the three graph norms on that same range. -/
theorem dial_rotation_le_of_graph {c : Constants} {x : Realized c} {d : Op x.H}
    (B : LocalBound) {G N : ℝ≥0} (hN : ‖d‖ ≤ N)
    (hGraph : ∀ v : x.H.E, ‖v‖ ≤ 1 →
      ∃ w : Axis → x.H.E, (∀ i, Graph (rotationSpectrum x i).operator (d v) (w i)) ∧
        ∑ i, ‖w i‖ ≤ G)
    (X Y : Forty) (hX : triangle.ζ (gram X) ≠ 0) (hY : triangle.ζ (gram Y) ≠ 0)
    (v : x.H.E) (hv : ‖v‖ ≤ 1) :
    ‖x.F.boost (triangle.pose X) (d v) - x.F.boost (triangle.pose Y) (d v)‖ ≤
      (B.constant * (G : ℝ) + 2 * (N : ℝ) / B.radius) *
        ‖boostMatrix (triangle.pose X) - boostMatrix (triangle.pose Y)‖ := by
  let D := ‖boostMatrix (triangle.pose X) - boostMatrix (triangle.pose Y)‖
  have hD : 0 ≤ D := norm_nonneg _
  have hfar : 0 ≤ 2 * (N : ℝ) / B.radius :=
    div_nonneg (mul_nonneg (by norm_num) N.coe_nonneg) B.radius_pos.le
  obtain ⟨Z, hPose, hZ⟩ := exists_relative_placement (pose_good_of_cutoff hX) (pose_good_of_cutoff hY)
  by_cases hNear : D < B.radius
  · have hz : Z ∈ Metric.ball centres B.radius := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hZ.trans_lt hNear
    obtain ⟨w, hw, hSum⟩ := hGraph v hv
    have hComp : x.F.boost (triangle.pose X) (d v) =
        x.F.boost (triangle.pose Y) (x.F.boost (triangle.pose Z) (d v)) := by
      rw [← hPose]
      simp only [boost_eq, Sectors.boost_compose]
    rw [hComp, ← map_sub, LinearIsometryEquiv.norm_map]
    calc
      _ ≤ ‖Z - centres‖ * (B.constant * ∑ i, ‖w i‖) := localRotation_le x B hz hw
      _ ≤ D * (B.constant * (G : ℝ)) :=
        mul_le_mul hZ (mul_le_mul_of_nonneg_left hSum B.constant_nonneg)
          (mul_nonneg B.constant_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (w i))) hD
      _ ≤ _ := by
        rw [mul_comm D]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hfar) hD
  · have hvN : ‖d v‖ ≤ (N : ℝ) :=
      (d.le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hN)
    calc
      _ ≤ ‖x.F.boost (triangle.pose X) (d v)‖ + ‖x.F.boost (triangle.pose Y) (d v)‖ :=
        norm_sub_le _ _
      _ ≤ 2 * (N : ℝ) := by
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, two_mul]
        exact add_le_add hvN hvN
      _ = (2 * (N : ℝ) / B.radius) * B.radius := (div_mul_cancel₀ _ B.radius_pos.ne').symm
      _ ≤ (2 * (N : ℝ) / B.radius) * D :=
        mul_le_mul_of_nonneg_left (le_of_not_gt hNear) hfar
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg B.constant_nonneg G.coe_nonneg)) hD

end QG.Scalar.Measurements.Laboratory
