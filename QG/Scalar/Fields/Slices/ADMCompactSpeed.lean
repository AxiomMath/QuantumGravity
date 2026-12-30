import QG.Scalar.Fields.Slices.ADMScalarLowerCompact

/-! One absolute upper speed for a compact extension of near-flat data. -/

noncomputable section

open Set Matrix
open scoped Matrix InnerProductSpace ContDiff

namespace QG.Scalar.Fields
open ScalarModel

private theorem space3_dot_self (u : Space3) :
    (fun j => u j) ⬝ᵥ (fun j => u j) = ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Axis => ℝ)]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun _ _ => (pow_two _).symm

private theorem space3_dot_le (u v : Space3) :
    (fun j => u j) ⬝ᵥ (fun j => v j) ≤ ‖u‖ * ‖v‖ := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
    real_inner_le_norm u v

private theorem spatial_inverse_quad_upper {h : Mat3} (hh : h.PosDef)
    (hlow : ∀ u : Space3, (‖u‖/2)^2 ≤ admSpatialPair h (fun j => u j) (fun j => u j))
    (n : Space3) : admSpatialPair h⁻¹ (fun j => n j) (fun j => n j) ≤ 4 * ‖n‖ ^ 2 := by
  let w : Space3 := WithLp.toLp 2 (h⁻¹ *ᵥ fun j => n j)
  have hw : h *ᵥ (fun j => w j) = fun j => n j := by
    change h *ᵥ (h⁻¹ *ᵥ fun j => n j) = _
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne'), one_mulVec]
  have hq : admSpatialPair h⁻¹ (fun j => n j) (fun j => n j) =
      admSpatialPair h (fun j => w j) (fun j => w j) := by
    simp only [admSpatialPair, hw]
    exact dotProduct_comm ..
  have hupper : admSpatialPair h (fun j => w j) (fun j => w j) ≤ ‖w‖ * ‖n‖ := by
    rw [admSpatialPair, hw]
    exact space3_dot_le w n
  have hwNorm : ‖w‖ ≤ 4 * ‖n‖ := by
    by_contra! hn
    have hsq := mul_lt_mul_of_pos_left hn (show 0 < ‖w‖ by linarith [norm_nonneg n])
    nlinarith only [hsq, hupper, hlow w]
  rw [hq]
  exact hupper.trans (by simpa only [mul_assoc, pow_two] using
    mul_le_mul_of_nonneg_right hwNorm (norm_nonneg n))

/-- The compact extension keeps a global upper speed of five in spatial
Euclidean norm. Its compact region can be chosen before solving the wave. -/
theorem exists_admCompactExtension_speedBound {S K : Set Four} {h : Four → Mat3}
    {N : Function4} {V : Four → Axis → ℝ}
    (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hG : ∀ j k, ContDiffOn ℝ ∞ (fun p => (h p)⁻¹ j k) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (hpos : ∀ p ∈ S, (h p).PosDef)
    (hNb : ∀ p ∈ S, 1/2 ≤ N p ∧ N p ≤ 2)
    (hVb : ∀ p ∈ S, ‖(WithLp.toLp 2 (V p) : Space3)‖ ≤ 1/1000)
    (hlo : ∀ p ∈ S, ∀ u : Space3, (‖u‖/2)^2 ≤ admSpatialPair (h p) (fun j => u j) (fun j => u j)) :
    ∃ A : ADMCompactExtension (fun p => (h p)⁻¹) N V K, A.region ⊆ S ∧
      ∀ p (v : Space3), (fun j => v j) ∈ admVelocities (A.inverseSpatial p)⁻¹ (A.lapse p) (A.shift p) →
        ‖v‖ ≤ 5 := by
  obtain ⟨A,χ,hAS,hχ,hχS,hG',hN',hV'⟩ :=
    exists_admCompactExtension_interpolation hS hK hKS hG hN hV
      (fun p hp => (hpos p hp).inv) (fun p hp => by linarith [(hNb p hp).1])
  refine ⟨A, hAS, ?_⟩
  have hquad (p : Four) (n : Space3) :
      admSpatialPair (A.inverseSpatial p) (fun j => n j) (fun j => n j) ≤ 4 * ‖n‖ ^ 2 := by
    by_cases hp : p ∈ S
    · rw [hG']
      simp only [admSpatialPair, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, space3_dot_self]
      have hr := hχ (mem_range_self p)
      have hb := mul_le_mul_of_nonneg_left
        (spatial_inverse_quad_upper (hpos p hp) (hlo p hp) n) hr.1
      unfold admSpatialPair at hb
      nlinarith only [hb, mul_nonneg (sub_nonneg.mpr hr.2) (sq_nonneg ‖n‖)]
    · have hχ₀ := image_eq_zero_of_notMem_tsupport (fun h => hp (hχS h))
      rw [hG', hχ₀]
      simp only [sub_zero, one_smul, zero_smul, add_zero, admSpatialPair, one_mulVec, space3_dot_self]
      nlinarith [sq_nonneg ‖n‖]
  have hL (p : Four) : A.lapse p ≤ 2 := by
    rw [hN']
    by_cases hp : p ∈ S
    · have hr := hχ (mem_range_self p)
      nlinarith only [mul_le_mul_of_nonneg_left (hNb p hp).2 hr.1, hr.2]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hχS h))]
      norm_num
  have hU (p : Four) : ‖(WithLp.toLp 2 (A.shift p) : Space3)‖ ≤ 1/1000 := by
    have hW : (WithLp.toLp 2 (A.shift p) : Space3) = χ p • (WithLp.toLp 2 (V p) : Space3) := by
      ext j
      exact hV' p j
    rw [hW, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ (mem_range_self p)).1]
    by_cases hp : p ∈ S
    · exact (mul_le_mul_of_nonneg_right (hχ (mem_range_self p)).2 (norm_nonneg _)).trans
        (by simpa using hVb p hp)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hχS h)), zero_mul]
      norm_num
  intro p v hv
  let w : Space3 := (WithLp.toLp 2 (A.shift p) : Space3)
  let n : Space3 := v + w
  let H := (A.inverseSpatial p)⁻¹
  have hh : H.PosDef := (A.inverseSpatial_pos p).inv
  have hInv : H⁻¹ = A.inverseSpatial p :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.inverseSpatial_pos p).det_pos.ne')
  have hC := adm_velocity_support hh (A.lapse_pos p).le (fun j => n j) hv
  have hpair :
      ((fun j => n j) ⬝ᵥ (fun j => v j)) + ((fun j => n j) ⬝ᵥ A.shift p) = ‖n‖ ^ 2 := by
    rw [← dotProduct_add, ← space3_dot_self n]
    rfl
  rw [hpair, abs_of_nonneg (sq_nonneg _), admDirectionalSpeed, hInv] at hC
  have hRoot :
      Real.sqrt (admSpatialPair (A.inverseSpatial p) (fun j => n j) (fun j => n j)) ≤ 2 * ‖n‖ := by
    have hsq : 4 * ‖n‖ ^ 2 = (2 * ‖n‖)^2 := by ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ‖n‖), ← hsq]
    exact Real.sqrt_le_sqrt (hquad p n)
  have hB : ‖n‖ ^ 2 ≤ 4 * ‖n‖ := by
    apply hC.trans
    calc
      _ ≤ A.lapse p * (2 * ‖n‖) := mul_le_mul_of_nonneg_left hRoot (A.lapse_pos p).le
      _ ≤ 2 * (2 * ‖n‖) := mul_le_mul_of_nonneg_right (hL p) (by positivity)
      _ = _ := by ring
  have hn : ‖n‖ ≤ 4 := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right h (show 0 < ‖n‖ by linarith)]
  have hz : v = n - w := by simp [n]
  rw [hz]
  linarith [norm_sub_le n w, hU p]

end QG.Scalar.Fields
