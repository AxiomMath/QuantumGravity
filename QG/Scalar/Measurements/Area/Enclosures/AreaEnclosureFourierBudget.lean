import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScaledPropagation

/-! Circle and observation budgets for the compact-profile Fourier application. -/

noncomputable section

open Complex MeasureTheory Metric Set

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The factor by which the physical amplitude divided by √p differs from the
unitary Fourier transform is kept explicit. The constant uses only the offset
interval, the action normalization and the profile L² bound. -/
theorem areaEnclosureCompactFourier_physical_circle {D a b C M ℏ : ℝ} {q : ℝ → E}
    (hD : 0 ≤ D) (hab : a ≤ b) (ha : -D ≤ a) (hb : b ≤ D)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hq : MemLp q 2 (volume.restrict (Icc a b)))
    (hProfile : Real.sqrt (∫ x in Icc a b, ‖q x‖^2) ≤ C*M)
    {R : ℝ} (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (576*R)) :
    ‖Real.sqrt (2/ℏ) • areaEnclosureCompactFourier a b q z‖ ≤
      max 1 (Real.sqrt (2/ℏ) * ((Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (b-a)) * C) *
        Real.exp ((576*D)*R) * M := by
  have hzNorm : ‖z‖ = 576*R := by simpa only [mem_sphere, dist_zero_right] using hz
  let B := Real.sqrt (2/ℏ) * ((Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (b-a))
  have hB : 0 ≤ B := by unfold B; positivity
  have he : Real.exp (D*|z.im|) ≤ Real.exp ((576*D)*R) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ D*‖z‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hD
      _ = _ := by rw [hzNorm]; ring
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2/ℏ) * (((Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (b-a)) *
        Real.sqrt (∫ x in Icc a b, ‖q x‖^2) * Real.exp (D*|z.im|)) :=
      mul_le_mul_of_nonneg_left (areaEnclosureCompactFourier_L2_bound hab ha hb hq z)
        (Real.sqrt_nonneg _)
    _ = B * (Real.sqrt (∫ x in Icc a b, ‖q x‖^2) * Real.exp (D*|z.im|)) := by unfold B; ring
    _ ≤ B * ((C*M) * Real.exp ((576*D)*R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hProfile he (Real.exp_nonneg _)
        (mul_nonneg hC hM)) hB
    _ = B*C * Real.exp ((576*D)*R) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_nonneg _)) hM

/-- The scaled Hölder estimate with a radius-independent observation exponent
and an explicit exponential radius budget. Both observations can be bounded
by any ε between the actual source norm and M. -/
theorem areaEnclosureHolder_of_exponentialCircle (G : ℂ → E) (hG : Differentiable ℂ G)
    {C d M R : ℝ} (hC : 1 ≤ C) (hd : 0 ≤ d) (hM : 0 < M) (hR : 1 ≤ R)
    (hCircle : ∀ z ∈ sphere (0 : ℂ) (576*R), ‖G z‖ ≤ C*Real.exp (d*R)*M) :
    let f := fun p : ℝ => G p
    let α := areaRadialPropagationExponent
    let B := 296*C^(1-α) * Real.exp ((d+1)*(1-α)*R)
    (∀ ε : ℝ, areaRadialNorm f R (2*R) ≤ ε → ε ≤ M →
      areaRadialNorm f 0 (2*R) ≤ B*M^(1-α)*ε^α) ∧
    (∀ ε : ℝ, areaRadialNorm f (-(2*R)) (-R) ≤ ε → ε ≤ M →
      areaRadialNorm f 0 R ≤ B*M^(1-α)*ε^α) := by
  intro f α B
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hα' : 0 < 1-α := sub_pos.mpr areaRadialPropagationExponent_mem.2
  let A := C*Real.exp (d*R)*M
  have hA : 0 < A := by unfold A; positivity
  have hMbound : M ≤ R*A := by
    have hdR : 0 ≤ d*R := mul_nonneg hd hR₀.le
    have he := Real.one_le_exp_iff.mpr hdR
    have hCe : 1 ≤ C*Real.exp (d*R) := by
      simpa only [one_mul] using mul_le_mul hC he (by norm_num) hC₀.le
    calc
      M = 1*(1*M) := by ring
      _ ≤ R*A := mul_le_mul hR (mul_le_mul_of_nonneg_right hCe hM.le)
        (by positivity) hR₀.le
  have hRA : R*A ≤ C*Real.exp ((d+1)*R)*M := by
    have hExp : R ≤ Real.exp R := (by linarith [Real.add_one_le_exp R])
    have heq : (d+1)*R = d*R+R := by ring
    calc
      _ ≤ Real.exp R*A := mul_le_mul_of_nonneg_right hExp hA.le
      _ = _ := by rw [heq, Real.exp_add]; unfold A; ring
  have h := areaRadialHolder_scaled_placements G hG hR₀ hA hCircle
  have hInterp {L ε : ℝ} (hε : 0 ≤ ε)
      (hL : L ≤ 296*(R*A)^(1-α)*ε^α) :
      L ≤ B*M^(1-α)*ε^α := by
    calc
      _ ≤ 296*(C*Real.exp ((d+1)*R)*M)^(1-α)*ε^α := hL.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (mul_nonneg hR₀.le hA.le) hRA hα'.le) (by norm_num))
          (Real.rpow_nonneg hε _))
      _ = _ := by
        rw [Real.mul_rpow (by positivity : 0 ≤ C*Real.exp ((d+1)*R)) hM.le,
          Real.mul_rpow hC₀.le (Real.exp_nonneg _), ← Real.exp_mul]
        unfold B
        ring_nf
  exact ⟨fun ε hObs hε => hInterp ((areaRadialNorm_nonneg f _ _).trans hObs)
      (h.1 ε hObs (hε.trans hMbound)),
    fun ε hObs hε => hInterp ((areaRadialNorm_nonneg f _ _).trans hObs)
      (h.2 ε hObs (hε.trans hMbound))⟩

end QG.Scalar.Laboratory
