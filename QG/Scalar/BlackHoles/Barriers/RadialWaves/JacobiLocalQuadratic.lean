import QG.Scalar.BlackHoles.Barriers.RadialWaves.RelativeSmooth

/-! Pointwise variation of the inverse metric and the squared radius gradient. -/

noncomputable section

open Filter Set QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric)
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

def block2Entry (i j : Idx) : Block2 →L[ℝ] ℝ :=
  let e : Block2 ≃L[ℝ] (Idx → Idx → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  let a : (Idx → Idx → ℝ) →L[ℝ] (Idx → ℝ) := ContinuousLinearMap.proj i
  let c : (Idx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  c.comp (a.comp e.toContinuousLinearMap)

@[simp] theorem block2Entry_apply (i j : Idx) (M : Block2) : block2Entry i j M = M i j := rfl

theorem vacMetric_det_one_negative {b : ℝ → ℝ}
    (hb : step (fun r => (1-b r)/2) 3 5) (p : Plane) : (vacMetric 1 b p).det = -1 := by
  by_cases h : p.2 ≤ 3
  · have hb₁ : b p.2 = 1 := by linarith only [hb.2.2.2.1 p.2 h]
    simp [vacMetric, baseMetric, Matrix.det_fin_two, hb₁]
  · have hr : 0 < p.2 := by linarith only [lt_of_not_ge h]
    have hF : 0 < 1 - 2 / p.2 := by
      refine sub_pos.mpr ((div_lt_iff₀ hr).mpr ?_)
      linarith only [lt_of_not_ge h]
    simp only [vacMetric, baseMetric, div_one, one_pow, one_mul, Matrix.det_fin_two_of]
    calc
      _ = -((1 - b p.2 ^ 2) * (1 - 2/p.2) / (1 - 2/p.2)) - b p.2 ^ 2 := by ring
      _ = _ := by rw [mul_div_cancel_right₀ _ hF.ne']; ring

theorem vacMetric_symm {b : ℝ → ℝ} (p : Plane) : (vacMetric 1 b p).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vacMetric, baseMetric]

theorem part_radius_value (j : Idx) (p : Plane) :
    part j Prod.snd p = if j = 0 then 0 else 1 := by
  fin_cases j <;> simp [part, planeUnit, fderiv_snd]

theorem part_add_smul {r u : Radial} {p : Plane} (hr : DifferentiableAt ℝ r p)
    (hu : DifferentiableAt ℝ u p) (j : Idx) (t : ℝ) :
    part j (r + t • u) p = part j r p + t * part j u p := by
  have h := hr.hasFDerivAt.add (hu.hasFDerivAt.const_smul t)
  unfold part
  rw [h.fderiv]
  rfl

/-- Variation of the matrix inverse along an affine line through an invertible matrix. -/
theorem block2_inverse_variation {M : Block2} (hM : IsUnit M) (N : Block2) :
    HasDerivAt (fun t : ℝ => (M + t • N)⁻¹) (-(M⁻¹ * N * M⁻¹)) 0 := by
  obtain ⟨x, rfl⟩ := hM
  have h : HasDerivAt (fun t : ℝ => (x : Block2) + t • N) N 0 := by
    have ht := ((hasDerivAt_id' (0 : ℝ)).smul_const N).const_add (x : Block2)
    rw [one_smul] at ht
    exact ht
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℝ) x).comp_hasDerivAt_of_eq 0 h (by simp)
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Matrix.coe_units_inv] at hinv
  exact hinv.congr_of_eventuallyEq (Eventually.of_forall
    fun s => Matrix.nonsing_inv_eq_ringInverse _)

theorem block2_inverse_smoothAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Block2} {x : X} (hg : ContDiffAt ℝ ∞ g x) (hd : IsUnit (g x)) :
    ContDiffAt ℝ ∞ (fun y => (g y)⁻¹) x := by
  obtain ⟨v, hv⟩ := hd
  have h := (analyticAt_inverse (𝕜 := ℝ) v).contDiffAt (n := ∞)
  rw [hv] at h
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using h.fun_comp x hg

/-- Vary the squared gradient of the area coordinate at any nonsingular
symmetric base metric. -/
theorem F₂_variation_at {g : Base} {p : Plane} (hg : IsUnit (g p))
    (hSym : (g p).IsSymm) (V : Base) {u : Radial} (hu : DifferentiableAt ℝ u p) :
    HasDerivAt (fun t : ℝ => F₂ (g+t • V) (Prod.snd+t • u) p)
      (2 * raised g u p 1 - ((g p)⁻¹ * V p * (g p)⁻¹) 1 1) 0 := by
  let B : ℝ → Block2 := fun t => (g p + t • V p)⁻¹
  let H := (g p)⁻¹
  let M := H * V p * H
  let R (j : Idx) (t : ℝ) := part j Prod.snd p + t * part j u p
  have hB := block2_inverse_variation hg (V p)
  have hBij (i j : Idx) : HasDerivAt (fun t => B t i j) (-M i j) 0 := by
    have hE := (block2Entry i j).hasFDerivAt.comp_hasDerivAt 0 hB
    change HasDerivAt ((block2Entry i j) ∘ B) (block2Entry i j (-M)) 0 at hE
    rw [map_neg, block2Entry_apply] at hE
    exact hE
  have hR (j : Idx) : HasDerivAt (R j) (part j u p) 0 := by
    have ht := ((hasDerivAt_id' (0 : ℝ)).mul_const (part j u p)).const_add (part j Prod.snd p)
    rw [one_mul] at ht
    exact ht
  have hE (t : ℝ) :
      F₂ (g + t • V) (Prod.snd + t • u) p = ∑ i : Idx, ∑ j : Idx, B t i j * R j t * R i t := by
    simp only [F₂, raised, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply,
      part_add_smul differentiableAt_snd hu, B, R, Finset.sum_mul]
  change HasDerivAt (fun t : ℝ => F₂ (g+t • V) (Prod.snd+t • u) p)
    (2 * raised g u p 1 - M 1 1) 0
  simp_rw [hE]
  have hsum := HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.sum (fun j (_ : j ∈ Finset.univ) => ((hBij i j).mul (hR j)).mul (hR i)))
  convert hsum using 1
  · funext t
    simp only [Finset.sum_apply, Pi.mul_apply]
  · have hs : (g p)⁻¹ 0 1 = (g p)⁻¹ 1 0 := hSym.inv.apply 1 0
    simp [B, R, Fin.sum_univ_two, part_radius_value, hs, raised, Matrix.mulVec, dotProduct]
    ring

theorem F₂_variation {b : ℝ → ℝ} (hb : step (fun r => (1-b r)/2) 3 5) {p : Plane}
    (_hp : 0 < p.2) (V : Base) (u : Radial) (h : ∀ j : ℕ, ContDiff ℝ j V ∧ ContDiff ℝ j u)
    (_hs : ∀ q, (V q).IsSymm) :
    let g := vacMetric 1 b
    HasDerivAt (fun t : ℝ => F₂ (g+t • V) (Prod.snd+t • u) p)
      (2 * raised g u p 1 - ((g p)⁻¹ * V p * (g p)⁻¹) 1 1) 0 :=
  F₂_variation_at ((Matrix.isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_ne_zero.mpr (by rw [vacMetric_det_one_negative hb]; norm_num))
    (vacMetric_symm p) V ((h 1).2.differentiable (by simp) p)

end QG.Scalar.Barriers
