import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiIntegral
import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiAlgebra
import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiLocalQuadratic

/-! First variation of the unit-mass vacuum potential. In the scalar channel
the Laplacian supplies a divergence and a volume correction. We keep the
boundary current explicitly until the compactly supported integration. -/

noncomputable section
open QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.Late (vacMetric)
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

private theorem potential_chain (i : ModeIndex) {X R L : ℝ → ℝ}
    {dx dr dl : ℝ} (w : ℝ)
    (hx : HasDerivAt X dx 0) (hr : HasDerivAt R dr 0) (hl : HasDerivAt L dl 0)
    (hx₀ : X 0 < 1) (hr₀ : R 0 ≠ 0) :
    w * deriv (fun t => eTerm i.type i.degree (X t) / (R t)^2 +
      if i.type = .scalar then L t / R t else 0) 0 =
    w * deriv (fun f => eTerm i.type i.degree f / (R 0)^2) (X 0) * dx -
      2*w*eTerm i.type i.degree (X 0) / (R 0)^3 * dr +
      (if i.type = .scalar then w / R 0 else 0) * (dl - L 0 / R 0 * dr) := by
  have he := (relative_eTerm_analyticAt i hx₀).differentiableAt.hasDerivAt.comp 0 hx
  simp only [Function.comp_def] at he
  have hd := he.fun_div (hr.fun_pow 2) (pow_ne_zero _ hr₀)
  rw [deriv_div_const]
  by_cases hs : i.type = .scalar
  · simp only [ite_eq_left hs]
    rw [(hd.fun_add (hl.fun_div hr hr₀)).deriv]
    norm_num
    field_simp
  · simp only [ite_eq_right hs, add_zero, zero_mul]
    rw [hd.deriv]
    norm_num
    field_simp

private theorem divergence_mul {p : Plane} {H u : Radial} {W C : Idx → Radial}
    (hH : DifferentiableAt ℝ H p) (hu : DifferentiableAt ℝ u p)
    (hW : ∀ j, DifferentiableAt ℝ (W j) p) (hC : ∀ j, DifferentiableAt ℝ (C j) p) :
    planeDivergence (fun j q => H q * W j q + C j q * u q) p =
      (∑ j, part j H p * W j p) + H p * planeDivergence W p +
        planeDivergence C p * u p + ∑ j, C j p * part j u p := by
  simp only [planeDivergence, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd := (hH.hasFDerivAt.fun_mul (hW j).hasFDerivAt).fun_add
    ((hC j).hasFDerivAt.fun_mul hu.hasFDerivAt)
  simp only [part, hd.fderiv, add_apply, smul_apply,
    smul_eq_mul]
  ring

private theorem raised_pairing {g : Base} {p : Plane} (hs : (g p).IsSymm) (f u : Radial) :
    (∑ j, part j f p * raised g u p j) = ∑ j, raised g f p j * part j u p := by
  simp only [Fin.sum_univ_two, raised, Matrix.mulVec, dotProduct, hs.inv.apply 1 0]
  ring

private theorem radius_pairing {g : Base} {p : Plane} (hs : (g p).IsSymm) (u : Radial) :
    (∑ j, raised g Prod.snd p j * part j u p) = raised g u p 1 := by
  rw [← raised_pairing hs]
  simp [Fin.sum_univ_two, part_radius_value]

variable {b : ℝ → ℝ} {h : Radial} {p : Plane}

private theorem boundary_terms {g : Base} (hg : (g p).IsSymm)
    (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p) (hlt : F₂ g Prod.snd p < 1)
    (i : ModeIndex) (hp : 0 < p.2) (hh : ContDiffAt ℝ ∞ h p)
    (V : Base) (u : Radial) (hV : ContDiffAt ℝ ∞ V p) (hu : ContDiffAt ℝ ∞ u p) :
    let M := (g p)⁻¹ * V p * (g p)⁻¹
    let H := scalarWeight i h
    planeDivergence (variationBoundary g i h V u) p =
      (∑ j, part j H p * (volumeVariation g V p * raised g Prod.snd p j - M j 1)) +
        H p * planeDivergence (gradientVariation g V u) p +
        planeDivergence (radiusCoefficient g i h) p * u p +
        2 * h p * potentialSlope g i p * raised g u p 1 := by
  let H := scalarWeight i h
  have hW := gradientVariation_smoothAt_of_inverse hInv hV hu
  have hC := radiusCoefficient_smoothAt_of_inverse hInv hlt i hp hh
  have hH := scalarWeight_smoothAt i hp hh
  dsimp only
  unfold variationBoundary
  rw [divergence_mul (hH.differentiableAt (by simp)) (hu.differentiableAt (by simp))
    (fun j => (hW j).differentiableAt (by simp)) (fun j => (hC j).differentiableAt (by simp))]
  have hw : (∑ j, part j H p * gradientVariation g V u j p) =
      (∑ j, raised g H p j * part j u p) +
      ∑ j, part j H p * (volumeVariation g V p * raised g Prod.snd p j -
        ((g p)⁻¹ * V p * (g p)⁻¹) j 1) := by
    rw [← raised_pairing hg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold gradientVariation
    ring
  have hc : (∑ j, radiusCoefficient g i h j p * part j u p) =
      2 * h p * potentialSlope g i p * raised g u p 1 -
      ∑ j, raised g H p j * part j u p := by
    rw [← radius_pairing hg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [radiusCoefficient, H, sub_mul, mul_assoc]
  rw [hw, hc]
  dsimp only [H]
  ring

/-- The full pointwise formula, before discarding the divergence. -/
theorem potential_variation_at {g : Base} (hg : (g p).IsSymm) (hd : IsUnit (g p).det)
    (hInv : ContDiffAt ℝ ∞ (fun q => (g q)⁻¹) p) (hlt : F₂ g Prod.snd p < 1)
    (i : ModeIndex) (hp : 0 < p.2) (hh : ContDiffAt ℝ ∞ h p)
    (V : Base) (u : Radial) (ht : ∀ j : ℕ, ContDiff ℝ j V ∧ ContDiff ℝ j u)
    (hs : (V p).IsSymm) :
    HasDerivAt (fun t : ℝ => laplace (g + t • V) (Prod.snd + t • u) p)
        (planeDivergence (gradientVariation g V u) p -
          volumeVariation g V p * laplace g Prod.snd p) 0 →
      h p * deriv (fun t : ℝ => potential (fun _ => 1) i.type i.degree
        (g + t • V) (Prod.snd + t • u) p) 0 =
        contraction (jacobiMetric g i h p) (V p) + jacobiRadius g i h p * u p +
          planeDivergence (variationBoundary g i h V u) p := by
  intro hLap
  have hV := contDiff_infty.mpr fun j => (ht j).1
  have hu := contDiff_infty.mpr fun j => (ht j).2
  have hx := F₂_variation_at ((Matrix.isUnit_iff_isUnit_det _).mpr hd) hg V
    (hu.differentiable (by simp) p)
  have hr : HasDerivAt (fun t : ℝ => ((Prod.snd : Radial) + t • u) p) (u p) 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' (0:ℝ)).mul_const (u p)).const_add p.2
  have he := potential_chain i (h p) hx hr hLap
    (by simpa only [zero_smul, add_zero] using hlt)
    (by simpa only [zero_smul, add_zero] using hp.ne')
  simp only [zero_smul, add_zero] at he
  simp only [potential, one_mul]
  rw [he, jacobiMetric_contraction_at hg hd i h (V p) hs,
    boundary_terms hg hInv hlt i hp hh V u hV.contDiffAt hu.contDiffAt]
  simp only [jacobiRadius, potentialSlope, scalarWeight, volumeVariation]
  ring

theorem potential_variation (hb : step (fun r => (1-b r)/2) 3 5)
    (i : ModeIndex) (hp : 0 < p.2) (hh : ContDiffAt ℝ ∞ h p)
    (V : Base) (u : Radial) (ht : ∀ j : ℕ, ContDiff ℝ j V ∧ ContDiff ℝ j u)
    (hs : ∀ q, (V q).IsSymm) :
    let g := vacMetric 1 b
    HasDerivAt (fun t : ℝ => laplace (g + t • V) (Prod.snd + t • u) p)
        (planeDivergence (gradientVariation g V u) p -
          volumeVariation g V p * laplace g Prod.snd p) 0 →
      h p * deriv (fun t : ℝ => potential (fun _ => 1) i.type i.degree
        (g + t • V) (Prod.snd + t • u) p) 0 =
        contraction (jacobiMetric g i h p) (V p) + jacobiRadius g i h p * u p +
          planeDivergence (variationBoundary g i h V u) p :=
  potential_variation_at (vacMetric_symm p) (by rw [vacMetric_det_one_negative hb]; norm_num)
    (relative_inverse_smoothAt hb hp)
    (by rw [relative_radius_gradient hb]; exact sub_lt_self _ (div_pos (by norm_num) hp))
    i hp hh V u ht (hs p)

end QG.Scalar.Barriers
