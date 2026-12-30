import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiData
import QG.Scalar.BlackHoles.Barriers.RadialWaves.JacobiLocalQuadratic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The scalar Laplacian in divergence form for a symmetric two-dimensional metric. -/

noncomputable section

open Filter Set QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Barriers

private theorem block2_inverse_hasDerivAt {M : ℝ → Block2} {D : Block2} {t : ℝ}
    (h : HasDerivAt M D t) (hd : IsUnit (M t)) :
    HasDerivAt (fun s => (M s)⁻¹) (-((M t)⁻¹ * D * (M t)⁻¹)) t := by
  obtain ⟨x, hx⟩ := hd
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℝ) x).comp_hasDerivAt_of_eq t h hx
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Matrix.coe_units_inv, hx] at hinv
  exact hinv.congr_of_eventuallyEq (Eventually.of_forall
    fun s => Matrix.nonsing_inv_eq_ringInverse _)

private theorem block2_det_hasDerivAt_raw {M : ℝ → Block2} {D : Block2} {t : ℝ}
    (h : HasDerivAt M D t) :
    HasDerivAt (fun s => (M s).det)
      (D 0 0 * M t 1 1 + M t 0 0 * D 1 1 - (D 0 1 * M t 1 0 + M t 0 1 * D 1 0)) t := by
  have hE (i j : Idx) : HasDerivAt (fun s => M s i j) (D i j) t := by
    have hE := (block2Entry i j).hasFDerivAt.comp_hasDerivAt t h
    change HasDerivAt ((block2Entry i j) ∘ M) (block2Entry i j D) t at hE
    rw [block2Entry_apply] at hE
    exact hE
  simp_rw [Matrix.det_fin_two]
  have hd := ((hE 0 0).mul (hE 1 1)).sub ((hE 0 1).mul (hE 1 0))
  exact hd

private theorem block2_det_smoothAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → Block2} {x : X} (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun q => (g q).det) x := by
  have hE (i j : Idx) : ContDiffAt ℝ ∞ (fun q => g q i j) x := contDiffAt_block2_iff.mp hg i j
  simp_rw [Matrix.det_fin_two]
  exact ((hE 0 0).mul (hE 1 1)).sub ((hE 0 1).mul (hE 1 0))

theorem block2_det_hasDerivAt {M : ℝ → Block2} {D : Block2} {t : ℝ}
    (h : HasDerivAt M D t) (hn : (M t).det ≠ 0) (hs : (M t).IsSymm) :
    HasDerivAt (fun s => (M s).det) ((M t).det * contraction (M t)⁻¹ D) t := by
  convert block2_det_hasDerivAt_raw h using 1
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  simp [contraction, Fin.sum_univ_two, Matrix.smul_apply, hs.apply 0 1]
  field_simp
  ring

theorem block2_density_hasDerivAt {M : ℝ → Block2} {D : Block2} {t : ℝ}
    (h : HasDerivAt M D t) (hn : (M t).det < 0) (hs : (M t).IsSymm) :
    HasDerivAt (fun s => Real.sqrt |(M s).det|)
      (Real.sqrt |(M t).det| * (contraction (M t)⁻¹ D / 2)) t := by
  have hD := block2_det_hasDerivAt h hn.ne hs
  have hL : ∀ᶠ s in 𝓝 t, (M s).det < 0 :=
    hD.continuousAt.eventually_lt continuousAt_const hn
  have hsqrt := (Real.hasDerivAt_sqrt (neg_ne_zero.mpr hn.ne)).scomp t hD.neg
  have hFn : (fun s => Real.sqrt |(M s).det|) =ᶠ[𝓝 t] (fun s => Real.sqrt (-(M s).det)) :=
    hL.mono fun s hs' => by simp only [abs_of_neg hs']
  have h' := hsqrt.congr_of_eventuallyEq hFn
  have hpos := Real.sqrt_pos_of_pos (neg_pos.mpr hn)
  have hsq := Real.sq_sqrt (neg_nonneg.mpr hn.le)
  convert h' using 1
  rw [abs_of_neg hn]
  change Real.sqrt (-(M t).det) * (contraction (M t)⁻¹ D / 2) =
    -((M t).det * contraction (M t)⁻¹ D) * (1 / (2 * Real.sqrt (-(M t).det)))
  field_simp
  linear_combination (contraction (M t)⁻¹ D) * hsq

theorem block2_density_smoothAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → Block2} {x : X} (h : ContDiffAt ℝ ∞ M x) (hn : (M x).det < 0) :
    ContDiffAt ℝ ∞ (fun q => Real.sqrt |(M q).det|) x := by
  have hD := block2_det_smoothAt h
  have hL : ∀ᶠ q in 𝓝 x, (M q).det < 0 :=
    hD.continuousAt.eventually_lt continuousAt_const hn
  have hsqrt := (Real.contDiffAt_sqrt (n := ∞) (neg_ne_zero.mpr hn.ne)).fun_comp x hD.neg
  exact hsqrt.congr_of_eventuallyEq (hL.mono fun q hq => by simp only [abs_of_neg hq])

def densitizedGradient (g : Base) (r : Radial) (j : Idx) (p : Plane) :=
  density g p * raised g r p j

private theorem plane_direction_hasDerivAt (p : Plane) (j : Idx) :
    HasDerivAt (fun s : ℝ => p + s • planeUnit j) (planeUnit j) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (planeUnit j)).const_add p
  rw [one_smul] at h
  exact h

private theorem part_eq_deriv_line {f : Radial} {p : Plane} (hf : DifferentiableAt ℝ f p) (j : Idx) :
    part j f p = deriv (fun s : ℝ => f (p + s • planeUnit j)) 0 := by
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (plane_direction_hasDerivAt p j) (by simp)).deriv.symm

private theorem block2_part {g : Base} {p : Plane} (hg : DifferentiableAt ℝ g p)
    (j a b : Idx) : part j (fun q => g q a b) p = fderiv ℝ g p (planeUnit j) a b := by
  have h := (block2Entry a b).hasFDerivAt.comp p hg.hasFDerivAt
  change fderiv ℝ ((block2Entry a b) ∘ g) p (planeUnit j) = _
  rw [h.fderiv]
  exact block2Entry_apply a b _

private theorem densitizedGradient_smoothAt {g : Base} {r : Radial} {p : Plane}
    (hg : ContDiffAt ℝ ∞ g p) (hr : ContDiffAt ℝ ∞ r p) (hd : (g p).det < 0) (j : Idx) :
    ContDiffAt ℝ ∞ (densitizedGradient g r j) p := by
  have hG : IsUnit (g p) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.ne)
  have hInv := contDiffAt_block2_iff.mp (block2_inverse_smoothAt hg hG)
  have hR (k : Idx) := relative_fderiv_smoothAt hr (planeUnit k)
  have hRaised : ContDiffAt ℝ ∞ (fun q => raised g r q j) p := by
    simp only [raised, Matrix.mulVec, dotProduct, part]
    exact ContDiffAt.sum (fun k _ => (hInv j k).mul (hR k))
  exact (block2_density_smoothAt hg hd).mul hRaised

private theorem densitizedGradient_part {g : Base} {r : Radial} {p : Plane}
    (hg : ContDiffAt ℝ ∞ g p) (hr : ContDiffAt ℝ ∞ r p)
    (hd : (g p).det < 0) (hs : (g p).IsSymm) (j : Idx) :
    let D := fderiv ℝ g p (planeUnit j)
    part j (densitizedGradient g r j) p =
      density g p * (contraction (g p)⁻¹ D / 2) * raised g r p j +
        density g p * ∑ k : Idx,
          (-((g p)⁻¹ * D * (g p)⁻¹) j k * part k r p +
            (g p)⁻¹ j k * part j (part k r) p) := by
  let D := fderiv ℝ g p (planeUnit j)
  let q : ℝ → Plane := fun s => p + s • planeUnit j
  have hq := plane_direction_hasDerivAt p j
  have hq₀ : q 0 = p := by simp [q]
  have hG : HasDerivAt (fun s => g (q s)) D 0 :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hq hq₀.symm
  have hU : IsUnit (g p) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.ne)
  have hInv := block2_inverse_hasDerivAt hG (by simpa only [hq₀] using hU)
  have hCoeff (k : Idx) : HasDerivAt (fun s => (g (q s))⁻¹ j k)
      (-((g p)⁻¹ * D * (g p)⁻¹) j k) 0 := by
    have hE := (block2Entry j k).hasFDerivAt.comp_hasDerivAt 0 hInv
    change HasDerivAt (block2Entry j k ∘ (fun s => (g (q s))⁻¹))
      (block2Entry j k (-((g (q 0))⁻¹ * D * (g (q 0))⁻¹))) 0 at hE
    rw [map_neg, block2Entry_apply, hq₀] at hE
    exact hE
  have hRad (k : Idx) :
      HasDerivAt (fun s => part k r (q s)) (part j (part k r) p) 0 :=
    ((relative_fderiv_smoothAt hr (planeUnit k)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hq hq₀.symm
  have hRaised : HasDerivAt (fun s => raised g r (q s) j)
      (∑ k : Idx, (-((g p)⁻¹ * D * (g p)⁻¹) j k * part k r p +
        (g p)⁻¹ j k * part j (part k r) p)) 0 := by
    have hsum := HasDerivAt.sum (fun k (_ : k ∈ Finset.univ) => (hCoeff k).mul (hRad k))
    have hEq : (fun s => raised g r (q s) j) =
        ∑ k : Idx, (fun s => (g (q s))⁻¹ j k) * (fun s => part k r (q s)) := by
      funext s
      simp [raised, Matrix.mulVec, dotProduct, Finset.sum_apply]
    rw [hEq]
    simpa only [hq₀] using hsum
  have hDens : HasDerivAt (fun s => density g (q s))
      (density g p * (contraction (g p)⁻¹ D / 2)) 0 := by
    simpa only [density, hq₀] using
      block2_density_hasDerivAt hG (by simpa only [hq₀] using hd) (by simpa only [hq₀] using hs)
  change part j (densitizedGradient g r j) p = _
  rw [part_eq_deriv_line ((densitizedGradient_smoothAt hg hr hd j).differentiableAt (by simp))]
  have hEq := (hDens.mul hRaised).deriv
  rw [hq₀] at hEq
  exact hEq

/-- Two-dimensional divergence form of the scalar Laplacian for a symmetric metric
of negative determinant. -/
theorem laplace_density_divergence {g : Base} {r : Radial} {p : Plane}
    (hg : ContDiffAt ℝ ∞ g p) (hr : ContDiffAt ℝ ∞ r p)
    (hd : (g p).det < 0) (hs : ∀ q, (g q).IsSymm) :
    density g p * laplace g r p = planeDivergence (densitizedGradient g r) p := by
  have hg' := hg.differentiableAt (by simp)
  have hInvSym : (g p)⁻¹ 1 0 = (g p)⁻¹ 0 1 := (hs p).inv.apply 0 1
  have hDpart (j a b : Idx) :
      part j (fun q => g q a b) p = fderiv ℝ g p (planeUnit j) a b := block2_part hg' j a b
  have hDSym (j : Idx) :
      fderiv ℝ g p (planeUnit j) 1 0 = fderiv ℝ g p (planeUnit j) 0 1 := by
    rw [← hDpart, ← hDpart]
    exact congrArg (fun f => part j f p) (funext fun q => (hs q).apply 0 1)
  unfold planeDivergence
  simp_rw [densitizedGradient_part hg hr hd (hs p)]
  simp only [laplace, contraction, Hess, Γ₂, Matrix.of_apply, raised, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.mul_apply, hDpart, hDSym, hInvSym]
  ring

end QG.Scalar.Barriers
