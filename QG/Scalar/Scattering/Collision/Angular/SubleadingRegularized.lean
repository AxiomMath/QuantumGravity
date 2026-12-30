import QG.Scalar.Scattering.Collision.Angular.SubleadingFeynman
import QG.Scalar.Scattering.Collision.Angular.SubleadingPolar
import QG.Scalar.Scattering.Collision.Angular.SubleadingPolarPolynomial
import QG.Scalar.Scattering.Collision.Angular.SubleadingPole

/-! Exact decomposition of the regularized scalar square. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Interval

namespace QG.Scalar.Scattering

open ScalarModel

/-- The scalar angular kernel with the two endpoint poles regularized. -/
def subleadingRegularized (ε r : ℝ) : ℝ :=
  (r+ε)⁻¹ + (1-r+ε)⁻¹ + (r*(1-r)-2)

private local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private def antipode : C(Angle, Angle) :=
  ⟨angleIsometry (LinearIsometryEquiv.neg ℝ),
    ((LinearIsometryEquiv.neg ℝ (E := Space3)).continuous.comp
      continuous_subtype_val).subtype_mk _⟩

private theorem antipode_val (a : Angle) : (antipode a).val = -a.val := rfl

private theorem antipode_antipode (a : Angle) : antipode (antipode a) = a :=
  Subtype.ext (by rw [antipode_val, antipode_val, neg_neg])

private def polarPole (ε z : ℝ) : ℝ := ((1-z)/2+ε)⁻¹

private def axisPole (ε : ℝ) (hε : 0 < ε) (a : Angle) : C(Angle, ℝ) where
  toFun l := polarPole ε ⟪a.val,l.val⟫_ℝ
  continuous_toFun := by
    unfold polarPole
    apply Continuous.inv₀ (by fun_prop)
    intro l
    have hn (k : Angle) : ‖k.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using k.property
    have hdot : ⟪a.val,l.val⟫_ℝ ≤ 1 := by
      simpa only [hn, mul_one] using real_inner_le_norm a.val l.val
    exact (show 0 < (1-⟪a.val,l.val⟫_ℝ)/2+ε by linarith).ne'

private def axisPolynomial (a : Angle) : C(Angle, ℝ) where
  toFun l := subleadingPolynomial ⟪a.val,l.val⟫_ℝ
  continuous_toFun := by unfold subleadingPolynomial; fun_prop

private theorem axisPole_antipode {ε : ℝ} (hε : 0 < ε) (a : Angle) :
    (axisPole ε hε a).comp antipode = axisPole ε hε (antipode a) := by
  ext l
  change polarPole ε ⟪a.val,(antipode l).val⟫_ℝ = polarPole ε ⟪(antipode a).val,l.val⟫_ℝ
  rw [antipode_val, antipode_val, inner_neg_left, inner_neg_right]

private theorem axisPolynomial_antipode (a : Angle) :
    (axisPolynomial a).comp antipode = axisPolynomial a := by
  ext l
  change subleadingPolynomial ⟪a.val,(antipode l).val⟫_ℝ = subleadingPolynomial ⟪a.val,l.val⟫_ℝ
  rw [antipode_val, inner_neg_right]
  simp only [subleadingPolynomial, neg_sq]

private def normalizedProduct (f g : C(Angle, ℝ)) : ℝ :=
  8 * Real.pi * (∫ l, f l * g l ∂phaseTwo)

private theorem normalizedProduct_comm (f g : C(Angle, ℝ)) :
    normalizedProduct f g = normalizedProduct g f := by
  unfold normalizedProduct
  simp_rw [mul_comm (f _) (g _)]

private theorem normalizedProduct_add_left (f g h : C(Angle, ℝ)) :
    normalizedProduct (f + g) h = normalizedProduct f h + normalizedProduct g h := by
  have hf := (f.continuous.mul h.continuous).integrable_of_hasCompactSupport (μ := phaseTwo)
    (HasCompactSupport.of_compactSpace _)
  have hg := (g.continuous.mul h.continuous).integrable_of_hasCompactSupport (μ := phaseTwo)
    (HasCompactSupport.of_compactSpace _)
  simp only [normalizedProduct, ContinuousMap.add_apply, add_mul]
  exact (congrArg (fun x : ℝ => 8*Real.pi*x) (integral_add hf hg)).trans (mul_add _ _ _)

private theorem normalizedProduct_add_right (f g h : C(Angle, ℝ)) :
    normalizedProduct f (g + h) = normalizedProduct f g + normalizedProduct f h := by
  rw [normalizedProduct_comm f (g + h), normalizedProduct_add_left,
    normalizedProduct_comm g f, normalizedProduct_comm h f]

private theorem normalizedProduct_antipode (f g : C(Angle, ℝ)) :
    normalizedProduct (f.comp antipode) (g.comp antipode) = normalizedProduct f g := by
  have hpres := angleIsometry_measurePreserving (LinearIsometryEquiv.neg ℝ (E := Space3))
  have hm := integral_map (μ := phaseTwo) hpres.measurable.aemeasurable
    (f := fun l => f l * g l) (f.continuous.mul g.continuous).measurable.aestronglyMeasurable
  rw [hpres.map_eq] at hm
  exact congrArg (fun x : ℝ => 8 * Real.pi * x) hm.symm

private theorem normalizedProduct_bound (f g : C(Angle, ℝ)) :
    ∃ C : ℝ, ∀ l : Angle, |f l * g l| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (univ : Set Angle)).exists_bound_of_continuousOn
    (f.continuous.mul g.continuous).continuousOn
  exact ⟨C, fun l => by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hC l (mem_univ l)⟩

private theorem normalizedProduct_poles (a b : Angle) {ε : ℝ} (hε : 0 < ε) :
    normalizedProduct (axisPole ε hε a) (axisPole ε hε b) =
      subleadingPole ε ((1-⟪a.val,b.val⟫_ℝ)/2) := by
  simpa only [normalizedProduct, axisPole, polarPole, ContinuousMap.coe_mk,
    subleadingPole, mul_inv] using subleadingFeynman a b hε

private theorem normalizedProduct_polynomial (a b : Angle)
    (hr : (1-⟪a.val,b.val⟫_ℝ)/2 ∈ Ioo (0 : ℝ) 1) :
    let r := (1-⟪a.val,b.val⟫_ℝ)/2
    normalizedProduct (axisPolynomial a) (axisPolynomial b) = (101-r*(1-r))/30 := by
  intro r
  obtain ⟨C, hC⟩ := normalizedProduct_bound (axisPolynomial a) (axisPolynomial b)
  have hPolar := subleadingPolar a b (fun z w => subleadingPolynomial z * subleadingPolynomial w)
    (by unfold Function.uncurry subleadingPolynomial; fun_prop) hC
  have hSquare := subleadingPolarPolynomial_square (show r ∈ Ioo (0 : ℝ) 1 from hr)
  dsimp only at hSquare
  have hX : 1-2*r = ⟪a.val,b.val⟫_ℝ := by dsimp only [r]; ring
  rw [hX] at hSquare
  exact hPolar.trans hSquare

private theorem normalizedProduct_mixed (a b : Angle) {ε : ℝ} (hε : 0 < ε)
    (hr : (1-⟪a.val,b.val⟫_ℝ)/2 ∈ Ioo (0 : ℝ) 1) :
    let r := (1-⟪a.val,b.val⟫_ℝ)/2
    let d := r*(1-r)
    let L := Real.log ((1+ε)/ε)
    normalizedProduct (axisPole ε hε a) (axisPolynomial b) =
      (d-2)*L + (1-6*d)*(1/2+ε-ε*(1+ε)*L) := by
  intro r d L
  obtain ⟨C, hC⟩ := normalizedProduct_bound (axisPole ε hε a) (axisPolynomial b)
  have hPolar := subleadingPolar a b (fun z w => polarPole ε z * subleadingPolynomial w)
    (by unfold Function.uncurry polarPole subleadingPolynomial; fun_prop) hC
  have hMixed := subleadingPolarPolynomial_pole (show r ∈ Ioo (0 : ℝ) 1 from hr) hε
  dsimp only at hMixed
  have hX : 1-2*r = ⟪a.val,b.val⟫_ℝ := by dsimp only [r]; ring
  rw [← hX] at hPolar
  have hp : subleadingPolynomial (1-2*r) = d-2 := by
    dsimp only [subleadingPolynomial, d]
    ring
  rw [hp] at hMixed
  exact hPolar.trans hMixed

private theorem axisRegularized_eq (ε : ℝ) (hε : 0 < ε) (a l : Angle) :
    subleadingRegularized ε ((1-⟪a.val,l.val⟫_ℝ)/2) =
      ((axisPole ε hε a + axisPole ε hε (antipode a)) + axisPolynomial a) l := by
  change _ = polarPole ε ⟪a.val,l.val⟫_ℝ + polarPole ε ⟪(antipode a).val,l.val⟫_ℝ +
    subleadingPolynomial ⟪a.val,l.val⟫_ℝ
  rw [antipode_val, inner_neg_left]
  unfold subleadingRegularized polarPole subleadingPolynomial
  have hOpp : 1-(1-⟪a.val,l.val⟫_ℝ)/2 = (1-(-⟪a.val,l.val⟫_ℝ))/2 := by ring
  rw [hOpp]
  ring

/-- The normalized square of the regularized scalar kernel at two axes,
with all finite-regulator terms retained. -/
theorem subleadingRegularized_square (a b : Angle) {ε : ℝ} (hε : 0 < ε)
    (hr : (1-⟪a.val,b.val⟫_ℝ)/2 ∈ Ioo (0 : ℝ) 1) :
    let r := (1-⟪a.val,b.val⟫_ℝ)/2
    let d := r*(1-r)
    let L := Real.log ((1+ε)/ε)
    let F (u l : Angle) := subleadingRegularized ε ((1-⟪u.val,l.val⟫_ℝ)/2)
    8*Real.pi*(∫ l, F a l * F b l ∂phaseTwo) =
      2*subleadingPole ε r + 2*subleadingPole ε (1-r) +
        4*((d-2)*L + (1-6*d)*(1/2+ε-ε*(1+ε)*L)) + (101-d)/30 := by
  intro r d L F
  let p := axisPole ε hε
  let q := axisPolynomial
  let M := (d-2)*L + (1-6*d)*(1/2+ε-ε*(1+ε)*L)
  have hPoles : normalizedProduct (p a) (p b) = subleadingPole ε r :=
    normalizedProduct_poles a b hε
  have hOpp : (1-⟪a.val,(antipode b).val⟫_ℝ)/2 = 1-r := by
    rw [antipode_val, inner_neg_right]
    dsimp only [r]
    ring
  have hCross : normalizedProduct (p a) (p (antipode b)) = subleadingPole ε (1-r) := by
    rw [normalizedProduct_poles, hOpp]
  have hCross' : normalizedProduct (p (antipode a)) (p b) = subleadingPole ε (1-r) := by
    have h := normalizedProduct_antipode (p a) (p (antipode b))
    rw [show p = axisPole ε hε from rfl, axisPole_antipode, axisPole_antipode,
      antipode_antipode] at h
    exact h.trans hCross
  have hBoth : normalizedProduct (p (antipode a)) (p (antipode b)) = subleadingPole ε r := by
    have h := normalizedProduct_antipode (p a) (p b)
    rw [show p = axisPole ε hε from rfl, axisPole_antipode, axisPole_antipode] at h
    exact h.trans hPoles
  have hMixed : normalizedProduct (p a) (q b) = M := normalizedProduct_mixed a b hε hr
  have hMixed' : normalizedProduct (p b) (q a) = M := by
    have h := normalizedProduct_mixed b a hε
      (by simpa only [real_inner_comm b.val a.val] using hr)
    dsimp only at h
    rw [real_inner_comm a.val b.val] at h
    exact h
  have hMixedOpp (u v : Angle) :
      normalizedProduct (p (antipode u)) (q v) = normalizedProduct (p u) (q v) := by
    simpa only [p, q, axisPole_antipode, axisPolynomial_antipode] using
      normalizedProduct_antipode (p u) (q v)
  have hSquare : normalizedProduct (q a) (q b) = (101-d)/30 :=
    normalizedProduct_polynomial a b hr
  change 8*Real.pi*(∫ l, subleadingRegularized ε ((1-⟪a.val,l.val⟫_ℝ)/2) *
    subleadingRegularized ε ((1-⟪b.val,l.val⟫_ℝ)/2) ∂phaseTwo) = _
  simp_rw [axisRegularized_eq ε hε]
  change normalizedProduct (p a + p (antipode a) + q a) (p b + p (antipode b) + q b) = _
  simp only [normalizedProduct_add_left, normalizedProduct_add_right, hPoles, hCross, hCross',
    hBoth, hMixedOpp, hMixed, hSquare, normalizedProduct_comm (q a) (p b),
    normalizedProduct_comm (q a) (p (antipode b)), hMixed']
  change _ = 2*subleadingPole ε r + 2*subleadingPole ε (1-r) + 4*M + (101-d)/30
  ring

end QG.Scalar.Scattering
