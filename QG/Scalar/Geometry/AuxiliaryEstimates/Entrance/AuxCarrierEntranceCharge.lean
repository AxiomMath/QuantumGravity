import QG.Canonical.Slab
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxInitialCarrierExtension
import QG.Scalar.Geometry.Dirichlet.CompactHamiltonian
import QG.Scalar.Geometry.Dirichlet.PerturbHolder
import QG.Geometry.Hamiltonian.BulkTests

/-! Actual coordinate-sphere charge readouts on the harmonic carrier entrance. -/

noncomputable section
open Filter MeasureTheory Matrix QG.ScalarModel QG.Canonical QG.Geometry
open scoped Topology ENNReal Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

open QG.Scalar.Geometry.ADM QG.Geometry.SpatialSimilarity

private theorem momentumOfSecondForm {c : Constants} {h P : Mat3} (hh : h.PosDef) :
    let K := canonicalSecondForm c.gamma h P
    (Real.sqrt h.det / c.gamma) • (h⁻¹ * K * h⁻¹ - dot3 h⁻¹ K • h⁻¹) = P := by
  let B := h⁻¹
  let v := Real.sqrt h.det
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr hh.det_pos).ne'
  have hγ := (gamma_pos c).ne'
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hh.det_pos.ne'
  have hIB : h * B = 1 := Matrix.mul_nonsing_inv _ hu
  have htr : dot3 h P = (P * h).trace := by
    rw [dot3_trace, (isHermitian_iff_isSymm.mp hh.1).eq, Matrix.trace_mul_comm]
  have hhalf : (P * h - (dot3 h P / 2) • (1 : Mat3)).trace = -(dot3 h P / 2) := by
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul]
    rw [← htr]
    ring
  dsimp only
  rw [dot3_trace, (isHermitian_iff_isSymm.mp hh.1).inv.eq, canonicalSecondForm_mixed _ hh]
  change (v / c.gamma) • (((c.gamma / v) • (P * h - (dot3 h P / 2) • (1 : Mat3))) * B -
    ((((c.gamma / v) • (P * h - (dot3 h P / 2) • (1 : Mat3))).trace)) • B) = P
  rw [Matrix.trace_smul, hhalf, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_assoc P h B, hIB, Matrix.mul_one, smul_eq_mul, ← smul_smul (c.gamma / v),
    ← smul_sub, smul_smul, show v / c.gamma * (c.gamma / v) = 1 by field_simp, one_smul, neg_smul]
  abel

/-- The original harmonic first jet reads exactly the canonical spatial
metric and densitized momentum of the compact-critical entrance fields. -/
theorem CylinderInitialSlice.canonicalSlices {c : Constants} {a : Aux} {y : Amp} {Z : Development}
    (h : CylinderInitialSlice c a y Z) :
    Lab.sliceMetric Z (-1) = (Energy.data y).metric c (Energy.potentials a) ∧
    Lab.sliceMomentum c Z (-1) = (Energy.data y).momentum c (Energy.potentials a) := by
  have hg (x : Space3) : Z.1 (-1,x) = liftMetric c y a x := (h.develops x).1
  have hM (x : Space3) : spatialBlock (Z.1 (-1,x)) = spatialMetric c y a x := by
    rw [hg, liftMetric, Energy.spatialBlock_assemble]
  refine ⟨funext hM,?_⟩
  funext x
  let H := spatialBlock (Z.1 (-1,x))
  have hH : H.PosDef := by rw [show H = _ from hM x]; exact (h.margin x).2.1
  have hN (x : Space3) : 0 < lapseOf (Z.1 (-1,x)) := by
    rw [hg, liftMetric, Energy.lapseOf_assemble _ _ _ (h.margin x).2.1 (h.margin x).2.2.1]
    exact (h.margin x).2.2.1
  have hK : Kslice Z.1 (-1,x) = canonicalSecondForm c.gamma H (spatialMomentum c y a x) := by
    ext i j
    have ht := (h.develops x).2.2.2 i j
    simp only [Kslice, Matrix.of_apply, ht]
    change (2 * lapseOf (Z.1 (-1,x)) * _ + _ - _) / (2 * lapseOf (Z.1 (-1,x))) = _
    rw [add_sub_cancel_right, mul_assoc, mul_comm (lapseOf (Z.1 (-1,x))), ← mul_assoc]
    field_simp [(hN x).ne']
    rfl
  change densitized c Z.1 (-1,x) = _
  change (Real.sqrt H.det / c.gamma) •
    (H⁻¹ * Kslice Z.1 (-1,x) * H⁻¹ - dot3 H⁻¹ (Kslice Z.1 (-1,x)) • H⁻¹) = _
  rw [hK, momentumOfSecondForm hH, Energy.momentum_data]

private theorem entrance_position_partial_memLp {y : Amp} (hy : SmoothEnergy y) (i : Component) (k : Axis) :
    MemLp (partialD (position y i) k) 2 volume := by
  exact (positionDerivative_l2_xNorm_two [k] (by simp) (by simp) hy i).1

private theorem entrance_velocity_memLp {y : Amp} (hy : SmoothEnergy y) (i : Component) :
    MemLp (velocity y i) 2 volume := by
  exact (velocityDerivative_l2_xNorm_two [] (by decide) hy i).1

private theorem entrance_metric_partial_memLp {c : Constants} {a : Aux} {y : Amp} {Z : Development}
    (h : CylinderInitialSlice c a y Z) (i j k : Axis) :
    MemLp (entryD ((Energy.data y).metric c (Energy.potentials a)) k i j) 2 volume := by
  have hu := (h.regular _ (auxiliarySlot_mem a (false,none))).2.2.1 k
  have huD : Differentiable ℝ a.1.1 :=
    ((h.regular _ (auxiliarySlot_mem a (false,none))).1.differentiable (by decide))
  have hqD := (Energy.position_smooth h.smooth (tt i j)).differentiable (by decide)
  have he : entryD ((Energy.data y).metric c (Energy.potentials a)) k i j =
      (fun x => kr i j * partialD a.1.1 k x + c.kappa * partialD (position y (tt i j)) k x) := by
    funext x
    simp only [entryD, Energy.metric_data, spatialMetric, Matrix.of_apply, partialD]
    rw [fderiv_fun_add ((huD x).const_add 1 |>.mul_const _) ((hqD x).const_mul _),
      fderiv_mul_const ((huD x).const_add 1), fderiv_const_add, fderiv_const_mul (hqD x)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [he]
  exact (hu.const_mul _).add ((entrance_position_partial_memLp h.smooth (tt i j) k).const_mul _)

private theorem entrance_momentum_memLp {c : Constants} {a : Aux} {y : Amp} {Z : Development}
    (h : CylinderInitialSlice c a y Z) (i j : Axis) :
    MemLp (fun x => (Energy.data y).momentum c (Energy.potentials a) x i j) 2 volume := by
  have hY (k l : Axis) : MemLp (partialD (a.1.2 k) l) 2 volume :=
    (h.regular _ (auxiliarySlot_mem a (false,some k))).2.2.1 l
  have hv : MemLp (fun x => velocity y (tt i j) x / c.kappa) 2 volume := by
    simpa only [div_eq_mul_inv] using (entrance_velocity_memLp h.smooth (tt i j)).mul_const c.kappa⁻¹
  have hd : MemLp (fun x => ∑ k, partialD (a.1.2 k) k x) 2 volume :=
    memLp_finsetSum Finset.univ (fun k _ => hY k k)
  have hc : MemLp (fun x => (2 / 3 * kr i j) * ∑ k, partialD (a.1.2 k) k x) 2 volume :=
    hd.const_mul _
  simp only [Energy.momentum_data, spatialMomentum, Matrix.of_apply]
  change MemLp (fun x => velocity y (tt i j) x / c.kappa + partialD (a.1.2 i) j x +
    partialD (a.1.2 j) i x - (2 / 3 * kr i j) * ∑ k, partialD (a.1.2 k) k x) 2 volume
  exact ((hv.add (hY i j)).add (hY j i)).sub hc

private theorem CylinderInitialSlice.entrance_regular_constraints {c : Constants} {a : Aux} {y : Amp} {Z : Development}
    (h : CylinderInitialSlice c a y Z) :
    Energy.RegularPoint c y a ∧ (Energy.data y).AdmEquations c (Energy.potentials a) := by
  have hAux : ∀ f ∈ auxFields a, ContDiff ℝ 2 f := fun f hf => ((h.regular f hf).1).of_le (by decide)
  have hMargin (x : Space3) : (spatialMetric c y a x).PosDef ∧ 0 < 1 + a.2.1 x :=
    ⟨(h.margin x).2.1,(h.margin x).2.2.1⟩
  exact ⟨regularPoint_of_contDiff_two_fields h.smooth hAux hMargin,
    adm_equations_of_contDiff_two_critical h.smooth hAux hMargin h.finite h.critical⟩

/-- The momentum charge density obtained after the canonical constraint,
before multiplying by the outgoing translation sign. -/
def entranceTranslationDensity (c : Constants) (y : Amp) (a : Aux) (i : Axis) (x : Space3) : ℝ :=
  let z := Energy.data y
  let p := Energy.potentials a
  z.pi x * partialD z.phi i x + ∑ k, ∑ l, z.momentum c p x k l * entryD (z.metric c p) i k l x

theorem CylinderInitialSlice.translationDensity_integrable
    {c : Constants} {a : Aux} {y : Amp} {Z : Development} (h : CylinderInitialSlice c a y Z) (i : Axis) :
    Integrable (entranceTranslationDensity c y a i) := by
  exact ((spatial_holder_pair (entrance_velocity_memLp h.smooth sc)
    (entrance_position_partial_memLp h.smooth sc i)).1).add
      (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        (spatial_holder_pair (entrance_momentum_memLp h k l) (entrance_metric_partial_memLp h k l i)).1)

/-- All three actual translation sphere limits exist on the same original
entrance, with no end-asymptotic hypothesis. -/
theorem CylinderInitialSlice.translation_surface_limit
    {c : Constants} {a : Aux} {y : Amp} {Z : Development} (h : CylinderInitialSlice c a y Z) (i : Axis) :
    Tendsto (fun r => -2 * surfaceFlux (momentumVector (Lab.sliceMetric Z (-1))
        (Lab.sliceMomentum c Z (-1)) i) r) atTop
      (𝓝 (-(∫ x, entranceTranslationDensity c y a i x))) := by
  obtain ⟨hr,hc⟩ := h.entrance_regular_constraints
  rw [h.canonicalSlices.1,h.canonicalSlices.2]
  let z := Energy.data y
  let p := Energy.potentials a
  let V := momentumVector (z.metric c p) (z.momentum c p) i
  have hV : Current V := Energy.momentumVector_current (hr.metric.of_le (by decide)) hr.momentum i
  have hDiv : divergence V = fun x => entranceTranslationDensity c y a i x / 2 := by
    funext x
    have he := Energy.shift_eq c z p i 1 hr.metric (fun x => (hr.positive x).det_pos)
      hr.momentum hr.symmetric contDiff_const x
    rw [(hc x).2 i] at he
    have hOne (k : Axis) : partialD (1 : Function3) k x = 0 := by
      change fderiv ℝ (fun _ : Space3 => (1 : ℝ)) x (axis k) = 0
      simp
    simp only [Energy.shift, Pi.one_apply, one_mul, hOne, zero_mul,
      Finset.sum_const_zero, mul_zero, add_zero, zero_add] at he
    change entranceTranslationDensity c y a i x = 2 * divergence V x at he
    linarith only [he]
  have hInt : Integrable (divergence V) := by rw [hDiv]; exact (h.translationDensity_integrable i).div_const _
  have ht := (surface_limit hV hInt).const_mul (-2 : ℝ)
  rw [hDiv, integral_div, show (-2 : ℝ) * ((∫ x, entranceTranslationDensity c y a i x) / 2) =
    -(∫ x, entranceTranslationDensity c y a i x) by ring] at ht
  exact ht

/-- The unit-lapse constraint expresses the divergence of the actual
connection current as the canonical bulk density. -/
theorem CylinderInitialSlice.energy_flux_divergence
    {c : Constants} {a : Aux} {y : Amp} {Z : Development} (h : CylinderInitialSlice c a y Z) :
    divergence (Energy.flux ((Energy.data y).metric c (Energy.potentials a))) =
      fun x => c.gamma * Energy.bulk c (Energy.data y) (Energy.potentials a) x := by
  obtain ⟨hr,hc⟩ := h.entrance_regular_constraints
  let z := Energy.data y
  let p := Energy.potentials a
  let H := z.metric c p
  have hpos (x : Space3) : 0 < (H x).det := (hr.positive x).det_pos
  have hsym (x : Space3) : (H x).IsSymm := isHermitian_iff_isSymm.mp (hr.positive x).1
  funext x
  have he := Energy.lapse_eq c z p 1 hr.metric hsym hpos contDiff_const x
  rw [(hc x).1] at he
  have hOne (k : Axis) : partialD (1 : Function3) k x = 0 := by
    change fderiv ℝ (fun _ : Space3 => (1 : ℝ)) x (axis k) = 0
    simp
  simp only [Energy.lapse, Pi.one_apply, one_mul, hOne, zero_mul,
    Finset.sum_const_zero, zero_div, add_zero, zero_add] at he
  change Energy.bulk c z p x = divergence (Energy.flux H) x / c.gamma at he
  rw [eq_div_iff (gamma_pos c).ne'] at he
  rw [mul_comm, he]

/-- The scalar constraint gives the exact sphere mass when supplied the
vanishing excess connection flux on this same entrance. -/
theorem CylinderInitialSlice.energy_surface_limit_of_excess
    {c : Constants} {a : Aux} {y : Amp} {Z : Development} (h : CylinderInitialSlice c a y Z)
    (hEnd : Tendsto (surfaceFlux (excessFlux (Lab.sliceMetric Z (-1)))) atTop (𝓝 0)) :
    Tendsto (fun r => surfaceFlux (admVector (Lab.sliceMetric Z (-1))) r / c.gamma) atTop
      (𝓝 (∫ x, Energy.bulk c (Energy.data y) (Energy.potentials a) x)) := by
  obtain ⟨hr,_⟩ := h.entrance_regular_constraints
  rw [h.canonicalSlices.1] at hEnd ⊢
  let z := Energy.data y
  let p := Energy.potentials a
  let H := z.metric c p
  let F := Energy.flux H
  have hpos (x : Space3) : 0 < (H x).det := (hr.positive x).det_pos
  have hF : Current F := Energy.flux_current hr.metric hpos
  have hG : Current (excessFlux H) := excessFlux_current hr.metric hpos
  have hDiv : divergence F = _ := h.energy_flux_divergence
  have hInt : Integrable (divergence F) := by rw [hDiv]; exact h.finite.1.const_mul _
  have ht := ((surface_limit hF hInt).sub hEnd).div_const c.gamma
  rw [hDiv, integral_const_mul, sub_zero, mul_div_cancel_left₀ _ (gamma_pos c).ne'] at ht
  refine ht.congr fun r => ?_
  have he : F - excessFlux H = admVector H := by
    funext i x
    change F i x - (F i x - admVector H i x) = admVector H i x
    ring
  rw [← he, surfaceFlux_sub hF hG]

end QG.Scalar.Geometry.AuxiliaryPrice
