import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonScale
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The radial part of the ordered polygon change of variables in Volume V. The orientation
density and the shape measure are supplied. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.PolygonView

namespace QG.Scalar.Microscopic.PhysicalPolygonRadialJacobian

/-- The nonradial density after changing from the first-leg radius
to scale. The perimeter is computed in the raw gauge. -/
def normalizedDensity (L raw : ℝ) : ℝ := raw * L ^ (-45 : ℤ)

private theorem normalizedDensity_measurable {X : Type*} [MeasurableSpace X]
    {L raw : X → ℝ} (hL : Measurable L) (hraw : Measurable raw) :
    Measurable (fun x => normalizedDensity (L x) (raw x)) := by
  unfold normalizedDensity
  have hpow : Measurable (fun x => L x ^ (-45 : ℤ)) := by
    simp only [zpow_neg]
    exact (hL.pow_const 45).inv
  exact hraw.mul hpow

private theorem linear_image_positive {L : ℝ} (hL : 0 < L) :
    (fun t : ℝ => L * t) '' Ioi 0 = Ioi 0 := by
  ext ρ
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact mul_pos hL ht
  · intro hρ
    exact ⟨ρ / L, div_pos hρ hL, mul_div_cancel₀ _ hL.ne'⟩

private theorem normalized_weight {L : ℝ} (hL : 0 < L) (raw t : ℝ) :
    L * (normalizedDensity L raw * (L * t) ^ (44 : ℕ)) = raw * t ^ (44 : ℕ) := by
  unfold normalizedDensity
  rw [zpow_neg]
  change L * (raw * (L ^ (45 : ℕ))⁻¹ * (L * t) ^ (44 : ℕ)) = raw * t ^ (44 : ℕ)
  rw [mul_pow]
  rw [show (45 : ℕ) = 44 + 1 by decide, pow_succ]
  have hp : L ^ (44 : ℕ) ≠ 0 := pow_ne_zero _ hL.ne'
  field_simp [hp, hL.ne']

/-- The radial substitution on a single raw shape fiber. The exact
power 44 gives a factor `L ^ (-45)` in the density. -/
theorem lintegral_radius_to_scale {L : ℝ} (hL : 0 < L) (raw : ℝ) (u : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (raw * t ^ (44 : ℕ)) * u (L * t)) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (normalizedDensity L raw * ρ ^ (44 : ℕ)) * u ρ := by
  let v (ρ : ℝ) := ENNReal.ofReal (normalizedDensity L raw * ρ ^ (44 : ℕ)) * u ρ
  have hderiv (t : ℝ) : HasDerivAt (fun x : ℝ => L * x) L t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul L
  have hmono : Monotone (fun x : ℝ => L * x) := fun _ _ h => mul_le_mul_of_nonneg_left h hL.le
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal L * v (L * t) := by
      refine lintegral_congr fun t => ?_
      dsimp [v]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hL.le, normalized_weight hL]
    _ = ∫⁻ ρ in (fun t : ℝ => L * t) '' Ioi 0, v ρ :=
      (lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
        (fun t _ => (hderiv t).hasDerivWithinAt) (hmono.monotoneOn _) v).symm
    _ = _ := by rw [linear_image_positive hL]

private theorem lintegral_withDensity_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {w u : X → ℝ≥0∞} (hw : Measurable w) (hu : Measurable u) :
    (∫⁻ z, u z ∂μ.withDensity w) = ∫⁻ z, w z * u z ∂μ :=
  lintegral_withDensity_eq_lintegral_mul μ hw hu

/-- The push-forward on a single raw shape fiber. -/
theorem map_radius_to_scale {L : ℝ} (hL : 0 < L) (raw : ℝ) :
    Measure.map (fun t : ℝ => L * t)
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t => ENNReal.ofReal (raw * t ^ (44 : ℕ))) =
        (volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun ρ => ENNReal.ofReal (normalizedDensity L raw * ρ ^ (44 : ℕ))) := by
  refine Measure.ext_of_lintegral _ fun u hu => ?_
  have hf : Measurable (fun t : ℝ => L * t) := measurable_const.mul measurable_id
  rw [lintegral_map hu hf,
    lintegral_withDensity_apply _ (u := fun t => u (L * t)) (by fun_prop) (hu.comp hf),
    lintegral_withDensity_apply _ (by fun_prop) hu]
  exact lintegral_radius_to_scale hL raw u

/-- Keep the base coordinate fixed and normalize each first-leg radius
by its own perimeter. -/
def radiusScale {X : Type*} (L : X → ℝ) (z : X × ℝ) : X × ℝ :=
  (z.1, L z.1 * z.2)

theorem radiusScale_measurable {X : Type*} [MeasurableSpace X] {L : X → ℝ}
    (hL : Measurable L) : Measurable (radiusScale L) :=
  measurable_fst.prodMk ((hL.comp measurable_fst).mul measurable_snd)

/-- The product push-forward changes only the radial variable. In
particular the base measure and its raw orientation density can be
chosen independently of the positive measurable perimeter. -/
theorem map_product_radius_to_scale {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {L raw : X → ℝ} (hL : Measurable L) (hpos : ∀ x, 0 < L x) (hraw : Measurable raw) :
    Measure.map (radiusScale L)
      ((μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
        (fun z => ENNReal.ofReal (raw z.1 * z.2 ^ (44 : ℕ)))) =
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
        (fun z => ENNReal.ofReal (normalizedDensity (L z.1) (raw z.1) * z.2 ^ (44 : ℕ))) := by
  let A (z : X × ℝ) := ENNReal.ofReal (raw z.1 * z.2 ^ (44 : ℕ))
  let B (z : X × ℝ) := ENNReal.ofReal (normalizedDensity (L z.1) (raw z.1) * z.2 ^ (44 : ℕ))
  have hA : Measurable A := ENNReal.measurable_ofReal.comp
    ((hraw.comp measurable_fst).mul (measurable_snd.pow_const 44))
  have hB : Measurable B := ENNReal.measurable_ofReal.comp
    (((normalizedDensity_measurable hL hraw).comp measurable_fst).mul (measurable_snd.pow_const 44))
  have hf := radiusScale_measurable hL
  refine Measure.ext_of_lintegral _ fun u hu => ?_
  change (∫⁻ z, u z ∂Measure.map (radiusScale L)
    ((μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity A)) =
      ∫⁻ z, u z ∂(μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity B
  rw [lintegral_map hu hf,
    lintegral_withDensity_apply _ (u := fun z => u (radiusScale L z)) hA (hu.comp hf),
    lintegral_withDensity_apply _ hB hu,
    lintegral_prod (fun z => A z * u (radiusScale L z)) (hA.mul (hu.comp hf)).aemeasurable,
    lintegral_prod (fun z => B z * u z) (hB.mul hu).aemeasurable]
  refine lintegral_congr fun x => ?_
  exact lintegral_radius_to_scale (hpos x) (raw x) (fun ρ => u (x, ρ))

/-- Restrict the product normalization to any measurable target
selection by pulling that selection back to the raw rows. -/
theorem map_product_radius_to_scale_restrict {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {L raw : X → ℝ} (hL : Measurable L) (hpos : ∀ x, 0 < L x) (hraw : Measurable raw)
    {D : Set (X × ℝ)} (hD : MeasurableSet D) :
    Measure.map (radiusScale L)
      (((μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
        (fun z => ENNReal.ofReal (raw z.1 * z.2 ^ (44 : ℕ)))).restrict (radiusScale L ⁻¹' D)) =
      ((μ.prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
        (fun z => ENNReal.ofReal (normalizedDensity (L z.1) (raw z.1) * z.2 ^ (44 : ℕ)))).restrict D := by
  rw [← Measure.restrict_map (radiusScale_measurable hL) hD,
    map_product_radius_to_scale μ hL hpos hraw]

/-- A monotone radial variable change with an exact inverse derivative.
The inverse is used only on the measurable image of the source set. -/
theorem map_weighted_monotone {S : Set ℝ} {f df inv : ℝ → ℝ}
    (hS : MeasurableSet S) (hf : Measurable f) (hmono : MonotoneOn f S)
    (hd : ∀ t ∈ S, HasDerivWithinAt f (df t) S t) (hpos : ∀ t ∈ S, 0 < df t)
    (hinv : LeftInvOn inv f S) (w : ℝ → ℝ) :
    Measure.map f ((volume.restrict S).withDensity fun t => ENNReal.ofReal (w t)) =
      (volume.restrict (f '' S)).withDensity
        (fun ζ => ENNReal.ofReal (w (inv ζ) / df (inv ζ))) := by
  ext T hT
  rw [Measure.map_apply hf hT, withDensity_apply _ (hf hT), withDensity_apply _ hT,
    ← lintegral_indicator (hf hT), ← lintegral_indicator hT,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hS hd hmono]
  refine setLIntegral_congr_fun hS fun t ht => ?_
  by_cases h : f t ∈ T
  · have h' : t ∈ f ⁻¹' T := h
    rw [indicator_of_mem h', indicator_of_mem h, hinv ht, ← ENNReal.ofReal_mul (hpos t ht).le]
    congr 1
    exact (mul_div_cancel₀ (w t) (hpos t ht).ne').symm
  · have h' : t ∉ f ⁻¹' T := h
    rw [indicator_of_notMem h', indicator_of_notMem h, mul_zero]

/-- Replace only the measured energy in the row. -/
def rowAtEnergy (a : Row) (ζ : ℝ) : Row :=
  (a.frame, a.momentum, ζ, a.shape, a.scalar)

/-- The physical output energy includes the scalar energy. -/
def rowEnergy (y : IdleLaw.Order) (a : Row) (ρ : ℝ) : ℝ := height y a ρ + ‖a.scalar‖

theorem height_rowAtEnergy (y : IdleLaw.Order) (a : Row) (ζ ρ : ℝ) :
    height y (rowAtEnergy a ζ) ρ = height y a ρ := rfl

theorem height_rowAtEnergy_fun (y : IdleLaw.Order) (a : Row) (ζ : ℝ) :
    height y (rowAtEnergy a ζ) = height y a := rfl

/-- The inverse scale at the solved physical energy. -/
def solvedScale (y : IdleLaw.Order) (a : Row) (ζ : ℝ) : ℝ :=
  PhysicalPolygonScale.scale y (rowAtEnergy a ζ)

private theorem rowEnergy_continuous (y : IdleLaw.Order) (a : Row) : Continuous (rowEnergy y a) := by
  unfold rowEnergy height
  refine (continuous_finsetSum _ fun j _ => ?_).add continuous_const
  unfold legs
  exact (continuous_const.add (continuous_id.smul continuous_const)).norm

private theorem rowEnergy_monotoneOn {S : Set ℝ} {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (h : PhysicalPolygonScale.Margins y a m gap)
    (hlarge : S ⊆ Ici (PhysicalPolygonScale.energy a / 2)) :
    MonotoneOn (rowEnergy y a) S := by
  intro t ht u hu htu
  exact add_le_add_left
    ((PhysicalPolygonScale.height_strictMonoOn h).monotoneOn (hlarge ht) (hlarge hu) htu) _

theorem rowEnergy_image_measurable {S : Set ℝ} {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (hS : MeasurableSet S) (h : PhysicalPolygonScale.Margins y a m gap)
    (hlarge : S ⊆ Ici (PhysicalPolygonScale.energy a / 2)) :
    MeasurableSet (rowEnergy y a '' S) :=
  hS.image_of_monotoneOn (rowEnergy_monotoneOn h hlarge)

theorem solvedScale_continuousOn {T : Set ℝ} {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (hrows : ∀ ζ ∈ T, PhysicalPolygonScale.Margins y (rowAtEnergy a ζ) m gap) :
    ContinuousOn (solvedScale y a) T := by
  have hrow : Continuous (rowAtEnergy a) := by
    unfold rowAtEnergy
    fun_prop
  have hc : ContinuousOn (fun b => PhysicalPolygonScale.scale y b) (rowAtEnergy a '' T) := by
    apply PhysicalPolygonScale.scale_continuousOn (poly := fun _ => y) continuousOn_const
    rintro b ⟨ζ, hζ, rfl⟩
    exact hrows ζ hζ
  exact hc.comp hrow.continuousOn (mapsTo_image _ _)

/-- The density on the energy image is measurable in its subtype,
under the same row hypotheses as the inverse-scale choice. -/
theorem rowEnergy_density_measurable {T : Set ℝ} {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (hrows : ∀ ζ ∈ T, PhysicalPolygonScale.Margins y (rowAtEnergy a ζ) m gap) (density : ℝ) :
    Measurable (fun ζ : T => ENNReal.ofReal (density * solvedScale y a ζ ^ (44 : ℕ) /
      deriv (height y (rowAtEnergy a ζ)) (solvedScale y a ζ))) := by
  have hc : Continuous (fun ζ : T => solvedScale y a ζ) :=
    continuousOn_iff_continuous_domRestrict.mp (solvedScale_continuousOn hrows)
  simp only [height_rowAtEnergy_fun]
  exact ENNReal.measurable_ofReal.comp
    ((measurable_const.mul (hc.measurable.pow_const 44)).div
      ((measurable_deriv (height y a)).comp hc.measurable))

/-- On the positive scale range the height derivative is the
physical energy derivative. The reciprocal is evaluated at the
unique positive scale of the row with measured energy `ζ`. -/
theorem map_scale_to_rowEnergy {S : Set ℝ} {y : IdleLaw.Order} {a : Row} {m gap : ℝ}
    (hS : MeasurableSet S) (h : PhysicalPolygonScale.Margins y a m gap)
    (hlarge : S ⊆ Ici (PhysicalPolygonScale.energy a / 2))
    (hrows : ∀ t ∈ S, PhysicalPolygonScale.Margins y (rowAtEnergy a (rowEnergy y a t)) m gap)
    (density : ℝ) :
    Measure.map (rowEnergy y a) ((volume.restrict S).withDensity
      (fun ρ => ENNReal.ofReal (density * ρ ^ (44 : ℕ)))) =
      (volume.restrict (rowEnergy y a '' S)).withDensity
        (fun ζ => ENNReal.ofReal (density * solvedScale y a ζ ^ (44 : ℕ) /
          deriv (height y (rowAtEnergy a ζ)) (solvedScale y a ζ))) := by
  have hd (t : ℝ) (ht : t ∈ S) :
      HasDerivWithinAt (rowEnergy y a) (deriv (height y a) t) S t := by
    have hh := PhysicalPolygonScale.height_derivative h (hlarge ht)
    exact ((hh.congr_deriv hh.deriv.symm).add_const _).hasDerivWithinAt
  have hpositive (t : ℝ) (ht : t ∈ S) : 0 < deriv (height y a) t :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (PhysicalPolygonScale.height_deriv_lower h (hlarge ht))
  have hinv : LeftInvOn (solvedScale y a) (rowEnergy y a) S := by
    intro t ht
    apply PhysicalPolygonScale.scale_eq_of_height (hrows t ht)
      ((half_pos h.energyPos).trans_le (hlarge ht))
    change height y a t = height y a t + ‖a.scalar‖ - ‖a.scalar‖
    exact (add_sub_cancel_right _ _).symm
  simpa only [height_rowAtEnergy_fun] using map_weighted_monotone hS (rowEnergy_continuous y a).measurable
    (rowEnergy_monotoneOn h hlarge) hd hpositive hinv (fun t => density * t ^ (44 : ℕ))


/-- The exact endpoint image on a closed interval in the positive
monotone scale range. -/
theorem rowEnergy_image_Icc {y : IdleLaw.Order} {a : Row} {m gap lo hi : ℝ}
    (h : PhysicalPolygonScale.Margins y a m gap) (hlo : PhysicalPolygonScale.energy a / 2 ≤ lo)
    (hI : lo ≤ hi) :
    rowEnergy y a '' Icc lo hi = Icc (rowEnergy y a lo) (rowEnergy y a hi) := by
  exact (rowEnergy_continuous y a).continuousOn.image_Icc_of_monotoneOn hI
    (rowEnergy_monotoneOn h (fun _ ht => hlo.trans ht.1))

/-- The composed push-forward from a raw-radius fiber to row energy.
The raw radial range is the pullback of the chosen scale domain. -/
theorem map_raw_radius_to_rowEnergy {S : Set ℝ} {y : IdleLaw.Order} {a : Row} {m gap L : ℝ}
    (hL : 0 < L) (hS : MeasurableSet S) (h : PhysicalPolygonScale.Margins y a m gap)
    (hlarge : S ⊆ Ici (PhysicalPolygonScale.energy a / 2))
    (hrows : ∀ t ∈ S, PhysicalPolygonScale.Margins y (rowAtEnergy a (rowEnergy y a t)) m gap)
    (raw : ℝ) :
    Measure.map (fun t : ℝ => rowEnergy y a (L * t))
      (((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun t => ENNReal.ofReal (raw * t ^ (44 : ℕ)))).restrict ((fun t : ℝ => L * t) ⁻¹' S)) =
      (volume.restrict (rowEnergy y a '' S)).withDensity
        (fun ζ => ENNReal.ofReal (normalizedDensity L raw * solvedScale y a ζ ^ (44 : ℕ) /
          deriv (height y (rowAtEnergy a ζ)) (solvedScale y a ζ))) := by
  have hf : Measurable (fun t : ℝ => L * t) := measurable_const.mul measurable_id
  have hSpos : S ⊆ Ioi (0 : ℝ) := fun _ ht => (half_pos h.energyPos).trans_le (hlarge ht)
  change Measure.map (rowEnergy y a ∘ fun t : ℝ => L * t) _ = _
  rw [← Measure.map_map (rowEnergy_continuous y a).measurable hf, ← Measure.restrict_map hf hS,
    map_radius_to_scale hL, restrict_withDensity hS, Measure.restrict_restrict_of_subset hSpos]
  exact map_scale_to_rowEnergy hS h hlarge hrows (normalizedDensity L raw)

/-- The output density uses the same derivative and solved scale as
the literal polygon-chart Jacobian. -/
theorem rowEnergy_density_eq_jacobian (shape : IdleLaw.Shape41 → IdleLaw.Order)
    (L raw : IdleLaw.Shape41 → ℝ) (a : Row) (ζ : ℝ) :
    normalizedDensity (L a.shape) (raw a.shape) * solvedScale (shape a.shape) a ζ ^ (44 : ℕ) /
      deriv (height (shape a.shape) (rowAtEnergy a ζ)) (solvedScale (shape a.shape) a ζ) =
      jacobian shape (fun b => PhysicalPolygonScale.scale (shape b.shape) b)
        (fun y => normalizedDensity (L y) (raw y)) (rowAtEnergy a ζ) := rfl

end QG.Scalar.Microscopic.PhysicalPolygonRadialJacobian
