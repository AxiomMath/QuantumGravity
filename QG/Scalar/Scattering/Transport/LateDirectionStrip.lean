import QG.Scalar.Scattering.Transport.FieldEllipsoid

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private poleCosine poleCosine_measurable cosineDensity poleCosine_push
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw

theorem late_direction_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space3), ‖v‖ = 1 → ∀ k : ℝ, ∀ R > (0 : ℝ), ∀ δ ≥ (0 : ℝ),
      (volume : Measure Space3)
        {p | ‖p‖ ≤ R ∧ |⟪unitDirection p,v⟫_ℝ - k| ≤ δ} ≤
        ENNReal.ofReal (C * R^3 * δ) := by
  refine ⟨4 * Real.pi, by positivity, ?_⟩
  intro v hv k R hR δ hδ
  let pole : Angle := ⟨v, by simpa only [Metric.mem_sphere, dist_zero_right] using hv⟩
  let I := Icc (k - δ) (k + δ)
  let U := poleCosine pole ⁻¹' I
  have hI : MeasurableSet I := measurableSet_Icc
  have hU : MeasurableSet U := poleCosine_measurable pole hI
  have hWidth : volume I = ENNReal.ofReal (2 * δ) := by
    change volume (Icc (k - δ) (k + δ)) = _
    rw [Real.volume_Icc]
    congr 1
    ring
  have hPhase : phaseTwo U ≤ ENNReal.ofReal (1 / (16 * Real.pi)) * ENNReal.ofReal (2 * δ) := by
    change phaseTwo (poleCosine pole ⁻¹' I) ≤ _
    rw [← Measure.map_apply (poleCosine_measurable pole) hI, poleCosine_push,
      cosineDensity, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hI, ← hWidth]
    gcongr
    exact inter_subset_left
  let a := 32 * Real.pi ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hSolid : solid U ≤ ENNReal.ofReal (4 * Real.pi * δ) := by
    have hScale : solid U = ENNReal.ofReal a * phaseTwo U := by
      change solid U = ENNReal.ofReal a * (ENNReal.ofReal a⁻¹ • solid) U
      rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul ha.le,
        mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
    rw [hScale]
    calc
      _ ≤ ENNReal.ofReal a * (ENNReal.ofReal (1 / (16 * Real.pi)) * ENNReal.ofReal (2 * δ)) :=
        by gcongr
      _ = ENNReal.ofReal (4 * Real.pi * δ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [a]
        field_simp
        ring
  let B : Set (Ioi (0 : ℝ)) := Subtype.val ⁻¹' Iic R
  let ρ := Measure.volumeIoiPow 2
  have hB : MeasurableSet B := measurable_subtype_coe measurableSet_Iic
  have hRadial : ρ B ≤ ENNReal.ofReal (R^3) := by
    let m : Measure (Ioi (0 : ℝ)) := (volume : Measure ℝ).comap Subtype.val
    have hBase : m B = ENNReal.ofReal R := by
      change m (Subtype.val ⁻¹' Iic R) = _
      rw [← Measure.map_apply measurable_subtype_coe measurableSet_Iic,
        show m.map Subtype.val = volume.restrict (Ioi (0 : ℝ)) from
          map_comap_subtype_coe measurableSet_Ioi volume,
        Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero]
    change (m.withDensity (fun r => ENNReal.ofReal (r.val ^ 2))) B ≤ _
    rw [withDensity_apply _ hB]
    calc
      _ ≤ ∫⁻ _ in B, ENNReal.ofReal (R^2) ∂m := by
        refine setLIntegral_mono' hB fun r hr => ENNReal.ofReal_le_ofReal ?_
        exact pow_le_pow_left₀ r.property.le hr 2
      _ = ENNReal.ofReal (R^3) := by
        rw [lintegral_const, Measure.restrict_apply_univ, hBase, ← ENNReal.ofReal_mul (sq_nonneg R)]
        congr 1
  let S : Set Space3 := {p | ‖p‖ ≤ R ∧ |⟪unitDirection p,v⟫_ℝ - k| ≤ δ}
  have hUnit : Measurable (unitDirection : Space3 → Space3) :=
    measurable_norm.inv.smul measurable_id
  have hS : MeasurableSet S := (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le (((hUnit.inner measurable_const).sub_const k).abs) measurable_const)
  let Z : Set Space3 := {0}ᶜ
  let T := homeomorphUnitSphereProd Space3
  let ν : Measure Z := (volume : Measure Space3).comap Subtype.val
  have hν : MeasurePreserving (Subtype.val : Z → Space3) ν volume :=
    ⟨measurable_subtype_coe, (map_comap_subtype_coe (measurableSet_singleton _).compl volume).trans
      (restrict_compl_singleton 0)⟩
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2
    rw [finrank_euclideanSpace_fin]
  have hT : MeasurePreserving T ν (solid.prod ρ) := by
    rw [show ρ = Measure.volumeIoiPow 2 from rfl, ← hdim]
    exact (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hSet : (Subtype.val : Z → Space3) ⁻¹' S = T ⁻¹' (U ×ˢ B) := by
    ext p
    change (‖p.val‖ ≤ R ∧ |⟪unitDirection p.val,v⟫_ℝ - k| ≤ δ) ↔
      (poleCosine pole (T p).1 ∈ I ∧ (T p).2.val ≤ R)
    have hAngle : poleCosine pole (T p).1 = ⟪unitDirection p.val,v⟫_ℝ := by
      rw [poleCosine, show pole.val = v from rfl, real_inner_comm, unitDirection]
      exact congrArg (fun x : Space3 => ⟪x,v⟫_ℝ) (homeomorphUnitSphereProd_apply_fst_coe _ _)
    rw [hAngle, show (T p).2.val = ‖p.val‖ from homeomorphUnitSphereProd_apply_snd_coe _ _]
    rw [and_comm]
    constructor
    · rintro ⟨h, hp⟩
      have hh := abs_le.mp h
      exact ⟨⟨by linarith [hh.1], by linarith [hh.2]⟩, hp⟩
    · rintro ⟨⟨hl, hu⟩, hp⟩
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hp⟩
  change volume S ≤ _
  rw [← hν.measure_preimage hS.nullMeasurableSet, hSet,
    hT.measure_preimage (hU.prod hB).nullMeasurableSet, Measure.prod_prod]
  calc
    _ ≤ ENNReal.ofReal (4 * Real.pi * δ) * ENNReal.ofReal (R^3) := mul_le_mul' hSolid hRadial
    _ = ENNReal.ofReal (4 * Real.pi * R^3 * δ) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end QG.Scalar.Scattering
