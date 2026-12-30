import QG.Scalar.BlackHoles.Microscopic.Emission.RadialShapeHaar
import QG.Scalar.BlackHoles.Microscopic.Emission.RadialFock
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameEnergyLift

/-! Pull the existing momentum-Haar coefficient into one full polygon
shape slot with its shape-only normalization. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.BindingRanges
open QG.Scalar.Binding
open scoped ENNReal Classical

namespace QG.Scalar.Microscopic.RadialInsertion

open private rotationIdentity from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private shape_fixed_of_normalized from QG.Scalar.BlackHoles.Microscopic.Emission.RadialShapeHaar
open private eLpNorm_two_ofReal from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

variable {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ) (c : Constants) (r : ℝ)

private abbrev slot := (F.patch j).side
private abbrev slotMass := fullShapeMeasure c (m + 1) (slot F j)
private abbrev slotSupport := Metric.ball (0 : Space3) r ×ˢ slot F j
private abbrev frameMap (v : Space3 × Shell (m + 2)) :=
  (v.1, vacancyShellFrameMatrix v.2)

/-- The full-shape coefficient belongs to one open physical shape side. -/
def frameLift (f : Space3 × VacancySO3 → ℂ) : Coefficient (m + 1) :=
  (slotSupport F j r).indicator
    (fun v => (Real.sqrt (slotMass F j c).toReal⁻¹ : ℂ) * f (frameMap v))

private theorem frameMap_measurable :
    Measurable (frameMap (m := m)) :=
  measurable_fst.prodMk ((vacancyShellFrameMatrix_measurable m).comp measurable_snd)

private theorem slotSupport_measurable : MeasurableSet (slotSupport F j r) :=
  Metric.isOpen_ball.measurableSet.prod (F.patch j).measurable

variable {f : Space3 × VacancySO3 → ℂ}

theorem frameLift_measurable (hf : Measurable f) :
    Measurable (frameLift F j c r f) :=
  (measurable_const.mul (hf.comp frameMap_measurable)).indicator (slotSupport_measurable F j r)

theorem frameLift_support {p : Space3} {y : Shell (m + 2)}
    (h : frameLift F j c r f (p, y) ≠ 0) :
    p ∈ Metric.ball 0 r ∧ y ∈ (F.patch j).side := by
  by_contra hmem
  exact h (indicator_of_notMem (show (p, y) ∉ slotSupport F j r from hmem) _)

theorem frameLift_supported {I : Set ℝ} (hcone : ∀ d ∈ I, r ≤ d / 10) :
    Supported I (frameLift F j c r f) := by
  intro p y h
  obtain ⟨hp, hy⟩ := frameLift_support F j c r h
  have hp' : ‖p‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hp
  exact ⟨F.nearEqual j y (Or.inl hy), fun d hd => hp'.trans_le (hcone d hd)⟩

theorem frameLift_perm (π : Equiv.Perm (Fin (m + 2))) (p : Space3) (y : Shell (m + 2)) :
    frameLift F j c r f (p, y ∘ π) = frameLift F j c r f (p, y) := by
  let R := rotationIdentity
  have hperm : y ∘ π ∈ slot F j ↔ y ∈ slot F j :=
    F.invariant j R π y
  have hmem : (p, y ∘ π) ∈ slotSupport F j r ↔ (p, y) ∈ slotSupport F j r :=
    and_congr_right fun _ => hperm
  by_cases h : (p, y) ∈ slotSupport F j r
  · rw [frameLift, indicator_of_mem (hmem.mpr h), indicator_of_mem h]
    congr 2
    have hN := patch_normalized (Or.inl h.2 : y ∈ (F.patch j).shapes)
    have hcarrier : y ∈ vacancyPhysicalFrameCarrier m := by
      change BindingRanges.shape y ∈ vacancyFrameCarrier m
      rw [shape_fixed_of_normalized hN]
      exact F.framed j (Or.inl h.2)
    have he : vacancyShellFrameMatrix (y ∘ π) = vacancyShellFrameMatrix y :=
      congrArg (Prod.snd : VacancyFrameCoordinates → VacancySO3)
        (vacancyFrameCoordinates_perm c hcarrier π)
    change (p, vacancyShellFrameMatrix (y ∘ π)) = (p, vacancyShellFrameMatrix y)
    rw [he]
  · rw [frameLift, indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]

private theorem frameProjection_map :
    Measure.map (frameMap (m := m))
      ((coefficientMeasure c (m + 1)).restrict (slotSupport F j r)) =
      slotMass F j c • vacancyMomentumFrameReference r := by
  rw [coefficientMeasure, ← Measure.prod_restrict]
  change Measure.map (Prod.map id vacancyShellFrameMatrix)
    (((volume : Measure Space3).restrict (Metric.ball 0 r)).prod
      ((fullShapeMeasure c (m + 1)).restrict (slot F j))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (vacancyShellFrameMatrix_measurable m),
    Measure.map_id]
  change ((volume : Measure Space3).restrict (Metric.ball 0 r)).prod
    (vacancyFrameMarginal (fullShapeMeasure c (m + 1)) (slot F j)) = _
  rw [(fullShapeFrame_side F j c).2, Measure.prod_smul_right]
  rfl

theorem frameLift_sqIntegral (hf : Measurable f) :
    (∫⁻ v, ENNReal.ofReal (‖frameLift F j c r f v‖ ^ 2) ∂coefficientMeasure c (m + 1)) =
      ∫⁻ v, ENNReal.ofReal (‖f v‖ ^ 2) ∂vacancyMomentumFrameReference r := by
  let A := slotMass F j c
  let μ := coefficientMeasure c (m + 1)
  let S := slotSupport F j r
  let ψ := frameMap (m := m)
  have hp : 0 < A := (fullShapeFrame_side F j c).1
  have hfinit : A ≠ ⊤ := (measure_lt_top _ _).ne
  have hα : ENNReal.ofReal ((Real.sqrt A.toReal⁻¹) ^ 2) = A⁻¹ := by
    rw [Real.sq_sqrt (inv_nonneg.mpr ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hp.ne' hfinit),
      ENNReal.ofReal_toReal hfinit]
  let g (w : Space3 × VacancySO3) := ENNReal.ofReal (‖f w‖ ^ 2)
  have hg : Measurable g := (hf.norm.pow_const _).ennreal_ofReal
  calc
    _ = ∫⁻ v, S.indicator (fun v => A⁻¹ * g (ψ v)) v ∂μ := by
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ S
      · rw [frameLift, indicator_of_mem hv, indicator_of_mem hv, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (sq_nonneg _), hα]
      · rw [frameLift, indicator_of_notMem hv, indicator_of_notMem hv]
        simp
    _ = A⁻¹ * ∫⁻ v in S, g (ψ v) ∂μ := by
      rw [lintegral_indicator (slotSupport_measurable F j r), lintegral_const_mul' _
        (fun v => g (ψ v)) (ENNReal.inv_ne_top.mpr hp.ne')]
    _ = A⁻¹ * (A * ∫⁻ w, g w ∂vacancyMomentumFrameReference r) := by
      rw [← lintegral_map hg frameMap_measurable, frameProjection_map F j c r,
        lintegral_smul_measure, smul_eq_mul]
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hp.ne' hfinit, one_mul]

theorem frameLift_eLpNorm (hf : Measurable f) :
    eLpNorm (frameLift F j c r f) 2 (coefficientMeasure c (m + 1)) =
      eLpNorm f 2 (vacancyMomentumFrameReference r) := by
  rw [eLpNorm_two_ofReal (frameLift_measurable F j c r hf).aestronglyMeasurable,
    eLpNorm_two_ofReal hf.aestronglyMeasurable, frameLift_sqIntegral F j c r hf]


private theorem frameLift_memLp (f : VacancyMomentumFrameL2 r) :
    MemLp (frameLift F j c r f) 2 (coefficientMeasure c (m + 1)) := by
  change eLpNorm (frameLift F j c r f) 2 (coefficientMeasure c (m + 1)) < ⊤
  rw [frameLift_eLpNorm F j c r (Lp.stronglyMeasurable f).measurable]
  exact (Lp.memLp f).eLpNorm_lt_top

variable (x : Realized c) (hn : m + 2 = 5 ∨ m + 2 = 6)
variable (D : ℝ) (hcone : r ≤ D / 10)

include hcone in
private theorem unitStrip_supported (f : VacancyMomentumFrameL2 r) :
    Supported (Set.Ico D (D + 1)) (frameLift F j c r f) :=
  frameLift_supported F j c r (fun d hd => hcone.trans (by linarith [hd.1]))

private theorem unitStrip_piece_perm (n : ℕ) (D : ℝ)
    (π : Equiv.Perm (Fin n)) (y : Shell n) :
    (unitStripProfile n D).piece (y ∘ π) = (unitStripProfile n D).piece y := rfl

/-- Actual positive-side insertion of the momentum–Haar coefficient into the specified
physical unit strip with fixed radial profile. -/
def insertFrame (f : VacancyMomentumFrameL2 r) : x.H.E :=
  insert x hn (unitStripProfile (m + 2) D)
    (frameLift_measurable F j c r (Lp.stronglyMeasurable f).measurable)
    (unitStrip_supported F j c r D hcone f)
    (frameLift_memLp F j c r f)
    (unitStrip_piece_perm (m + 2) D)
    (frameLift_perm F j c r)

theorem insertFrame_norm (f : VacancyMomentumFrameL2 r) :
    ‖insertFrame F j c r x hn D hcone f‖ = ‖f‖ := by
  have h := insert_norm x hn (unitStripProfile (m + 2) D)
    (frameLift_measurable F j c r (Lp.stronglyMeasurable f).measurable)
    (unitStrip_supported F j c r D hcone f) (frameLift_memLp F j c r f)
    (unitStrip_piece_perm (m + 2) D) (frameLift_perm F j c r)
  change ‖insertFrame F j c r x hn D hcone f‖ = _ at h
  rw [Lp.norm_toLp, frameLift_eLpNorm F j c r (Lp.stronglyMeasurable f).measurable,
    ← Lp.norm_def] at h
  exact h

theorem insertFrame_reads (f : VacancyMomentumFrameL2 r) :
    (unitStripProfile (m + 2) D).reads x (insertFrame F j c r x hn D hcone f) :=
  insert_reads x hn _ _ _ _ _ _

theorem insertFrame_patch (f : VacancyMomentumFrameL2 r) :
    (F.patch j).wave x (Set.Ico D (D + 1)) (insertFrame F j c r x hn D hcone f) :=
  insert_patch x hn _ _ _ _ _ _
    (fun _ _ h => Or.inl (frameLift_support F j c r h).2)

private theorem profile_ext {n : ℕ} {I : Set ℝ}
    {P Q : EmissionProfile.Profile n I} (hp : P.piece = Q.piece) (hr : P.radial = Q.radial) : P = Q := by
  cases P
  cases Q
  cases hp
  cases hr
  rfl

theorem insertFrame_mate_reads (f : VacancyMomentumFrameL2 r) :
    (unitStripProfile (m + 2) D).reads x
      (x.θ.boundary.symmetry.mate (insertFrame F j c r x hn D hcone f)) := by
  have h := insert_mate_reads x hn (unitStripProfile (m + 2) D)
    (frameLift_measurable F j c r (Lp.stronglyMeasurable f).measurable)
    (unitStrip_supported F j c r D hcone f) (frameLift_memLp F j c r f)
    (unitStrip_piece_perm (m + 2) D) (frameLift_perm F j c r)
  have hP : reflectedProfile (unitStripProfile (m + 2) D) =
      unitStripProfile (m + 2) D := by
    refine profile_ext (P := reflectedProfile (unitStripProfile (m + 2) D))
      (Q := unitStripProfile (m + 2) D) rfl ?_
    funext _ _ d
    by_cases hd : d ∈ Set.Ico D (D + 1) <;>
      simp [reflectedProfile, unitStripProfile, indicator_of_mem, indicator_of_notMem, hd]
  rw [hP] at h
  exact h

end QG.Scalar.Microscopic.RadialInsertion
