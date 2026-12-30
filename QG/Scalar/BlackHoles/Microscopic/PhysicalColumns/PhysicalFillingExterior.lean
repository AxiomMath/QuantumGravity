import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingCartesian
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFourierRepresentative
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysicalRead

/-! Exact exterior mass of the coherent coefficient in the original
Cartesian position variables. -/

noncomputable section

set_option maxHeartbeats 1200000

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical FourierTransform SchwartzMap InnerProductSpace ENNReal

namespace QG.Scalar.Microscopic.PhysicalFillingExterior

open QG.Scalar.Laboratory
open PhysicalFillingCartesian (fillingChartFourier)
open PhysicalFourierRepresentative (radiusScale physicalPosition physicalPosition_exterior
  positionWave_of_cartesian)

open QG.Canonical.RadialDelay (Position)
open QG.Scalar.Scattering (delayToShell_integral fourierInv_Lp_ae sectorInner_diag_re)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (read test exterior)
open QG.Scalar.Microscopic (visitSectors)
open QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private dilationMap dilate_ae halfDensity dilatedValue from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp
open private FlatLp complexSpace flatCoordinate flatCoordinate_ae from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourierRead
open private oneDateSector_rep oneDateMomentum_mem from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedPositionRead
open private oneDateExterior_rep from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateExteriorSymmetry
open private momentumSector from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private radiusScale_pos from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFourierRepresentative
open private sectorInner_rep from QG.Boson.Completion
open private sectorRep from QG.Boson.Completion

private theorem fillingHalfDensity_mul {n : ℕ} {d s : ℝ} (hd : 0 ≤ d) :
    halfDensity (Position n) (d * s) =
      halfDensity (Position n) d * halfDensity (Position n) s := by
  rw [halfDensity, halfDensity, halfDensity, mul_pow, Real.sqrt_mul (pow_nonneg hd _)]

private theorem fillingInverseDilation {n : ℕ} {d : ℝ} (hd : 0 < d) {f : Position n → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    ((𝓕⁻ (dilationMap (H := complexSpace) (inv_pos.mpr hd) (hf₂.toLp f)) : FlatLp n) :
      Position n → ℂ) =ᵐ[volume] fun p => halfDensity (Position n) d • (𝓕⁻ f) (d • p) := by
  let b := d⁻¹
  have hb : 0 < b := inv_pos.mpr hd
  let w : FlatLp n := dilationMap (H := complexSpace) hb (hf₂.toLp f)
  let m := halfDensity (Position n) b
  have hw : w =ᵐ[volume] fun p => m • f (b • p) := by
    filter_upwards [dilate_ae (H := complexSpace) hb (hf₂.toLp f),
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Position n)) hb.ne').ae
        (hf₂.coeFn_toLp)] with p hp hF
    change (hf₂.toLp f : FlatLp n) (b • p) = f (b • p) at hF
    rw [show w p = _ from hp, dilatedValue, hF]
  have h₁ : Integrable (fun p => m • f (b • p)) := (hf.comp_smul hb.ne').smul m
  have h₂ : MemLp (fun p => m • f (b • p)) 2 volume := (Lp.memLp w).ae_eq hw
  have hW : w = h₂.toLp _ := Lp.ext (hw.trans h₂.coeFn_toLp.symm)
  change ((𝓕⁻ w : FlatLp n) : Position n → ℂ) =ᵐ[volume] _
  rw [hW]
  filter_upwards [fourierInv_Lp_ae h₁ h₂] with p hp
  rw [hp]
  let I (x : Position n) := Complex.exp ((2 * Real.pi * ⟪x, d • p⟫_ℝ : ℝ) * Complex.I) • f x
  have hInt : 𝓕⁻ (fun x => m • f (b • x)) p = m • ∫ x, I (b • x) := by
    rw [Real.fourierInv_eq', ← integral_smul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      have hArg : ⟪b • x, d • p⟫_ℝ = ⟪x,p⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
      dsimp only [I]
      rw [hArg, smul_comm]
  rw [hInt, Measure.integral_comp_smul_of_nonneg volume I b (hR := hb.le), smul_smul,
    Real.fourierInv_eq']
  congr 1
  have hD : 0 < halfDensity (Position n) d := Real.sqrt_pos.mpr (pow_pos hd _)
  have hMD : m * halfDensity (Position n) d = 1 := by
    rw [← fillingHalfDensity_mul hb.le, inv_mul_cancel₀ hd.ne']
    simp [halfDensity]
  have hSq : (halfDensity (Position n) d) ^ 2 = d ^ Module.finrank ℝ (Position n) :=
    Real.sq_sqrt (pow_nonneg hd.le _)
  change m * (b ^ Module.finrank ℝ (Position n))⁻¹ = _
  rw [inv_pow, inv_inv, ← hSq, pow_two, ← mul_assoc, hMD, one_mul]

private theorem shellComponent {c : Constants} (x : Realized c) {n : ℕ}
    (v : x.H.E) (σ : Spins n) :
    flatCoordinate σ (momentumSector (visitSectors x) n v) =ᵐ[volume]
      fun p => x.F.wave n v (toShell p) σ :=
  (flatCoordinate_ae σ _).trans ((toShell_preserving n).quasiMeasurePreserving.ae
    ((oneDateSector_rep x n v).mono fun _ hp => congrFun hp σ))

/-- The literal fixed-degree coefficient has the canonical physical inverse
Fourier representative. The measure in both Cartesian spaces is volume. -/
theorem fillingPositionWave {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E)
    (σ : Spins n) (hf : Integrable (fun k => x.F.wave n v k σ)) :
    IdleLaw.positionWave c (fun k => x.F.wave n v k σ)
      (physicalPosition c (𝓕⁻ (fun p => x.F.wave n v (toShell p) σ))) := by
  let f : Shell n → ℂ := fun k => x.F.wave n v k σ
  let g : Position n → ℂ := f ∘ toShell
  have h₂ : MemLp f 2 volume := (x.F.valid n v).1 σ
  have hFlat₁ : Integrable g := (toShell_preserving n).integrable_comp_of_integrable hf
  have hFlat₂ : MemLp g 2 volume := h₂.comp_measurePreserving (toShell_preserving n)
  let G : FlatLp n := hFlat₂.toLp g
  let F : FlatLp n := (Lp.fourierTransformₗᵢ (Position n) ℂ).symm G
  have hF : (F : Position n → ℂ) =ᵐ[volume] (𝓕⁻ g : Position n → ℂ) :=
    fourierInv_Lp_ae hFlat₁ hFlat₂
  change IdleLaw.positionWave c f (physicalPosition c (𝓕⁻ g : Position n → ℂ))
  exact positionWave_of_cartesian c (f := f) (u := f) hf h₂ EventuallyEq.rfl
    ((Lp.memLp F).ae_eq hF)

private theorem chartComponent {c : Constants} (x : Realized c) {a : ℝ}
    (ha : 0 < a) (n : ℕ) (v : x.H.E) (σ : Spins n)
    (hf : Integrable (fun k => x.F.wave n v k σ)) :
    let q := a / (2 * Real.pi)
    flatCoordinate σ (read x ha n v) =ᵐ[volume] fun p =>
      halfDensity (Position n) q • (𝓕⁻ (fun z => x.F.wave n v (toShell z) σ)) (q • p) := by
  intro q
  have hq : 0 < q := by dsimp [q]; positivity
  let f (p : Position n) := x.F.wave n v (toShell p) σ
  have h₁ : Integrable f := (toShell_preserving n).integrable_comp_of_integrable hf
  have h₂ : MemLp f 2 volume := ((x.F.valid n v).1 σ).comp_measurePreserving (toShell_preserving n)
  have hRep : flatCoordinate σ (momentumSector (visitSectors x) n v) = h₂.toLp f :=
    Lp.ext ((shellComponent x v σ).trans h₂.coeFn_toLp.symm)
  have hChart := fillingChartFourier ha σ (oneDateMomentum_mem x ha n v)
  change flatCoordinate σ (read x ha n v) =
    𝓕⁻ (dilationMap (H := complexSpace) (inv_pos.mpr hq)
      (flatCoordinate σ (momentumSector (visitSectors x) n v))) at hChart
  rw [hChart, hRep]
  exact fillingInverseDilation hq h₁ h₂

def exteriorShell (n : ℕ) (r : ℝ) : Set (Shell n) := {k | ∃ j, r ≤ ‖k j‖}

theorem exteriorShell_measurable (n : ℕ) (r : ℝ) : MeasurableSet (exteriorShell n r) := by
  rw [show exteriorShell n r = ⋃ j : Fin n, {p : Shell n | r ≤ ‖p j‖} by
    ext p
    simp [exteriorShell]]
  exact MeasurableSet.iUnion fun j =>
    measurableSet_le measurable_const ((continuous_apply j).norm.measurable)

def exteriorMass {n : ℕ} (r : ℝ) (f : Spins n → Shell n → ℂ) : ℝ≥0∞ :=
  ∑ σ, ∫⁻ y in exteriorShell n r, ENNReal.ofReal (‖f σ y‖ ^ 2)

def positionCoefficient {c : Constants} (x : Realized c) (n : ℕ) (v : x.H.E)
    (σ : Spins n) : Shell n → ℂ :=
  physicalPosition c (𝓕⁻ (fun p => x.F.wave n v (toShell p) σ))

private theorem inverseFourier_measurable {n : ℕ} {f : Position n → ℂ}
    (hf : Integrable f) : Measurable (𝓕⁻ f : Position n → ℂ) := by
  rw [show (𝓕⁻ f : Position n → ℂ) = fun p => 𝓕 f (-p) from
    funext (Real.fourierInv_eq_fourier_neg f)]
  exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf).comp continuous_neg).measurable

private theorem squareLpNorm {n : ℕ} (u : QG.Scalar.Binding.PressureFillingOccupationLocalization.PositionSector n) :
    ENNReal.ofReal (‖u‖ ^ 2) =
      ∫⁻ k, ENNReal.ofReal (‖u k‖ ^ 2) := by
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) (Lp.aestronglyMeasurable u),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private def flatExterior (n : ℕ) (r : ℝ) : Set (Position n) :=
  (toShell : Position n → Shell n) ⁻¹' exteriorShell n r

private theorem flatExterior_measurable (n : ℕ) (r : ℝ) : MeasurableSet (flatExterior n r) :=
  (exteriorShell_measurable n r).preimage (toShell_preserving n).measurable

private theorem flatExterior_rescale {n : ℕ} {d : ℝ} (hd : 0 < d)
    (r : ℝ) {p : Position n} :
    d • p ∈ flatExterior n (d*r) ↔ p ∈ flatExterior n r := by
  change (∃ j, d * r ≤ ‖(d • toShell p) j‖) ↔ (∃ j, r ≤ ‖toShell p j‖)
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hd.le, mul_le_mul_iff_of_pos_left hd]

private theorem flatMass_rescale {n : ℕ} {q : ℝ} (hq : 0 < q) (r : ℝ)
    {w : Position n → ℂ} (hw : Measurable w) :
    (∫⁻ p in flatExterior n r, ENNReal.ofReal (‖halfDensity (Position n) q • w (q • p)‖ ^ 2)) =
      ∫⁻ p in flatExterior n (q * r), ENNReal.ofReal (‖w p‖ ^ 2) := by
  let d := Module.finrank ℝ (Position n)
  let D (p : Position n) := q • p
  let W (p : Position n) := ENNReal.ofReal (‖w p‖ ^ 2)
  have hD : Measurable D := (continuous_const_smul q).measurable
  have hW : Measurable W := hw.norm.pow_const _ |>.ennreal_ofReal
  have hpre : D ⁻¹' flatExterior n (q*r) = flatExterior n r :=
    Set.ext fun _ => flatExterior_rescale hq r
  have hnorm (p : Position n) :
      ENNReal.ofReal (‖halfDensity (Position n) q • w (q • p)‖ ^ 2) =
        ENNReal.ofReal (q ^ d) * W (D p) := by
    rw [norm_smul, halfDensity, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (pow_nonneg hq.le _), ENNReal.ofReal_mul (pow_nonneg hq.le _)]
  have hmap : Measure.map D volume = ENNReal.ofReal ((q ^ d)⁻¹) • volume := by
    rw [Measure.map_addHaar_smul volume hq.ne', abs_of_pos (inv_pos.mpr (pow_pos hq d))]
  simp_rw [hnorm]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← hpre, ← setLIntegral_map (flatExterior_measurable n (q*r)) hW hD, hmap,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hq.le d), mul_inv_cancel₀ (pow_ne_zero _ hq.ne'),
    ENNReal.ofReal_one, one_mul]

/-- The norm of the literal binding exterior test equals the summed physical Cartesian
exterior mass, with radius in the canonical position units. -/
theorem test_exteriorMass {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (r : ℝ) (v : x.H.E) (hf : ∀ σ, Integrable (fun k => x.F.wave n v k σ)) :
    ENNReal.ofReal (‖test x ha r n v‖ ^ 2) =
      exteriorMass (a * r / c.length) (positionCoefficient x n v) := by
  let q := a / (2 * Real.pi)
  have hq : 0 < q := by dsimp [q]; positivity
  let u := read x ha n v
  let E := flatExterior n r
  let g (σ : Spins n) : Position n → ℂ := 𝓕⁻ (fun p => x.F.wave n v (toShell p) σ)
  have hgm (σ : Spins n) : Measurable (g σ) :=
    inverseFourier_measurable ((toShell_preserving n).integrable_comp_of_integrable (hf σ))
  have hLeg : ∀ᵐ p : Position n ∂volume, ∀ σ : Spins n,
      sectorRep u (toShell p) σ = halfDensity (Position n) q • g σ (q • p) :=
    ae_all_iff.mpr fun σ =>
      (flatCoordinate_ae σ u).symm.trans (chartComponent x ha n v σ (hf σ))
  have hCut := (toShell_preserving n).quasiMeasurePreserving.ae (oneDateExterior_rep r u)
  change ENNReal.ofReal (‖exterior r n u‖ ^ 2) = _
  rw [squareLpNorm, ← (toShell_preserving n).lintegral_comp]
  · calc
      _ = ∫⁻ p in E, ∑ σ, ENNReal.ofReal (‖halfDensity (Position n) q • g σ (q • p)‖ ^ 2) := by
        rw [← lintegral_indicator (flatExterior_measurable n r)]
        apply lintegral_congr_ae
        filter_upwards [hLeg, hCut] with p hLeg hCut
        change sectorRep (exterior r n u) (toShell p) =
          (exteriorShell n r).indicator (sectorRep u) (toShell p) at hCut
        by_cases hp : p ∈ E
        · rw [indicator_of_mem hp]
          rw [indicator_of_mem (show toShell p ∈ exteriorShell n r from hp)] at hCut
          rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
          apply Finset.sum_congr rfl
          intro σ _
          change ENNReal.ofReal (‖sectorRep (exterior r n u) (toShell p) σ‖ ^ 2) = _
          rw [hCut, hLeg]
        · rw [indicator_of_notMem hp]
          rw [indicator_of_notMem (show toShell p ∉ exteriorShell n r from hp)] at hCut
          have hz : exterior r n u (toShell p) = 0 := WithLp.ofLp_injective 2 hCut
          simp [hz]
      _ = _ := by
        rw [lintegral_finsetSum]
        · apply Finset.sum_congr rfl
          intro σ _
          rw [flatMass_rescale hq r (hgm σ)]
          have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
          have hScale : radiusScale c * (a * r / c.length) = q * r := by
            unfold radiusScale q
            field_simp [hLen.ne', Real.pi_ne_zero]
          have hMass := (physicalPosition_exterior c (hgm σ) (a * r / c.length)).symm
          rw [hScale] at hMass
          exact hMass
        · intro σ _
          have hgq : Measurable (fun p : Position n => g σ (q • p)) :=
            (hgm σ).comp (continuous_const_smul q).measurable
          exact (((hgq.const_smul (halfDensity (Position n) q)).norm).pow_const (2 : ℕ)).ennreal_ofReal
  · exact (Lp.stronglyMeasurable _).measurable.norm.pow_const _ |>.ennreal_ofReal

end QG.Scalar.Microscopic.PhysicalFillingExterior
