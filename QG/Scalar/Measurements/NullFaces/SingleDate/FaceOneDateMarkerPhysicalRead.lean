import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourierRead
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerCollar
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysicalChart
/-! The original normalized marker has rapid leakage at the contracted
filling length rather than at a separate reference length. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical FourierTransform SchwartzMap InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.Canonical.RadialDelay (Position)
open QG.Scalar.Scattering (delayToShell_integral fourierInv_Lp_ae sectorInner_diag_re)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (read test exterior)
open QG.Scalar.Microscopic (visitSectors)
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private dilationMap dilate_ae halfDensity dilatedValue from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp
open private FlatLp complexSpace flatCoordinate flatCoordinate_ae from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourierRead
open private oneDateSector_rep oneDateMomentum_mem from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedPositionRead
open private oneDateExterior_rep from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateExteriorSymmetry
open private momentumSector from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private markerLength_pos from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical
open private sectorInner_rep from QG.Boson.Completion
open private sectorRep from QG.Boson.Completion

private theorem markerHalfDensity_mul {d s : ℝ} (hd : 0 ≤ d) :
    halfDensity (Position 3) (d * s) =
      halfDensity (Position 3) d * halfDensity (Position 3) s := by
  rw [halfDensity, halfDensity, halfDensity, mul_pow, Real.sqrt_mul (pow_nonneg hd _)]

private theorem markerInverse_dilation_ae {d : ℝ} (hd : 0 < d) (f : 𝓢(Position 3, ℂ)) :
    ((𝓕⁻ (dilationMap (H := complexSpace) (inv_pos.mpr hd) (f.toLp 2)) : FlatLp 3) :
      Position 3 → ℂ) =ᵐ[volume] fun p => halfDensity (Position 3) d • (𝓕⁻ f) (d • p) := by
  let b := d⁻¹
  have hb : 0 < b := inv_pos.mpr hd
  let w : FlatLp 3 := dilationMap (H := complexSpace) hb (f.toLp 2)
  let m := halfDensity (Position 3) b
  have hw : w =ᵐ[volume] fun p => m • f (b • p) := by
    filter_upwards [dilate_ae (H := complexSpace) hb (f.toLp 2),
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Position 3)) hb.ne').ae
        (f.coeFn_toLp 2 volume)] with p hp hF
    change (f.toLp 2 : FlatLp 3) (b • p) = f (b • p) at hF
    rw [show w p = _ from hp, dilatedValue, hF]
  have h₁ : Integrable (fun p => m • f (b • p)) := (f.integrable.comp_smul hb.ne').smul m
  have h₂ : MemLp (fun p => m • f (b • p)) 2 volume := (Lp.memLp w).ae_eq hw
  have hW : w = h₂.toLp _ := Lp.ext (hw.trans h₂.coeFn_toLp.symm)
  change ((𝓕⁻ w : FlatLp 3) : Position 3 → ℂ) =ᵐ[volume] _
  rw [hW]
  filter_upwards [fourierInv_Lp_ae h₁ h₂] with p hp
  rw [hp, SchwartzMap.fourierInv_coe]
  let I (x : Position 3) := Complex.exp ((2 * Real.pi * ⟪x, d • p⟫_ℝ : ℝ) * Complex.I) • f x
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
  have hD : 0 < halfDensity (Position 3) d := Real.sqrt_pos.mpr (pow_pos hd _)
  have hMD : m * halfDensity (Position 3) d = 1 := by
    rw [← markerHalfDensity_mul hb.le, inv_mul_cancel₀ hd.ne']
    simp [halfDensity]
  have hSq : (halfDensity (Position 3) d) ^ 2 = d ^ Module.finrank ℝ (Position 3) :=
    Real.sq_sqrt (pow_nonneg hd.le _)
  change m * (b ^ Module.finrank ℝ (Position 3))⁻¹ = _
  rw [inv_pow, inv_inv, ← hSq, pow_two, ← mul_assoc, hMD, one_mul]

set_option maxHeartbeats 800000 in
private theorem markerPhysical_scaled_read {c : Constants} (x : Realized c) {a ρ ℓ : ℝ}
    (ha : 1 ≤ a) (hρ : 0 < ρ) (hw : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹) (hℓ : 0 < ℓ)
    (v : x.H.E) (hv : x.F.wave 3 v =ᵐ[volume] oneDateMarkerPhysical c a ρ)
    (σ : Spins 3) :
    let d := (ℓ / (2 * Real.pi)) / (a * c.length)
    flatCoordinate σ (read x hℓ 3 v) =ᵐ[volume] fun p =>
      if σ = (fun _ => sc) then
        halfDensity (Position 3) d • (𝓕⁻ (oneDateMarkerComoving ha hρ hw)) (d • p) else 0 := by
  intro d
  let q := ℓ / (2 * Real.pi)
  let A := a * c.length
  have hq : 0 < q := by positivity
  have hA : 0 < A := mul_pos (zero_lt_one.trans_le ha) (markerLength_pos c)
  have hd : 0 < d := div_pos hq hA
  let f := oneDateMarkerComoving ha hρ hw
  let u := flatCoordinate σ (momentumSector (visitSectors x) 3 v)
  have hRep : u =ᵐ[volume] fun p => oneDateMarkerPhysical c a ρ (toShell p) σ :=
    (flatCoordinate_ae σ _).trans ((toShell_preserving 3).quasiMeasurePreserving.ae
      (((oneDateSector_rep x 3 v).trans hv).mono fun _ hp => congrFun hp σ))
  have hChart := oneDateMarker_chart_fourier hℓ σ (oneDateMomentum_mem x hℓ 3 v)
  change flatCoordinate σ (read x hℓ 3 v) = 𝓕⁻ (dilationMap (H := complexSpace) (inv_pos.mpr hq) u) at hChart
  rw [hChart]
  by_cases hσ : σ = (fun _ => sc)
  · have hScale : A⁻¹ * d⁻¹ = q⁻¹ := by
      dsimp [d, A, q]
      field_simp [hA.ne', hq.ne', (markerLength_pos c).ne',
        (zero_lt_one.trans_le ha).ne', hℓ.ne', Real.pi_ne_zero]
    have hScaled : dilationMap (H := complexSpace) (inv_pos.mpr hq) u =
        dilationMap (H := complexSpace) (inv_pos.mpr hd) (f.toLp 2) := by
      apply Lp.ext
      filter_upwards [dilate_ae (H := complexSpace) (inv_pos.mpr hq) u,
        dilate_ae (H := complexSpace) (inv_pos.mpr hd) (f.toLp 2),
        (Measure.quasiMeasurePreserving_smul (volume : Measure (Position 3))
          (inv_ne_zero hq.ne')).ae hRep,
        (Measure.quasiMeasurePreserving_smul (volume : Measure (Position 3))
          (inv_ne_zero hd.ne')).ae (f.coeFn_toLp 2 volume)] with p hp hF hU hf
      change u (q⁻¹ • p) = _ at hU
      change (f.toLp 2 : FlatLp 3) (d⁻¹ • p) = f (d⁻¹ • p) at hf
      change dilationMap (H := complexSpace) (inv_pos.mpr hq) u p =
        dilatedValue q⁻¹ u p at hp
      change dilationMap (H := complexSpace) (inv_pos.mpr hd) (f.toLp 2) p =
        dilatedValue d⁻¹ (f.toLp 2) p at hF
      rw [hp, hF, dilatedValue, dilatedValue, hU, hf]
      have hValue := oneDateMarkerComoving_eq_physical c (zero_lt_one.trans_le ha) ρ (d⁻¹ • p)
      change f (d⁻¹ • p) = (halfDensity (Position 3) A⁻¹ : ℂ) *
        oneDateMarkerPhysical c a ρ (A⁻¹ • toShell (d⁻¹ • p)) (fun _ => sc) at hValue
      have hArg : A⁻¹ • toShell (d⁻¹ • p) = toShell (q⁻¹ • p) := by
        change A⁻¹ • (d⁻¹ • toShell p) = q⁻¹ • toShell p
        rw [smul_smul, hScale]
      rw [hValue, hArg, hσ, Complex.real_smul, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, ← markerHalfDensity_mul (inv_nonneg.mpr hd.le), mul_comm d⁻¹, hScale]
    rw [hScaled]
    simpa only [ite_eq_left hσ] using markerInverse_dilation_ae hd f
  · have hZero : u = 0 := by
      apply Lp.ext
      filter_upwards [hRep, Lp.coeFn_zero ℂ 2 (volume : Measure (Position 3))] with p hP h0
      rw [hP, h0, oneDateMarkerPhysical, ite_eq_right hσ, Pi.zero_apply]
    rw [hZero, map_zero, FourierTransform.fourierInv_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Position 3))] with p hp
    rw [ite_eq_right hσ]
    exact hp

/-- The physical marker leakage is the reference Fourier mass in the
rescaled collar. The two position half-densities cancel in the squared norm. -/
theorem oneDateMarker_physical_exterior_mass {c : Constants} (x : Realized c) {a ρ ℓ : ℝ}
    (ha : 1 ≤ a) (hρ : 0 < ρ) (hw : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹) (hℓ : 0 < ℓ)
    (r : ℝ) (v : x.H.E) (hv : x.F.wave 3 v =ᵐ[volume] oneDateMarkerPhysical c a ρ) :
    let d := (ℓ / (2 * Real.pi)) / (a * c.length)
    ‖test x hℓ r 3 v‖ ^ 2 =
      ∫ p in {p : OneDateMarkerCartesian | ∃ j, d * r ≤ ‖oneDateMarkerCartesianChart p j‖},
        ‖𝓕⁻ (oneDateMarkerComoving ha hρ hw) p‖ ^ 2 := by
  intro d
  have hd : 0 < d := div_pos (div_pos hℓ (by positivity))
    (mul_pos (zero_lt_one.trans_le ha) (markerLength_pos c))
  let g := 𝓕⁻ (oneDateMarkerComoving ha hρ hw)
  let u := read x hℓ 3 v
  let E := {k : Shell 3 | ∃ j, r ≤ ‖k j‖}
  let P := {p : Position 3 | ∃ j, d * r ≤ ‖toShell p j‖}
  let F (p : Position 3) := P.indicator (fun p => ‖g p‖ ^ 2) p
  have hP : MeasurableSet P := by
    rw [show P = ⋃ j : Fin 3, {p : Position 3 | d * r ≤ ‖toShell p j‖} by
      ext p
      simp [P]]
    exact MeasurableSet.iUnion fun j => measurableSet_le measurable_const
      (((measurable_pi_apply j).comp (toShell_preserving 3).measurable).norm)
  have hLeg : ∀ᵐ p : Position 3 ∂volume, ∀ σ : Spins 3,
      sectorRep u (toShell p) σ =
        if σ = (fun _ => sc) then halfDensity (Position 3) d • g (d • p) else 0 := by
    apply ae_all_iff.mpr
    intro σ
    exact (flatCoordinate_ae σ u).symm.trans (markerPhysical_scaled_read x ha hρ hw hℓ v hv σ)
  have hext : ∀ᵐ p : Position 3 ∂volume,
      sectorRep (exterior r 3 u) (toShell p) = E.indicator (sectorRep u) (toShell p) :=
    (toShell_preserving 3).quasiMeasurePreserving.ae (oneDateExterior_rep r u)
  have hDensity : halfDensity (Position 3) d ^ 2 = d ^ Module.finrank ℝ (Position 3) :=
    Real.sq_sqrt (pow_nonneg hd.le _)
  change ‖exterior r 3 u‖ ^ 2 = ∫ p in P, ‖g p‖ ^ 2
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← sectorInner_rep]
  change (sectorInner (sectorRep (exterior r 3 u)) (sectorRep (exterior r 3 u))).re = _
  rw [sectorInner_diag_re, ← delayToShell_integral, ← integral_indicator hP]
  calc
    _ = ∫ p : Position 3, halfDensity (Position 3) d ^ 2 * F (d • p) := by
      apply integral_congr_ae
      filter_upwards [hLeg, hext] with p hLeg hExt
      have hScale : d • p ∈ P ↔ toShell p ∈ E := by
        change (∃ j, d * r ≤ ‖(d • toShell p) j‖) ↔ (∃ j, r ≤ ‖toShell p j‖)
        simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hd.le,
          mul_le_mul_iff_of_pos_left hd]
      rw [hExt]
      by_cases hE : toShell p ∈ E
      · rw [indicator_of_mem hE, show F (d • p) = ‖g (d • p)‖ ^ 2 from
          indicator_of_mem (hScale.mpr hE) _]
        rw [Finset.sum_eq_single (fun _ => sc)]
        · rw [hLeg, ite_eq_left rfl, norm_smul,
            Real.norm_of_nonneg (show 0 ≤ halfDensity (Position 3) d from Real.sqrt_nonneg _), mul_pow]
        · intro σ _ hσ
          simp only [hLeg, ite_eq_right hσ, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        · simp
      · rw [indicator_of_notMem hE, show F (d • p) = 0 from
          indicator_of_notMem (fun h => hE (hScale.mp h)) _]
        simp
    _ = _ := by
      rw [integral_const_mul, hDensity,
        Measure.integral_comp_smul_of_nonneg volume F d (hR := hd.le), smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd.ne'), one_mul]

/-- Arbitrary inverse powers hold for the original marker on every collar
whose common chart has the indicated uniform positive relative length. -/
theorem oneDateMarker_physical_test_rapid {c : Constants} (x : Realized c) {τ r d₀ : ℝ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 8) (hr : 0 < r) (hd₀ : 0 < d₀) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a : ℝ in atTop, ∀ {ℓ : ℝ} (hℓ : 0 < ℓ),
      d₀ ≤ (ℓ / (2 * Real.pi)) / (a * c.length) → ∀ v : x.H.E,
      (x.F.wave 3 v =ᵐ[volume] oneDateMarkerPhysical c a (a ^ (-1 + τ))) →
      ‖test x hℓ r 3 v‖ ≤ C * a ^ (-(N : ℝ)) := by
  obtain ⟨C, hC, hTail⟩ := oneDateMarker_commonCollar_rapid hτ hτ' hr hd₀ (2*N)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, ?_⟩
  filter_upwards [hTail] with a ha
  obtain ⟨ha, hρ, hw, hTail⟩ := ha
  intro ℓ hℓ hd v hv
  have hA : 0 < a := zero_lt_one.trans_le ha
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [oneDateMarker_physical_exterior_mass x ha hρ hw hℓ r v hv, mul_pow, Real.sq_sqrt hC,
    ← Real.rpow_mul_natCast hA.le]
  have hOrder : -(N : ℝ) * (2 : ℕ) = -((2*N : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hOrder]
  exact hTail _ hd

end QG.Scalar.Laboratory
