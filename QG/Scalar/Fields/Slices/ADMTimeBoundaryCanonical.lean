import QG.Scalar.Fields.Slices.ADMTraceVariation
import QG.Scalar.Fields.Slices.ADMTimeBoundaryVariation

/-! First variation of the ADM time potential in canonical variables. -/

noncomputable section
open Filter QG.ScalarModel Matrix
open QG.Geometry (MatVariation dot3_trace dot3_sub_left)
open QG.Scalar.Geometry.Gauge (d4_mul)
open scoped Classical Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.ADM

open private d4_boundarySpatialVolume d4_boundaryLogVolume from QG.Scalar.Fields.Slices.ADMTraceVariation

/-- The spatial shift term in the time potential is the coordinate divergence
of the lapse-weighted variation of the shift. -/
def timeBoundaryShiftDensity (h : Four → Mat3) (N : Function4) (δV : Axis → Function4)
    (i : Axis) (p : Four) : ℝ :=
  (boundarySpatialVolume h p / N p) * δV i p

theorem RegularADM.timeBoundaryShiftDensity_divergence
    {h : Four → Mat3} {N : Function4} {V δV : Axis → Function4} {p : Four}
    (H : RegularADM h N V p) (hδV : ∀ i, DifferentiableAt ℝ (δV i) p) :
    sliceDensityDivergence (timeBoundaryShiftDensity h N δV) p =
      (boundarySpatialVolume h p / N p) * (shiftVariationDivergence h δV p -
        (∑ i, d4 N i.succ p * δV i p) / N p) := by
  let v := boundarySpatialVolume h
  let w : Function4 := fun q => v q / N q
  have hp := H.positive.self_of_nhds
  have hN := H.lapse.differentiableAt two_ne_zero
  have hNi := (hasFDerivAt_inv hp.2.ne').comp p hN.hasFDerivAt
  have hInv : DifferentiableAt ℝ (fun q => (N q)⁻¹) p := hNi.differentiableAt
  have hv := (boundarySpatialVolume_smoothAt H.spatial hp.1).differentiableAt two_ne_zero
  have hw : DifferentiableAt ℝ w p := by
    simp only [w, div_eq_mul_inv]
    exact hv.mul hInv
  have hratio (k : Index) : d4 w k p =
      w p * (d4 (fun q => Real.log (v q)) k p - d4 N k p / N p) := by
    have hder (i : Index) : d4 (fun q => (N q)⁻¹) i p =
        -(N p ^ 2)⁻¹ * d4 N i p := by
      unfold d4
      rw [show fderiv ℝ (fun q => (N q)⁻¹) p = _ from hNi.fderiv]
      simp [ContinuousLinearMap.comp_apply, mul_comm]
    simp only [w, div_eq_mul_inv]
    rw [d4_mul hv hInv, hder, d4_boundarySpatialVolume H, d4_boundaryLogVolume H]
    dsimp only [v]
    field_simp [hp.2.ne']
    ring
  rw [H.shiftVariationDivergence_logVolume, Finset.sum_div, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change d4 (fun q => w q * δV i q) i.succ p =
    w p * (d4 (δV i) i.succ p + δV i p * d4 (fun q => Real.log (v q)) i.succ p -
      d4 N i.succ p * δV i p / N p)
  rw [d4_mul hw (hδV i), hratio]
  ring

private theorem boundary_dot_smul (r : ℝ) (A B : Mat3) :
    dot3 (r • A) B = r * dot3 A B := by
  simp only [dot3, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem boundary_dot_smul_right (r : ℝ) (A B : Mat3) :
    dot3 A (r • B) = r * dot3 A B := by
  simp only [dot3, Matrix.smul_apply, smul_eq_mul, mul_left_comm (A _ _), Finset.mul_sum]

private theorem canonicalMomentum_boundaryPair {h : Mat3} (hp : h.PosDef)
    {γ : ℝ} (hγ : γ ≠ 0) (P B K : Mat3) (hK : K = canonicalSecondForm γ h P) :
    dot3 P B = (Real.sqrt h.det / γ) *
      (dot3 (h⁻¹ * K * h⁻¹) B - dot3 h⁻¹ K * dot3 h⁻¹ B) := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hv := (Real.sqrt_pos.mpr hp.det_pos).ne'
  have hHB := Matrix.mul_nonsing_inv h hu
  have hBH := Matrix.nonsing_inv_mul h hu
  have htr : dot3 h⁻¹ K = (h⁻¹ * K).trace := by
    rw [dot3_trace, (isHermitian_iff_isSymm.mp hp.1).inv.eq]
  have hP := normalizedMomentum_secondForm (P := P) hp γ
  change (γ / Real.sqrt h.det) • (h * P * h) =
    canonicalSecondForm γ h P -
      ((h⁻¹ * canonicalSecondForm γ h P).trace) • h at hP
  rw [← hK, ← htr] at hP
  have he : (γ / Real.sqrt h.det) • P =
      h⁻¹ * K * h⁻¹ - dot3 h⁻¹ K • h⁻¹ := by
    calc
      _ = h⁻¹ * ((γ / Real.sqrt h.det) • (h * P * h)) * h⁻¹ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc h⁻¹ (h * P) h,
          ← Matrix.mul_assoc h⁻¹ h P, hBH, Matrix.one_mul, Matrix.mul_assoc P h h⁻¹,
          hHB, Matrix.mul_one]
      _ = _ := by
        rw [hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          hBH, Matrix.one_mul]
  have hf := congrArg (fun A => dot3 A B) he
  simp only [dot3_sub_left, boundary_dot_smul] at hf
  rw [← hf]
  field_simp [hγ, hv]

/-- The frame expression for the Einstein–Hilbert time potential, together
with the scalar contribution `π δφ`. -/
def admTimePotential (γ : ℝ) (h : Four → Mat3) (N : Function4) (V : Axis → Function4)
    (δh : Four → Mat3) (δN : Function4) (δV : Axis → Function4)
    (π δφ : ℝ) (p : Four) : ℝ :=
  let g := admMetric h N V
  let Q := admFrame V
  let b := admFrameVariation h N δN δV δh
  let prefactor := -(boundarySpatialVolume h p / (γ * N p))
  prefactor *
    ((∑ i : Index, ∑ j : Index, (frameMetric g Q p)⁻¹ i j *
      frameCovariantVariation g Q b i p 0 j) -
      normalD V (fun q => contract (frameMetric g Q q)⁻¹ (b q)) p) + π * δφ

/-- The first parameter variation of the trace term and the spatial divergence
turn the frame expression for the time potential into canonical form. -/
theorem admTimePotential_eq_canonical
    {h : ℝ → Four → Mat3} {N : ℝ → Function4} {V : ℝ → Axis → Function4}
    {δh : Four → Mat3} {δN : Function4} {δV : Axis → Function4} {p : Four}
    (H : ∀ᶠ s in 𝓝 (0 : ℝ), RegularADM (h s) (N s) (V s) p)
    (hs : ∀ i j, ContDiffAt ℝ 2 (fun z : ℝ × Four => h z.1 z.2 i j) (0, p))
    (hV : ∀ i, ContDiffAt ℝ 2 (fun z : ℝ × Four => V z.1 i z.2) (0, p))
    (hδh : ∀ᶠ q in 𝓝 p, MatVariation (fun s => h s q) (δh q))
    (hδV : ∀ i, ∀ᶠ q in 𝓝 p, HasDerivAt (fun s => V s i q) (δV i q) 0)
    (hδN : HasDerivAt (fun s => N s p) (δN p) 0)
    (hδh' : ∀ i j, DifferentiableAt ℝ (fun q => δh q i j) p)
    (hδN' : DifferentiableAt ℝ δN p) (hδV' : ∀ i, DifferentiableAt ℝ (δV i) p)
    {γ : ℝ} (hγ : γ ≠ 0) (P : Mat3) (π δφ : ℝ)
    (hK : Matrix.of (secondForm (h 0) (N 0) (V 0) p) =
      canonicalSecondForm γ (h 0 p) P) :
    admTimePotential γ (h 0) (N 0) (V 0) δh δN δV π δφ p =
      canonicalTimeBoundaryDensity γ P (δh p) π δφ
        (deriv (fun s => boundarySpatialVolume (h s) p *
          boundaryMeanCurvature (h s) (N s) (V s) p) 0)
        (timeBoundaryShiftDensity (h 0) (N 0) δV) p := by
  have H₀ := H.self_of_nhds
  have hp := H₀.positive.self_of_nhds
  have hv := hδh.self_of_nhds.volume (isHermitian_iff_isSymm.mp hp.1.1) hp.1.det_pos
  have hθ := hasDerivAt_boundaryMeanCurvature H hs hV hδh hδV hδN hδh'
  have hE := (hv.mul hθ).deriv
  change deriv (fun s => boundarySpatialVolume (h s) p *
    boundaryMeanCurvature (h s) (N s) (V s) p) 0 = _ at hE
  have hcurv : Matrix.of (lapseCurvature (h 0) (V 0) p) =
      N 0 p • Matrix.of (secondForm (h 0) (N 0) (V 0) p) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, secondForm]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.2.ne']
  dsimp only [admTimePotential, canonicalTimeBoundaryDensity]
  rw [H₀.frameBoundaryContraction hδN' hδV' hδh', H₀.timeBoundaryShiftDensity_divergence hδV',
    hE, canonicalMomentum_boundaryPair hp.1 hγ _ _ _ hK, hcurv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, boundary_dot_smul, boundary_dot_smul_right]
  unfold boundaryMeanCurvature boundarySpatialVolume
  field_simp [hγ, hp.2.ne']
  ring

end QG.Scalar.Geometry.ADM
