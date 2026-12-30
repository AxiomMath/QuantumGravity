import QG.Scalar.Geometry.CalibrationNative.NativeStageOverlapRegularity
import QG.Scalar.Geometry.CalibrationNative.NeighbouringActivation

/-! Order-six radial overlap and ratio regularity at positive dilations. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open QG.ScalarModel QG.Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule r units)
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Canonical.ClockMargins (neighbouring)
open NativeAperture NativeRadialRatio NativeMeshSmooth Dirichlet
open private dilatedEnergy_eq_weighted dilatedEnergy_inv dilatedEnergy_sub
  from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private dilatedEnergy_scalarOnly from QG.Scalar.Geometry.Radial.Evolution.RadialPhaseSixStagePlacement

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

private theorem dilate_fourier_bound_of_pos {L : ℝ} (hL : 0 < L)
    {m : ℕ} {y : Amp} (hy : X m y) :
    X m (dilate L y) ∧ xNorm m (dilate L y) ≤ (max 1 L⁻¹) ^ m * xNorm m y := by
  let B := max 1 L⁻¹
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  let w (k : Space3) := bracket (L⁻¹ • k) ^ m
  have hw : Measurable w := by dsimp [w, bracket]; fun_prop
  have hInv : L⁻¹ ≤ B := le_max_right _ _
  have hBracket (k : Space3) : 0 ≤ ScalarModel.bracket k := Real.sqrt_nonneg _
  have hSq (k : Space3) : ScalarModel.bracket k ^ 2 = 1 + ‖k‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hb (k : Space3) : |w k| ≤ B ^ m * bracket k ^ m := by
    have hb' : bracket (L⁻¹ • k) ≤ B * bracket k := by
      apply (sq_le_sq₀ (hBracket _) (mul_nonneg hB₀ (hBracket k))).mp
      rw [mul_pow, hSq (L⁻¹ • k), hSq k, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
        mul_pow]
      have hh := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr hL.le) hInv 2) (sq_nonneg ‖k‖)
      have hone : 1 ≤ B ^ 2 := one_le_pow₀ hB
      nlinarith only [hh, hone]
    change |ScalarModel.bracket (L⁻¹ • k) ^ m| ≤ _
    rw [abs_of_nonneg (pow_nonneg (hBracket _) _), ← mul_pow]
    exact pow_le_pow_left₀ (hBracket _) hb' _
  have he : xWeight m (dilate L y) = dilate L (weightedAmp y w) := by
    funext k i
    simp only [xWeight, weightedAmp, Pi.smul_apply, dilate, w, smul_smul, inv_mul_cancel₀ hL.ne',
      one_smul, Complex.real_smul]
    ring
  obtain ⟨hv, hn⟩ := weighted_amplitude_of_X hy hw hb
  refine ⟨?_, ?_⟩
  · change Amplitude (xWeight m (dilate L y))
    rw [he]
    exact dilate_valid hL hv
  · simpa only [xNorm, he, normAmp, dilate_pair hL] using hn

/-- Positive physical energy dilation preserves every Fourier energy order. -/
theorem dilatedEnergy_X_of_pos {L : ℝ} (hL : 0 < L)
    {m : ℕ} {y : Amp} (hy : X m y) :
    X m (dilatedEnergy L y) ∧
      xNorm m (dilatedEnergy L y) ≤ Real.sqrt L * (max 1 L⁻¹) ^ m * xNorm m y := by
  obtain ⟨hD, hN⟩ := dilate_fourier_bound_of_pos hL hy
  rw [dilatedEnergy_eq_weighted hL]
  refine ⟨x_smul _ hD, ?_⟩
  rw [xNorm_smul _ hD, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hN (Real.sqrt_nonneg _)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- Physical overlap implies overlap on the actual inverse dilation. The
norm loss is explicit for every positive ratio. -/
theorem continuation_inverse_dilated_overlap_of_pos
    (A : Canonical.BH.Continuation g J) (t : ℝ)
    {L : ℝ} (hL : 0 < L) {u : Amp} (hu : SmoothEnergy u)
    {m : ℕ} {d : ℝ}
    (hNear : xNorm m (u - toEnergy units (scalar (L • dilate L (toAmp units (A.y t))))) <
      d / (Real.sqrt L⁻¹ * (max 1 L) ^ m)) :
    SmoothEnergy (dilatedEnergy L⁻¹ u) ∧ xNorm m (dilatedEnergy L⁻¹ u - A.y t) < d := by
  have hLi := inv_pos.mpr hL
  have hs : SmoothEnergy (dilatedEnergy L⁻¹ u) := fun j => (dilatedEnergy_X_of_pos hLi (hu j)).1
  have hn : dilatedEnergy L⁻¹ u - A.y t = dilatedEnergy L⁻¹ (u - dilatedEnergy L (A.y t)) := by
    have he := dilatedEnergy_inv hLi (A.y t)
    rw [inv_inv] at he
    rw [dilatedEnergy_sub, he]
  have he := native_scalarEnergy_eq_dilated hL (A.lift t).1
  rw [xNorm_eq_of_ae m ((EventuallyEq.rfl (f := u)).sub he)] at hNear
  have hdiff : X m (u - dilatedEnergy L (A.y t)) :=
    x_sub (hu m) (dilatedEnergy_X_of_pos hL ((A.lift t).2.1 m)).1
  have hPrice : 0 < Real.sqrt L⁻¹ * (max 1 L) ^ m :=
    mul_pos (Real.sqrt_pos.2 hLi) (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
  refine ⟨hs, ?_⟩
  rw [hn]
  apply ((dilatedEnergy_X_of_pos hLi hdiff).2).trans_lt
  rw [inv_inv, mul_comm]
  exact (lt_div_iff₀ hPrice).mp hNear

/-- The lower and upper dilation bounds on a fixed neighbouring list. -/
theorem neighbouring_ratio_bounds {w j : ℕ} {R : ℝ} (h : neighbouring w R j) :
    R / r j ∈ Icc ((4 * r w)⁻¹ : ℝ) (4 * r w) := by
  have hj : 0 < r j := by unfold r; positivity
  have hw : 0 < 4 * r w := by unfold r; positivity
  constructor
  · rw [le_div_iff₀ hj, ← one_div, div_mul_eq_mul_div, one_mul, div_le_iff₀ hw]
    simpa only [mul_comm R] using (NeighbouringActivation.neighbouring_radius h).2
  · rw [div_le_iff₀ hj]
    simpa only [mul_comm (r j)] using (div_le_iff₀ hw).mp (NeighbouringActivation.neighbouring_radius h).1

/-- On the open order-six overlap, stage validity supplies the installed
regular radial solve. The selected transported solve agrees in the
three quantities needed by the ratio: ADM mass, positive-radius
conformal trace and angular curvature. The radius is the original
stage's outer root. -/
theorem continuation_native_ratio_contDiffAt_of_positive_inverse_overlap
    (A : Canonical.BH.Continuation g J) (t : ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b)
    {B : ℕ → ℝ} (chart : onBranch (A.y t) (A.a t) 6 b B (A.solve t)) :
    ∃ ε > (0 : ℝ), ∀ {s : Schedule} {j : ℕ} (S : Stage s j), S.valid →
      ∀ {L : ℝ}, 0 < L → ∀ {I : Set (Coeff S)}, IsOpen I →
        (∀ p ∈ I, amplitude S p ∈ S.tube ∧
          xNorm 6 (dilatedEnergy L⁻¹ (toEnergy units (datum S p)) - A.y t) < ε) →
        ∀ p ∈ I, ContDiffAt ℝ (↑k + 1) (ratio S) p := by
  obtain ⟨r₁, hr₁, hADM⟩ := continuation_selected_native_ADM_plane A t (k + 2) hb chart
  obtain ⟨r₂, hr₂, hTraces⟩ := continuation_selected_native_trace_plane_order A t (k + 2) hb chart
  obtain ⟨r₃, hr₃, hSelected⟩ := continuation_selected_radialSolve_of_inverse_overlap A t hb chart
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro s j S hValid L hLp I hI hChart
  obtain ⟨_, lower, hl, _, _, hLaw⟩ := hValid
  let Y (p : Coeff S) := dilatedEnergy L⁻¹ (toEnergy units (datum S p))
  let a (p : Coeff S) := dilatedSolve L (A.solve t) (toEnergy units (datum S p))
  let ψ (p : Coeff S) := radialFourthRoot (a p)
  have hScalar (p : Coeff S) : ScalarOnly (toEnergy units (datum S p)) :=
    scalarOnly_spherical_energy _
  have hRadial (p : Coeff S) : radialScalar (datum S p) := spherical_is_radial _
  have hSmooth (p : Coeff S) : SmoothEnergy (toEnergy units (datum S p)) :=
    stage_radialData_smoothEnergy S (amplitude_valid S p)
  have hData (p : Coeff S) : SmoothEnergy (Y p) ∧ ScalarOnly (Y p) :=
    ⟨fun m => (dilatedEnergy_X_of_pos (inv_pos.mpr hLp) (hSmooth p m)).1,
      dilatedEnergy_scalarOnly (inv_ne_zero hLp.ne') (hScalar p)⟩
  have hAperture (p : Coeff S) (hp : p ∈ I) : 0 < aperture S p :=
    hl.trans_le (hLaw _ (hChart p hp).1).2.2.2.1
  have hCoordinates : ContDiffOn ℝ (k + 2 : ℕ) (fun p => coordinates 6 (Y p)) I := fun p hp =>
    (mesh_coordinates_contDiffAt S p (hAperture p hp) (inv_pos.mpr hLp) 6 (k + 2)).contDiffWithinAt
  have hInstalled (p : Coeff S) (hp : p ∈ I) :
      regularSolve (datum S p) (S.solve (datum S p)) (conformalTrace S p) ∧ 0 < adm S p := by
    have h := hLaw _ (hChart p hp).1
    exact ⟨h.2.2.2.2.1, hl.trans_le h.2.2.2.2.2.1⟩
  have hSolve (p : Coeff S) (hp : p ∈ I) :
      radialScalar (datum S p) ∧ regularSolve (datum S p) (a p) (ψ p) :=
    ⟨hRadial p, hSelected hLp (hRadial p) (hScalar p) (hSmooth p) (hData p).1
      ((hChart p hp).2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hAgree (p : Coeff S) (hp : p ∈ I) :=
    regularSolve_radial_observables_eq (hInstalled p hp).1 (hSolve p hp).2 (hScalar p) (hRadial p)
  have hAdm : ContDiffOn ℝ (k + 2 : ℕ) (adm S) I := by
    apply (hADM (datum S) (fun _ => L) ψ contDiffOn_const (fun _ _ => hLp) hSolve
      (fun p hp => ⟨(hData p).1, (hData p).2, (hChart p hp).2.trans_le (min_le_left _ _)⟩)
      hCoordinates).congr
    exact fun p hp => (hAgree p hp).2.1
  have hEnergy (m : ℕ) : ContDiffOn ℝ ∞ (fun p => coordinates m (toEnergy units (datum S p))) I := by
    apply contDiffOn_infty.mpr
    intro n p hp
    have h := (mesh_coordinates_contDiffAt S p (hAperture p hp)
      (D := 1) one_pos m n).contDiffWithinAt (s := I)
    simpa only [show ∀ u : Amp, dilatedEnergy 1 u = u by intro u; ext x i; simp [dilatedEnergy]] using h
  obtain ⟨hTrace, hCurvature⟩ := hTraces hI (datum S) ψ hLp hSolve
    (fun p hp => ⟨(hData p).1, (hData p).2,
      (hChart p hp).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩) hCoordinates hEnergy
  have hConformal : ContDiffOn ℝ (k + 2 : ℕ) (Function.uncurry (conformalTrace S)) (I ×ˢ Ioi 0) :=
    hTrace.congr fun p hp => (hAgree p.1 hp.1).1 (mem_Ici.mpr (mem_Ioi.mp hp.2).le)
  have hCurv : ContDiffOn ℝ (↑k + 1) (curvatureTrace S) (I ×ˢ Ioi 0) :=
    (hCurvature.of_le (by exact_mod_cast Nat.le_succ (k + 1))).congr
      fun p hp => (hAgree p.1 hp.1).2.2 hp.2
  intro p hp
  have hReg : ∀ᶠ c in 𝓝 p,
      regularSolve (datum S c) (S.solve (datum S c)) (conformalTrace S c) ∧ 0 < adm S c :=
    Filter.Eventually.mono (hI.mem_nhds hp) fun c hc => hInstalled c hc
  have hRadius : 0 < radius S p :=
    (regularSolve_outerSixSphere (hInstalled p hp).1 (hInstalled p hp).2).1.1.1
  have hN : I ×ˢ Ioi (0 : ℝ) ∈ 𝓝 (p, radius S p) :=
    (hI.prod isOpen_Ioi).mem_nhds ⟨hp, hRadius⟩
  have hn : ((k + 2 : ℕ) : ℕ∞ω) = ↑k + 2 := by exact_mod_cast rfl
  have hm := hAdm.contDiffAt (hI.mem_nhds hp)
  have hψ := hConformal.contDiffAt hN
  rw [hn] at hm hψ
  exact (ratio_contDiffAt_and_norm_le S p k (hAperture p hp) hReg hm hψ
    (hCurv.contDiffAt hN)).1

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
