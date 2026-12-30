import QG.Scalar.Laboratory.Communication.Controllers.ChargeFit
import QG.Scalar.Integration.Calibration.RegisteredCalibrationFactors
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Ordinary spatial translation equivariance transports the same sharp
radial events through the selected projection and to the true charge. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {c : Constants} {x : Realized c}

private abbrev spatialPhase (x : Realized c) (y : Space3) : Op x.H :=
  x.F.charge.bounded (character c.hbar (0, y))

/-- The prescribed product from field to spectral coordinates commutes
with every ordinary spatial translation. -/
theorem assigned_spatialPhase {f : Factors x} (hA : Assigned x f) (y : Space3) (v : x.H.E) :
    x.energyMap (x.J (spatialPhase x y v)) =
      spatialPhase x y (x.energyMap (x.J v)) := by
  have hV (V : Unitary x.H x.H) (h : x.θ.boundary.symmetry.equivariant V) (z : x.H.E) :
      V (spatialPhase x y z) = spatialPhase x y (V z) := h.2.2.2.1 y z
  have hClock (z : x.H.E) :
      f.clockRotation.symm (spatialPhase x y z) = spatialPhase x y (f.clockRotation.symm z) := by
    apply f.clockRotation.injective
    rw [LinearIsometryEquiv.apply_symm_apply, hV _ (f.symmetries _ (by simp)),
      LinearIsometryEquiv.apply_symm_apply]
  simp only [QG.Scalar.Integration.registeredSpectralProduct_eq hA, QG.Scalar.Integration.registeredSpectralProduct,
    LinearIsometryEquiv.trans_apply, hV f.emission (f.symmetries _ (by simp)),
    hV f.occupied (f.symmetries _ (by simp)), hClock, hV f.binding (f.symmetries _ (by simp)),
    hV f.placement (f.symmetries _ (by simp)), hV f.regular (f.symmetries _ (by simp)),
    hV f.radial (f.symmetries _ (by simp))]

private def spaceSpectrum (x : Realized c) : Spectral x.H Space3 :=
  (marginal x.F.charge measurable_snd).spectral

private theorem spatial_charFun (v : x.H.E) (t : Space3) :
    charFun ((spaceSpectrum x).law v) t = ⟪v, spatialPhase x ((-c.hbar) • t) v⟫_ℂ := by
  let f : Space3 → ℂ := fun p => Complex.exp ((↑⟪p,t⟫_ℝ : ℂ) * Complex.I)
  have hf : IsBoundedBorel f := by
    refine ⟨by unfold f; fun_prop, 1, fun p => ?_⟩
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have heq : f ∘ (Prod.snd : Four → Space3) =
      character c.hbar (0, (-c.hbar) • t) := by
    funext p
    dsimp [f, character]
    simp only [zero_mul, zero_sub, real_inner_smul_left, neg_mul, neg_neg]
    rw [mul_div_cancel_left₀ _ c.quantum.ne', real_inner_comm p.2 t, mul_comm _ Complex.I]
  calc
    _ = ⟪v, (spaceSpectrum x).bounded f v⟫_ℂ := (boundedDiag _ hf v).symm
    _ = _ := by rw [spaceSpectrum, marginalBounded _ measurable_snd hf, heq]

private theorem spatial_event_intertwines (V : Unitary x.H x.H)
    (hV : ∀ y v, V (spatialPhase x y v) = spatialPhase x y (V v))
    {A : Set Space3} (hA : MeasurableSet A) (v : x.H.E) :
    V (x.F.charge.P (Prod.snd ⁻¹' A) v) = x.F.charge.P (Prod.snd ⁻¹' A) (V v) := by
  let S := spaceSpectrum x
  have hLaw : ∀ z, S.law (V z) = S.law z := by
    intro z
    let := S.finite (V z)
    let := S.finite z
    apply Measure.ext_of_charFun
    funext t
    rw [spatial_charFun, spatial_charFun, ← hV, V.inner_map_map]
  change V (S.P A v) = S.P A (V v)
  rw [← boundedInd S hA]
  exact (transferBounded hLaw (indBB hA) v).symm

theorem measurable_radialBand (R : ℝ) : MeasurableSet (radialBand R) :=
  measurable_snd.norm measurableSet_Iic

/-- The assigned composition takes the ordinary radial event into the
same event in spectral coordinates. -/
theorem assigned_radialCut {f : Factors x} (hA : Assigned x f) (R : ℝ) (v : x.H.E) :
    x.energyMap (x.J (x.F.charge.P (radialBand R) v)) =
      x.F.charge.P (radialBand R) (x.energyMap (x.J v)) := by
  have hA' : MeasurableSet {p : Space3 | ‖p‖ ≤ R} := measurable_id.norm measurableSet_Iic
  exact spatial_event_intertwines (x.J.trans x.energyMap) (assigned_spatialPhase hA) hA' v

/-- Sharp radial support is tested on the same ordinary sector waves. -/
theorem freeRadialCut_iff_wave (R : ℝ) (v : x.H.E) :
    x.F.charge.P (radialBand R) v = v ↔
      ∀ n, ∀ᵐ k : Shell n ∂volume, R < ‖(freeTotal c.hbar k).2‖ → x.F.wave n v k = 0 := by
  constructor
  · intro hv n
    filter_upwards [x.F.particles _ (measurable_radialBand R) n v] with k hk h
    rwa [hv, ite_eq_right (show freeTotal c.hbar k ∉ radialBand R from h.not_ge)] at hk
  · intro hv
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    apply S.ext
    intro n
    change x.F.wave n (x.F.charge.P (radialBand R) v) =ᵐ[volume] x.F.wave n v
    filter_upwards [x.F.particles _ (measurable_radialBand R) n v, hv n] with k hk hv
    rw [hk]
    by_cases h : ‖(freeTotal c.hbar k).2‖ ≤ R
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (hv (lt_of_not_ge h)).symm

/-- The existing selector restricts every projected vector to the
ordinary momentum radius c.mass. -/
theorem labels_selected_radialCut {j : ℕ} (D : Labels x j) (v : x.H.E) :
    x.F.charge.P (radialBand c.mass) (D.U v) = D.U v := by
  apply (freeRadialCut_iff_wave c.mass _).mpr
  intro n
  filter_upwards [D.selects n v] with k hk h
  funext a
  have hm : ¬ multiplier c j k a := fun hM => h.not_ge hM.choose_spec.2.2.2.2.2
  rw [hk a, ite_eq_right hm]
  rfl

/-- The physical column x.J v has the radial graph bound supplied by the
sharp ordinary support of v, using the assigned maps and actual charge. -/
theorem trueRadialMomentum_of_assigned_freeSupport {f : Factors x} (hA : Assigned x f)
    {R : ℝ} (hR : 0 ≤ R) {v : x.H.E} (hv : x.F.charge.P (radialBand R) v = v) :
    ∃ p, Graph (trueRadialMomentum x) (x.J v) p ∧ ‖p‖ ≤ R * ‖v‖ := by
  have h := (assigned_radialCut hA R v).symm
  rw [hv] at h
  obtain ⟨p, hp, hb⟩ := trueRadialMomentum_of_spectral_support hR h
  exact ⟨p, hp, by simpa only [LinearIsometryEquiv.norm_map] using hb⟩

/-- The selected projected packet gives a bounded radial graph from
the whole incident Hilbert space, uniformly over the clock and columns. -/
theorem projected_trueRadialMomentum {w : Field x} {ι : Type} {A : OscFrame w ι} {j : ℕ}
    {ε : ℝ} {f : Factors x} (U : Canonical.Timing.StockBand A j ε) (hA : Assigned x f)
    (v : x.H.E) :
    ∃ p, Graph (trueRadialMomentum x) (x.J (U.P v)) p ∧ ‖p‖ ≤ c.mass * ‖v‖ := by
  have hLabel : U.labels.U (U.P v) = U.P v := (Canonical.Timing.onBand U v).1
  have hCut := labels_selected_radialCut U.labels (U.P v)
  rw [hLabel] at hCut
  have hMass : 0 ≤ c.mass := Real.sqrt_nonneg _
  obtain ⟨p, hp, hb⟩ := trueRadialMomentum_of_assigned_freeSupport hA hMass hCut
  have hP : IsStarProjection U.P := ⟨U.support.2.1, U.support.1⟩
  have hv := (U.P.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hP.norm_le)
  exact ⟨p, hp, hb.trans (mul_le_mul_of_nonneg_left hv hMass)⟩

/-- A self-adjoint clock projection commuting with all spatial shifts
also commutes with every sharp radial event. -/
theorem clockProjection_radialCut {w : Field x} {ι : Type} {A : OscFrame w ι} {j : ℕ}
    {ε : ℝ} (U : Canonical.Timing.StockBand A j ε) (R : ℝ) (v : x.H.E) :
    U.P (x.F.charge.P (radialBand R) v) = x.F.charge.P (radialBand R) (U.P v) := by
  have hP : IsStarProjection U.P := ⟨U.support.2.1, U.support.1⟩
  obtain ⟨Z, hZ, hPZ⟩ := isStarProjection_iff_eq_starProjection.mp hP
  have hPhase (y : Space3) (v : x.H.E) :
      Z.starProjection (spatialPhase x y v) = spatialPhase x y (Z.starProjection v) := by
    have hLen : c.length ≠ 0 := (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)).ne'
    have h := (U.support.2.2.2.2.1 (c.length⁻¹ • y)).eq
    have he : shiftOrigin x 1 (c.length⁻¹ • y) = spatialPhase x y := by
      rw [shiftOrigin, one_mul, smul_smul, mul_inv_cancel₀ hLen, one_smul]
    rw [he, hPZ] at h
    exact DFunLike.congr_fun h v
  have hReflection (y : Space3) (v : x.H.E) :
      Z.reflection (spatialPhase x y v) = spatialPhase x y (Z.reflection v) := by
    simp only [Submodule.reflection_apply, map_sub, map_nsmul, hPhase]
  have hA : MeasurableSet {p : Space3 | ‖p‖ ≤ R} := measurable_id.norm measurableSet_Iic
  have h := spatial_event_intertwines Z.reflection hReflection hA v
  change Z.reflection (x.F.charge.P (radialBand R) v) =
    x.F.charge.P (radialBand R) (Z.reflection v) at h
  rw [hPZ]
  simp only [Submodule.reflection_apply, map_sub, map_nsmul, sub_left_inj] at h
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at h
  exact smul_right_injective x.H.E (by norm_num : (2 : ℂ) ≠ 0) h

end QG.Scalar.Measurements.Laboratory
