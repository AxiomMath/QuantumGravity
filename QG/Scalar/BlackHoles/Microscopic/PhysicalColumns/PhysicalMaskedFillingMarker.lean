import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerFamily
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingCutGraph

/-! The copy-true flat marker on the same Cartesian test as the filling. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Scalar.Laboratory
open scoped Classical ENNReal FourierTransform SchwartzMap

namespace QG.Scalar.Microscopic.PhysicalMaskedFillingMarker

open PhysicalMaskedFillingCutGraph (length_pos)
open PhysicalFillingExterior (positionCoefficient exteriorMass exteriorShell test_exteriorMass)
open PhysicalFillingRestored (integrable_of_energy)
open FlatMarkerExterior (flatComoving_ball_exterior_rapid)
open FlatMarkerComoving (flatComoving)
open FlatMarkerPhysical (coefficient coefficient_support physical)
open PhysicalCopyTrueMarker (scalarSpin referenceScale referenceRadius referenceScale_eq
  positionConstants positionRadiusScale dilation_bounds nearestScale_bounds)
open PhysicalFourierRepresentative (physicalPosition physicalPosition_integral physicalPosition_exterior radiusScale)
open QG.Scalar.Binding (vacancyScalarSector vacancyScalarSpin)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open private toShell from QG.Canonical.RadialDelay
open private marker_leg_norm_le from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerCollar
open private position_unshifted from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerPosition
open private eventual_reference from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarkerInterior

variable {c : Constants} (x : Realized c)

theorem marker_energy {q : ℕ} (hB : PhysicalFillingGeometry.Bands q) {τ : ℝ}
    (hτ : τ ≤ 1/8) {v : x.H.E}
    (hv : x.F.wave 3 v =ᵐ[volume] coefficient c hB.pos τ)
    (hz : ∀ n, n ≠ 3 → x.F.wave n v =ᵐ[volume] 0)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹) :
    BodyPlacement.Supported x v (fun n k _ =>
      n = 3 ∧ Body.energy c k ≤ 3 * (PhysicalFillingGeometry.scale q)^(-2/5:ℝ)) := by
  intro n
  by_cases hn : n = 3
  · subst n
    filter_upwards [hv] with k hk σ hne
    have hp := (coefficient_support c hB.pos hτ (le_refl (1 : ℝ)) hw (by rwa [← hk])).2.2
    refine ⟨rfl, ?_⟩
    unfold Body.energy
    calc
      _ ≤ ∑ _ : Fin 3, (PhysicalFillingGeometry.scale q)^(-2/5:ℝ) :=
        Finset.sum_le_sum fun i _ => (hB.separates _ (PhysicalFillingGeometry.markerWindow_subset q (hp i))).le
      _ = _ := by simp
  · filter_upwards [hz n hn] with k hk σ hne
    exact (hne (by rw [hk]; rfl)).elim

/-- A rapid tail for the literal unshifted marker, at an arbitrary fixed
positive fraction of the mass. It uses the same Fourier representative as
the canonical filling test. -/
theorem eventually_marker_test {τ β : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1/8)
    (hβ : 0 < β) (N : ℕ) :
    ∀ᶠ m : ℝ in atTop, ∀ q : ℕ, ∀ hB : PhysicalFillingGeometry.Bands q,
      PhysicalFillingGeometry.scale q = BodyPlacement.nearestScale m →
      ∀ v : x.H.E, x.F.wave 3 v =ᵐ[volume] coefficient c hB.pos τ →
      (∀ n, n ≠ 3 → x.F.wave n v =ᵐ[volume] 0) →
      ‖test x (length_pos x) (β*m) 3 v‖ ≤ m ^ (-(N:ℝ)) := by
  let d := β / (32 * Real.pi)
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨C, hC, hTail⟩ := flatComoving_ball_exterior_rapid hτ hτ' hd (2*N+1)
  filter_upwards [eventual_reference hTail, nearestScale_bounds,
    eventually_ge_atTop (max 1 C)] with m hFar hNear hm q hB he v hwave hzero
  obtain ⟨ha, hρ, hw, hTail⟩ := hFar q he
  have hm₁ : 1 ≤ m := (le_max_left _ _).trans hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm₁
  have hCₘ : C ≤ m := (le_max_right _ _).trans hm
  have hA₀ : 0 < referenceScale q := zero_lt_one.trans_le ha
  have hLo : m ≤ referenceScale q := by rw [referenceScale_eq, he]; linarith [hNear.1]
  have hHi : referenceScale q ≤ 32*m := by rw [referenceScale_eq, he]; linarith [hNear.2]
  have hRadius : d ≤ radiusScale (positionConstants c hB.pos) * (β*m) := by
    rw [positionRadiusScale]
    have h : d ≤ 4 / (2 * Real.pi * (32*m)) * (β*m) := by
      dsimp [d]
      field_simp [hm₀.ne', Real.pi_ne_zero]
      linarith
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      _ ≤ 4 / (2 * Real.pi * referenceScale q) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        gcongr
      _ ≤ _ := div_le_div_of_nonneg_right (dilation_bounds hB.pos).1 (by positivity)
  let g := 𝓕⁻ (flatComoving ha hρ hw)
  let w := physicalPosition (n := 3) (positionConstants c hB.pos) (⇑g)
  have hPos (σ : Spins 3) :
      positionCoefficient x 3 v σ = if σ = scalarSpin then w else 0 := by
    have hW :
        positionCoefficient x 3 v σ =
          physicalPosition c (𝓕⁻ ((fun k => coefficient c hB.pos τ k σ) ∘ toShell)) := by
      funext y
      change physicalPosition c (𝓕⁻ ((fun k : Shell 3 => x.F.wave 3 v k σ) ∘ toShell)) y = _
      simp only [physicalPosition_integral]
      congr 1
      apply integral_congr_ae
      filter_upwards [hwave] with k hk
      rw [hk]
    rw [hW]
    by_cases hs : σ = scalarSpin
    · subst σ
      rw [ite_eq_left rfl]
      exact position_unshifted c hB.pos ha hρ hw
    · rw [ite_eq_right hs]
      funext y
      rw [physicalPosition_integral]
      have hs' : σ ≠ vacancyScalarSpin 3 := hs
      simp [FlatMarkerPhysical.coefficient, physical, vacancyScalarSector, hs']
  have hEnergy := marker_energy x hB hτ' hwave hzero hw.le
  have hInt (σ : Spins 3) : Integrable (fun k => x.F.wave 3 v k σ) :=
    integrable_of_energy x ((hEnergy 3).mono fun _ hk s hs => (hk s hs).2) σ
  have hMass := test_exteriorMass x (length_pos x) 3 (β*m) v hInt
  rw [mul_comm c.length, mul_div_cancel_right₀ _ (length_pos x).ne'] at hMass
  have hG : Integrable (fun p => ‖g p‖ ^ 2) :=
    (memLp_two_iff_integrable_sq g.continuous.aestronglyMeasurable.norm).mp (g.memLp 2).norm
  have hSub : {p : OneDateMarkerCartesian | ∃ j,
      radiusScale (positionConstants c hB.pos) * (β*m) ≤ ‖toShell p j‖} ⊆
      {p : OneDateMarkerCartesian | d ≤ ‖p‖} := by
    rintro p ⟨j,hj⟩
    exact hRadius.trans (hj.trans (marker_leg_norm_le p j))
  apply (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg hm₀.le _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [hMass, exteriorMass, Finset.sum_eq_single scalarSpin, hPos scalarSpin, ite_eq_left rfl]
  · change (∫⁻ y : Shell 3 in {y | ∃ j, β*m ≤ ‖y j‖},
      ENNReal.ofReal (‖physicalPosition (positionConstants c hB.pos) (⇑g) y‖ ^ 2)) ≤ _
    rw [physicalPosition_exterior _ g.continuous.measurable]
    refine (lintegral_mono_set hSub).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hG.integrableOn
      (Eventually.of_forall fun p => sq_nonneg ‖g p‖)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C * referenceScale q ^ (-((2*N+1 : ℕ) : ℝ)) := hTail
      _ ≤ m * m ^ (-((2*N+1 : ℕ) : ℝ)) := mul_le_mul hCₘ
        (Real.rpow_le_rpow_of_nonpos hm₀ hLo (neg_nonpos.mpr (Nat.cast_nonneg _))) (by positivity) hm₀.le
      _ = _ := by
        nth_rw 1 [← Real.rpow_one m]
        rw [← Real.rpow_add hm₀, ← Real.rpow_mul_natCast hm₀.le]
        congr 1
        push_cast
        ring
  · intro σ _ hs
    simp [hPos σ, hs]
  · simp

end QG.Scalar.Microscopic.PhysicalMaskedFillingMarker
