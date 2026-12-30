import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsNativeMargin

/-! The exact prepared native centre reaches any fixed positive free-chart margin. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.RegularFlow
  QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open ScalarModel.BH (Schedule active r units)

open private active_ratio real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private amplitude_translated normAmp_translate_exact project_sub from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 900000

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem native_centre_normAmp_le (A : Continuation g J) (t R : ℝ) (j : ℕ)
    (hR : active R j) (a : Space3) :
    normAmp (DS.translate a (native R j (A.y t))) ≤ 4 * normAmp (toAmp units (A.y t)) := by
  let L := R / r j
  let w := toAmp units (A.y t)
  have hL := active_ratio R j hR
  have hLpos : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1
  have hw : Amplitude w := (A.lift t).2.2.1
  rw [normAmp_translate_exact]
  change normAmp (L • dilate L w) ≤ _
  have hd := dilate_valid hLpos hw
  have hEq : normAmp (L • dilate L w) = L * normAmp w := by
    rw [← ampLp_norm (real_amplitude_smul L hd)]
    have hCoeff : (L • dilate L w : Amp) = (L : ℂ) • dilate L w := by
      funext k i
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [hCoeff, ampLp_smul L hd, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hLpos.le, ampLp_norm hd]
    simp only [normAmp, dilate_pair hLpos]
  rw [hEq]
  exact mul_le_mul_of_nonneg_right hL.2 (Real.sqrt_nonneg _)

/-- A perturbation of the native reference costs its full ordinary
Fourier Lebesgue distance through the installed mesh. The estimate
includes both scalar and transverse-traceless perturbations. -/
theorem regularEnergyPrepared_native_mesh_increment {s : Schedule} {j : ℕ} (S : Stage s j)
    {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) (a : Space3) :
    let p := WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (DS.translate a z))
    normAmp (S.project (S.modes.vector p) - DS.translate a w) ≤
      normAmp (z-w) + normAmp (S.project (DS.translate a w) - DS.translate a w) := by
  intro p
  let u := DS.translate a z
  let v := DS.translate a w
  have hu : Amplitude u := amplitude_translated hz a
  have hv : Amplitude v := amplitude_translated hw a
  have hProject : S.project (S.modes.vector p) = S.project u :=
    regularMesh_project_modes S.modes S.mesh u
  rw [hProject]
  change normAmp (S.project u - v) ≤ normAmp (z-w) + normAmp (S.project v - v)
  have hLeft := amplitude_sub (stage_project_amplitude S u) (stage_project_amplitude S v)
  have hRight := amplitude_sub (stage_project_amplitude S v) hv
  have hSum : (S.project u - S.project v) + (S.project v - v) = S.project u - v := by abel
  have hT := norm_add_le (ampLp (S.project u - S.project v)) (ampLp (S.project v - v))
  rw [← ampLp_add hLeft hRight, hSum, ampLp_norm (amplitude_sub (stage_project_amplitude S u) hv),
    ampLp_norm hLeft, ampLp_norm hRight, ← project_sub S hu hv] at hT
  have hDifference : u-v = DS.translate a (z-w) := by
    funext k
    exact (smul_sub _ _ _).symm
  exact hT.trans (add_le_add
    ((S.normControl _ (amplitude_sub hu hv)).trans_eq (by rw [hDifference, normAmp_translate_exact]))
    le_rfl)

/-- At fixed entrance date, fixed annulus and fixed translation bound, the
exact inverse-sheared, tapered and inverse-dilated native mesh
lies within any prescribed positive order-six distance of the physical
translated entrance on the stated full amplitude neighborhood, uniformly
over active ratios and translations. -/
theorem regularEnergyPrepared_native_full_eventual_margin (A : Continuation g J) (t : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j)
    (hNative : ∀ j z, (S j).project z = nativeRadialPhysicalProject s j z)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ R, active R j → ∀ a : Space3, ‖a‖ ≤ T →
      ∀ z : Amp, Amplitude z → normAmp (z - native R j (A.y t)) ≤ 1 / s.band j ^ (9 : ℕ) →
      let L := R / r j
      let p := WithLp.toLp 2 (fun i => pairAmp ((S j).modes.b i) (DS.translate a z))
      let y := dilatedEnergy L⁻¹ (regularEnergyInverseShearPrepare (S j)
        (regularEnergyAnnularInverse D) ((S j).project ((S j).modes.vector p)))
      xNorm 6 (y - DS.translate (L⁻¹ • a) (A.y t)) < ε := by
  obtain ⟨E₀, hE₀, j₀, hMesh⟩ :=
    regularEnergyPrepared_native_centre_meshError A (I := {t}) isCompact_singleton s
      (p := 9) (by decide)
  let E := E₀ + 1
  have hE : 0 ≤ E := add_nonneg hE₀ zero_le_one
  let H := 2 * 4 ^ (6 : ℕ) * (Real.sqrt (1+hi^2) ^ (6 : ℕ) * Real.sqrt (units.hbar * hi))
  let N := 4 * normAmp (toAmp units (A.y t))
  let K := (12 / units.hbar) * ‖D.form‖ * (E + 2*N)
  let F := 2 * 4 ^ (6 : ℕ) * (2 ^ (6 : ℕ) * Real.sqrt units.hbar)
  let B := (F+H*K)*E + (2*4^(6:ℕ))*2*(2*4^(7:ℕ)*xNorm 7 (A.y t))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK : 0 ≤ K := by dsimp [K, N, normAmp]; positivity [units.quantum]
  have hF : 0 ≤ F := by dsimp [F]; positivity [units.quantum]
  have hB : 0 ≤ B := by dsimp [B, xNorm, normAmp]; positivity
  have hThreshold := (s.slow s.band (by simp)).1.eventually_ge_atTop (max T (B/ε+1))
  filter_upwards [eventually_ge_atTop j₀, hThreshold] with j hj₀ hj R hR a ha z hz hNear
  intro L p y
  let w := DS.translate a (native R j (A.y t))
  let b := s.band j
  have hBlarge : B/ε+1 ≤ b := (le_max_right _ _).trans hj
  have hb1 : 1 ≤ b := (le_add_of_nonneg_left (div_nonneg hB hε.le)).trans hBlarge
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hLp : 0 < L := (by norm_num : (0 : ℝ) < 1/4).trans_le (active_ratio R j hR).1
  have hLinv : L⁻¹ ∈ Icc (1/4 : ℝ) 4 := by
    have HL := active_ratio R j hR
    refine ⟨?_, ?_⟩
    · rw [← one_div]
      apply (le_div_iff₀ hLp).2
      linarith only [HL.2]
    · rw [← one_div]
      apply (div_le_iff₀ hLp).2
      linarith only [HL.1]
  let v := (S j).project ((S j).modes.vector p)
  have hW : Amplitude (native R j (A.y t)) :=
    (continuation_active_native_fourier A t R j hR).1
  have hOriginal : normAmp ((S j).project w-w) ≤ E₀ / b ^ (9 : ℕ) := by
    rw [hNative]
    exact hMesh j hj₀ t (by simp) R hR a (ha.trans ((le_max_left _ _).trans hj))
  have hE' : normAmp (v-w) ≤ E / b ^ (9 : ℕ) := by
    calc
      _ ≤ normAmp (z - native R j (A.y t)) + normAmp ((S j).project w-w) :=
        regularEnergyPrepared_native_mesh_increment (S j) hz hW a
      _ ≤ 1 / b ^ (9 : ℕ) + E₀ / b ^ (9 : ℕ) := add_le_add hNear hOriginal
      _ = _ := by rw [add_comm, ← add_div]
  have hSmall : E / b ^ (9 : ℕ) ≤ E :=
    div_le_self hE (one_le_pow₀ hb1)
  have hw : Amplitude w := amplitude_translated (continuation_active_native_fourier A t R j hR).1 a
  have hv := stage_project_amplitude (S j) ((S j).modes.vector p)
  have hA : normAmp w ≤ N := native_centre_normAmp_le A t R j hR a
  have hV : normAmp v ≤ E + N := by
    have h := norm_add_le (ampLp (v-w)) (ampLp w)
    rw [← ampLp_add (amplitude_sub hv hw) hw, sub_add_cancel,
      ampLp_norm hv, ampLp_norm (amplitude_sub hv hw), ampLp_norm hw] at h
    exact h.trans (add_le_add (hE'.trans hSmall) hA)
  have hLocal : (12 / units.hbar) * ‖D.form‖ * (normAmp v + normAmp w) ≤ K := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity [units.quantum])
    linarith only [hA,hV]
  have hRoot : Real.sqrt (1+b^2) ≤ 2*b := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [sq_nonneg (b-1), hb1]⟩
  have hHbarRoot : Real.sqrt (units.hbar * b) ≤ Real.sqrt units.hbar * b := by
    rw [Real.sqrt_mul units.quantum.le]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨hb.le, by nlinarith only [sq_nonneg (b-1), hb1]⟩
  have hBandCost : 2 * 4 ^ (6 : ℕ) * (Real.sqrt (1+b^2) ^ (6 : ℕ) *
        Real.sqrt (units.hbar*b)) ≤ F*b^(7:ℕ) := by
    calc
      _ ≤ 2 * 4 ^ (6 : ℕ) * ((2*b) ^ (6 : ℕ) * (Real.sqrt units.hbar*b)) := by
        gcongr
      _ = _ := by dsimp [F]; ring
  have hError := regularEnergyPrepared_xNorm_le_nativeCentre_errors A t R hR (S j)
    D hlo hhi hLinv a p
  have href := regularEnergyPrepared_native_reference A t R j hR a
  have heq : y - dilatedEnergy L⁻¹ (toEnergy units w) =ᵐ[volume]
      y - DS.translate (L⁻¹ • a) (A.y t) := EventuallyEq.rfl.sub href
  rw [← xNorm_congr heq]
  change xNorm 6 (y - dilatedEnergy L⁻¹ (toEnergy units w)) ≤
    _ at hError
  refine (hError.trans ?_).trans_lt (show B/b < ε from ?_)
  · have hBpow : 1 ≤ b ^ (7 : ℕ) := one_le_pow₀ hb1
    have hCost : (2 * 4 ^ (6 : ℕ) * (Real.sqrt (1+b^2) ^ (6 : ℕ) *
        Real.sqrt (units.hbar * b)) + H * ((12 / units.hbar) * ‖D.form‖ *
          (normAmp v + normAmp w))) ≤ (F+H*K)*b^(7:ℕ) := by
      calc
        _ ≤ F*b^(7:ℕ) + H*K := add_le_add hBandCost (mul_le_mul_of_nonneg_left hLocal hH)
        _ ≤ _ := by
          rw [add_mul]
          exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg hH hK) hBpow)
    have hProduct : ((F+H*K)*b^(7:ℕ))*(E/b^(9:ℕ)) ≤ ((F+H*K)*E)/b := by
      rw [show ((F+H*K)*b^(7:ℕ))*(E/b^(9:ℕ)) = ((F+H*K)*E)/b^2 by
        field_simp]
      exact div_le_div_of_nonneg_left (mul_nonneg (add_nonneg hF (mul_nonneg hH hK)) hE)
        hb (by nlinarith only [hb1, sq_nonneg (b-1)])
    change (2 * 4 ^ (6 : ℕ) * (Real.sqrt (1+b^2) ^ (6 : ℕ) *
        Real.sqrt (units.hbar * b)) + H * ((12 / units.hbar) * ‖D.form‖ *
          (normAmp v + normAmp w))) * normAmp (v-w) +
      (2 * 4 ^ (6 : ℕ)) * ((2 / b) * (2 * 4 ^ (7 : ℕ) * xNorm 7 (A.y t))) ≤ B/b
    calc
      _ ≤ ((F+H*K)*b^(7:ℕ))*(E/b^(9:ℕ)) + _ := by
        exact add_le_add (mul_le_mul hCost hE' (Real.sqrt_nonneg _)
          (by positivity)) le_rfl
      _ ≤ _ := by
        refine (add_le_add hProduct le_rfl).trans_eq ?_
        dsimp only [B]
        ring
  · apply (div_lt_iff₀ hb).2
    have h : B/ε < b := (lt_add_of_pos_right _ zero_lt_one).trans_le hBlarge
    simpa only [mul_comm ε b] using (div_lt_iff₀ hε).1 h

/-- The translated native central orbit itself enters the aperture
uniformly at late stages. -/
theorem regularEnergyPrepared_native_centre_eventual_margin (A : Continuation g J) (t : ℝ)
    {s : Schedule} (S : ∀ j, Stage s j)
    (hNative : ∀ j z, (S j).project z = nativeRadialPhysicalProject s j z)
    {lo hi : ℝ} (D : RegularEnergyAnnularCubic units lo hi)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ R, active R j → ∀ a : Space3, ‖a‖ ≤ T →
      let L := R / r j
      let w := DS.translate a (native R j (A.y t))
      let p := WithLp.toLp 2 (fun i => pairAmp ((S j).modes.b i) w)
      let y := dilatedEnergy L⁻¹ (regularEnergyInverseShearPrepare (S j)
        (regularEnergyAnnularInverse D) ((S j).project ((S j).modes.vector p)))
      xNorm 6 (y - DS.translate (L⁻¹ • a) (A.y t)) < ε := by
  filter_upwards [regularEnergyPrepared_native_full_eventual_margin A t S hNative D hlo hhi T hε]
    with j h R hR a ha
  apply h R hR a ha (native R j (A.y t)) (continuation_active_native_fourier A t R j hR).1
  rw [sub_self, normAmp_zero]
  have hs : 1 ≤ s.band j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  positivity

end QG.Scalar.Fields
