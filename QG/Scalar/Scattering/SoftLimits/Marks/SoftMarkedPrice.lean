import QG.Scalar.Scattering.SoftLimits.Packets.SoftCutSquare

/-! The squared physical marked hard-shift price on the scaled observation cut. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

/-- The squared marked component has an `a^2` bound on the scaled total and
marked-radius cut, with a finite constant uniform in the free time and energy cut. -/
theorem hardShift_soft_marked_sq (c : Constants) {d r R : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hrR : r ≤ R) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {a B : ℝ}, 0 < a → 0 < B → B ≤ c.mass / 2 →
      ∀ D t : ℝ, ∀ {K : Set Four}, MeasurableSet K → (∀ T ∈ K, T.1 ≤ a*d) →
      (∀ (i : Fin 2) (v q : Space3), ‖q‖ ∈ Icc (a^6*r) (a^6*R) → ∀ t n₀,
        (∫⁻ e in {e : ℝ | (e,v) ∈ K}, ∫⁻ n,
          hardShiftChartDensity c v q i e n t n₀ ∂phaseTwo) ≤
          ENNReal.ofReal (hardShiftJitterBound * 8)) →
      ∀ {u : Sector 2}, (∀ j, Measurable (fun p => u p j)) →
        (∀ p, SpinScreened p (u p)) → ∀ j,
        (∫⁻ k in {k : Shell 3 | total k ∈ K ∧ radius k ∈ Icc (a^6*r) (a^6*R)},
          ENNReal.ofReal (‖hardShiftFreeMarked c B D t u k j‖^2) ∂occupationSpectralMeasure 1) ≤
          ENNReal.ofReal (a^2) * (C * ∫⁻ p, hardShiftSpinSquare u p ∂occupationSpectralMeasure 0) := by
  let A := solid univ * ENNReal.ofReal (d^2 / ((2*Real.pi)^3 * 2) * Real.log (R/r))
  let J := ENNReal.ofReal (hardShiftJitterBound * 8)
  let V := (2 : ℝ≥0∞) * ENNReal.ofReal (|c.vertex|^2)
  let C := V * (2 * (A * J))
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  have hA : A < ⊤ := ENNReal.mul_lt_top (measure_lt_top solid _) ENNReal.ofReal_lt_top
  have hV : V < ⊤ := ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  refine ⟨C, ENNReal.mul_lt_top hV (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top)), ?_⟩
  intro a B ha hB hsmall D t K hK henergy hcolumn u hu hs j
  let P : Set (Shell 3) := {k | total k ∈ K ∧ radius k ∈ Icc (a^6*r) (a^6*R)}
  let F := hardShiftSpinSquare u
  let Z := ∫⁻ p, F p ∂occupationSpectralMeasure 0
  have hF : Measurable F := measurable_hardShiftSpinSquare hu
  have hM (i : Fin 2) := measurable_hardShiftCutSquare c B D i hF
  have hratio : (a^6*R) / (a^6*r) = R/r := mul_div_mul_left R r (pow_ne_zero 6 ha.ne')
  have hprice :
      solid univ * ENNReal.ofReal ((a*d)^2 / ((2*Real.pi)^3 * 2) *
        Real.log ((a^6*R) / (a^6*r))) = ENNReal.ofReal (a^2) * A := by
    rw [hratio, show (a*d)^2 / ((2*Real.pi)^3 * 2) * Real.log (R/r) =
      a^2 * (d^2 / ((2*Real.pi)^3 * 2) * Real.log (R/r)) by ring,
      ENNReal.ofReal_mul (sq_nonneg a)]
    unfold A
    ac_rfl
  have hcut (i : Fin 2) :
      (∫⁻ k in P, hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1) ≤
        ENNReal.ofReal (a^2) * (A * (J * Z)) := by
    have hb := hardShift_soft_cutSquare c hB hsmall D i (mul_pos ha hd)
      (mul_pos (pow_pos ha _) hr) (mul_le_mul_of_nonneg_left hrR (pow_nonneg ha.le _))
      hK henergy hF (hcolumn i)
    rw [hprice, mul_assoc] at hb
    exact hb
  change (∫⁻ k in P, ENNReal.ofReal (‖hardShiftFreeMarked c B D t u k j‖^2)
    ∂occupationSpectralMeasure 1) ≤ ENNReal.ofReal (a^2) * (C * Z)
  calc
    _ ≤ ∫⁻ k in P, hardShiftMarkedMajorant c B D u k ∂occupationSpectralMeasure 1 :=
      lintegral_mono fun k => hardShiftFreeMarked_sq_le c hB hsmall t hu hs k j
    _ = V * ∑ i : Fin 2, ∫⁻ k in P, hardShiftCutSquare c B D i F k ∂occupationSpectralMeasure 1 := by
      unfold hardShiftMarkedMajorant
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hM i),
        lintegral_finsetSum _ (fun i _ => hM i)]
    _ ≤ V * ∑ _i : Fin 2, ENNReal.ofReal (a^2) * (A * (J * Z)) :=
      mul_le_mul_right (Finset.sum_le_sum fun i _ => hcut i) _
    _ = _ := by
      rw [Fin.sum_univ_two, ← two_mul]
      unfold C
      ac_rfl

end QG.Scalar.Scattering
