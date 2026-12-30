import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureScalarProfile
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureProfileCoordinates
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralScreen
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCauchyMomentum

/-! The full compact angular profile of the completed real screen. -/

noncomputable section

open Filter Function MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical.Null
open QG.Scalar.Barriers
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory

open private offsetMeasure positiveMeasure compactFourier_congr compactFourier_map from
  QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureProfileLimit
open private areaOrbit_band from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private radialMeasure_coe from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralScreen

local instance : Countable Species :=
  Function.Injective.countable
    (f := fun s : Species => match s with | .scalar => (0 : ℕ) | .odd => 1 | .polar => 2)
    (fun {s t} h => by cases s <;> cases t <;> simp_all)

local instance : Countable ModeIndex := Countable.of_equiv _ modeEquiv

private theorem profile_square_norm {E : ModeIndex → Type*} [∀ i, NormedAddCommGroup (E i)]
    (u : lp E 2) : ‖u‖^2 = ∑' i, ‖u i‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

private theorem profile_square_summable {E : ModeIndex → Type*} [∀ i, NormedAddCommGroup (E i)]
    (u : lp E 2) : Summable (fun i => ‖u i‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

local notation "Angular" => AreaComplexModes

/-- The completed real screen has the compact angular-valued offset
profile. No angular cutoff enters the norm estimate or the readback. -/
theorem areaEnclosureChiral_angularProfile {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I)
    (t : ℝ) {v : AreaAngularLogit ModeIndex c} (hv : v ∈ areaAngularLogitReal ModeIndex c) :
    ∃ q : Lp Angular 2 (offsetMeasure I.A I.B),
      ‖q‖ ≤ (I.B+2-I.A) * Real.sqrt (2*Real.pi*c.hbar) * ‖v‖ ∧
      (∀ᵐ s ∂offsetMeasure I.A I.B, areaAngularConj ModeIndex (q s) = q s) ∧
      ∀ j : ModeIndex, areaEnclosureScreenCoordinates t (areaEnclosureChiralScreenEquiv B t v) j
        =ᵐ[areaRadialMeasure] fun p =>
          (Real.sqrt p.val : ℂ) * (areaEnclosurePhysicalFourier c.hbar I.A I.B q p.val) j := by
  classical
  choose f hNorm hReal hRead using fun j => areaEnclosureChiral_scalarProfile B (hv j)
  let C := (I.B+2-I.A) * Real.sqrt (2*Real.pi*c.hbar)
  have hAB := (areaOrbit_band I).le
  have hC : 0 ≤ C := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hSq (i : ModeIndex) : ‖f i‖^2 ≤ C^2 * ‖v i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2
  have hSum := (profile_square_summable v).mul_left (C^2)
  have hSumF := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖f i‖) hSq hSum
  let a : lp (fun _ : ModeIndex => Lp ℂ 2 (offsetMeasure I.A I.B)) 2 :=
    ⟨f, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hSumF)⟩
  let U := areaEnclosureProfileCoordinates (ι := ModeIndex) (offsetMeasure I.A I.B)
  let q := U.symm a
  have hCoord (i : ModeIndex) : f i =ᵐ[offsetMeasure I.A I.B] fun s => q s i := by
    have h := areaEnclosureProfileCoordinates_apply_ae _ q i
    rw [show U q = a from U.apply_symm_apply a] at h
    exact h
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [show ‖q‖ = ‖a‖ from U.symm.norm_map a]
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg _))
    rw [profile_square_norm a, mul_pow, profile_square_norm v, ← tsum_mul_left]
    exact hSumF.tsum_le_tsum hSq hSum
  · filter_upwards [ae_all_iff.mpr hCoord, ae_all_iff.mpr hReal] with s hc hr
    apply lp.ext
    funext i
    rw [areaAngularConj_apply, ← hc i]
    exact hr i
  · intro i
    have hF := (radialMeasure_coe.quasiMeasurePreserving.ae (hRead i))
    filter_upwards [areaEnclosureChiralScreenEquiv_apply_ae B t v i, hF] with p hp hReadp
    rw [hp]
    change areaEnclosureChiralLogitIsometry B (v i) p.val = _
    rw [show areaEnclosureChiralLogitIsometry B (v i) p.val = _ from hReadp]
    unfold areaEnclosurePhysicalFourier areaEnclosureChiral
    let L : Angular →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ModeIndex => ℂ) 2 i
    change (Real.sqrt (2*p.val/c.hbar) : ℂ) *
      areaEnclosureCompactFourier I.A I.B (f i) p.val =
      (Real.sqrt p.val : ℂ) * L (Real.sqrt (2/c.hbar) • areaEnclosureCompactFourier I.A I.B q p.val)
    have hL (r : ℝ) (u : Angular) : L (r • u) = r • L u :=
      (L.restrictScalars ℝ).map_smul r u
    have hEval : f i =ᵐ[offsetMeasure I.A I.B] (fun s => L (q s)) := hCoord i
    rw [hL, compactFourier_map ((Lp.memLp q).integrable (by norm_num)) L,
      ← compactFourier_congr hEval p.val, Complex.real_smul, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.sqrt_mul p.property.le]
    rw [show p.val * (2/c.hbar) = 2*p.val/c.hbar by ring]

end QG.Scalar.Laboratory
