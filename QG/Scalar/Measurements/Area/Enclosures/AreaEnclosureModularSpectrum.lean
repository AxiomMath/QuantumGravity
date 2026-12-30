import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaProfiles
import QG.Spectral.Sectors

/-! The logarithmic modular cut and the two physical leakage estimates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical.Null QG.Recognition
open QG.Scalar.Barriers
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Laboratory

open private offsetMeasure from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureProfileLimit
open private profile_square_norm profile_square_summable from
  QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureAngularProfile
open private measure_ac_volume volume_ac from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private areaOrbit_band from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit

private theorem logit_bounded_action (c : Constants) (v : AreaAngularLogit ModeIndex c)
    {m : ℝ → ℂ} (hm : Measurable m) {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ p, ‖m p‖ ≤ B) :
    ∃ z : AreaAngularLogit ModeIndex c, ‖z‖ ≤ B * ‖v‖ ∧
      ∀ i : ModeIndex, z i =ᵐ[areaMonopoleLogitMeasure c] fun p => m p * v i p := by
  let μ := areaMonopoleLogitMeasure c
  have hMul (i : ModeIndex) : MemLp (fun p => m p * v i p) 2 μ :=
    (Lp.memLp (v i)).of_le_mul (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (ae_of_all _ fun p => by rw [norm_mul]; gcongr; exact hBound p)
  let f (i : ModeIndex) := (hMul i).toLp _
  have hf (i : ModeIndex) : ‖f i‖ ≤ B * ‖v i‖ := by
    have hn : ∀ᵐ p ∂μ, ‖m p * v i p‖ ≤ B * ‖v i p‖ :=
      ae_of_all μ fun p => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hBound p) (norm_nonneg _)
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hMul i).aestronglyMeasurable hn 2
    rw [show ‖f i‖ = _ from Lp.norm_toLp _ (hMul i), Lp.norm_def,
      ← ENNReal.toReal_ofReal hB, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
      h
  have hSq (i : ModeIndex) : ‖f i‖^2 ≤ B^2 * ‖v i‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
  have hSum := (profile_square_summable v).mul_left (B^2)
  have hSumF := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖f i‖) hSq hSum
  let z : AreaAngularLogit ModeIndex c :=
    ⟨f, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hSumF)⟩
  refine ⟨z, ?_, fun i => (hMul i).coeFn_toLp⟩
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hB (norm_nonneg _))
  rw [profile_square_norm z, mul_pow, profile_square_norm v, ← tsum_mul_left]
  exact hSumF.tsum_le_tsum hSq hSum

set_option maxHeartbeats 900000 in
private theorem logit_physical_spectrum_exists {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (t : ℝ) :
    let E := areaEnclosureChiralScreenEquiv B t
    ∃ K : Spectrum areaEnclosureScreenHilbert, ∀ s : Set ℝ, MeasurableSet s →
      ∀ (v : dialScreen) (i : ModeIndex), E.symm (K.P s v) i =ᵐ[areaMonopoleLogitMeasure c]
        fun p => if 2 * Real.pi * p ∈ s then E.symm v i p else 0 := by
  classical
  dsimp only
  let E := areaEnclosureChiralScreenEquiv B t
  let T (i : ModeIndex) := (lp.evalCLM ℂ (fun _ : ModeIndex => AreaScalarLogit c) 2 i).toLinearMap.comp
    E.symm.toLinearEquiv.toLinearMap
  have hT (v : dialScreen) : HasSum (fun i => ‖T i v‖^2) (‖v‖^2) := by
    change HasSum (fun i => ‖E.symm v i‖^2) (‖v‖^2)
    rw [← E.symm.norm_map v, profile_square_norm (E.symm v)]
    exact (profile_square_summable (E.symm v)).hasSum
  let k (p : ℝ) := 2 * Real.pi * p
  have hk : Measurable k := by dsimp [k]; fun_prop
  have hInv (s : Set ℝ) (hs : MeasurableSet s) (v : dialScreen) :
      ∃ w : dialScreen, ∀ i : ModeIndex, E.symm w i =ᵐ[areaMonopoleLogitMeasure c]
        fun p => if k p ∈ s then E.symm v i p else 0 := by
    let m : ℝ → ℂ := fun p => if k p ∈ s then 1 else 0
    have hm : Measurable m := measurable_const.ite (hk hs) measurable_const
    have hM (p : ℝ) : ‖m p‖ ≤ 1 := by dsimp [m]; split <;> simp
    obtain ⟨z, _, hz⟩ := logit_bounded_action c (E.symm v) hm (by norm_num) hM
    refine ⟨E z, fun i => ?_⟩
    rw [E.symm_apply_apply]
    filter_upwards [hz i] with p hp
    change z i p = _
    rw [hp]
    dsimp [m]
    split <;> simp_all
  exact QG.Spectral.sectorSpectral (H := areaEnclosureScreenHilbert)
    (fun _ : ModeIndex => areaMonopoleLogitMeasure c) T hT (fun _ => k) (fun _ => hk) hInv

/-- The logarithmic spectral projection is the exact signed logit mask,
transported to the same physical Cartesian screen. -/
def areaEnclosureLogitSpectrum {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {H : Harmonics} {I : Band} (B : FlatInverse e H I) (t : ℝ) :
    Spectrum areaEnclosureScreenHilbert :=
  Classical.choose (logit_physical_spectrum_exists B t)

theorem areaEnclosureLogitSpectrum_mask {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I) (t : ℝ)
    (s : Set ℝ) (hs : MeasurableSet s) (v : dialScreen) (i : ModeIndex) :
    let E := areaEnclosureChiralScreenEquiv B t
    E.symm ((areaEnclosureLogitSpectrum B t).P s v) i =ᵐ[areaMonopoleLogitMeasure c]
      fun p => if 2 * Real.pi * p ∈ s then E.symm v i p else 0 :=
  Classical.choose_spec (logit_physical_spectrum_exists B t) s hs v i

/-- On a high logarithmic cut the actual Tomita image is defined and
has the exact decay bound e^(-u/2) in the physical Hilbert norm. -/
theorem areaEnclosureChiralScreenTomita_on_logCut {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I) (t u : ℝ)
    (v : dialScreen) (hv : (areaEnclosureLogitSpectrum B t).P (Ioi u) v = v) :
    ∃ w : dialScreen, (v,w) ∈ areaEnclosureChiralScreenTomita B t ∧
      ‖w‖ ≤ Real.exp (-u/2)*‖v‖ := by
  classical
  let E := areaEnclosureChiralScreenEquiv B t
  let y := E.symm v
  let m : ℝ → ℂ := fun p => if u < 2*Real.pi*p then (areaMonopoleLogitHalf p : ℂ) else 0
  have hm : Measurable m := by
    apply (Complex.continuous_ofReal.comp (show Continuous areaMonopoleLogitHalf from by
      unfold areaMonopoleLogitHalf; fun_prop)).measurable.ite _ measurable_const
    exact measurableSet_lt measurable_const (by fun_prop)
  have hBound (p : ℝ) : ‖m p‖ ≤ Real.exp (-u/2) := by
    unfold m
    split
    · rename_i hp
      rw [Complex.norm_real, areaMonopoleLogitHalf, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by linarith)
    · simpa only [norm_zero] using Real.exp_nonneg (-u/2)
  obtain ⟨z,hNorm,hRead⟩ := logit_bounded_action c y hm (Real.exp_nonneg _) hBound
  let sy := areaAngularLogitModularConj ModeIndex c z
  have hG : (y,sy) ∈ areaAngularLogitTomitaGraph ModeIndex c := by
    apply (areaAngularLogitTomita_polar_graph c y sy).2
    refine ⟨z, fun i => ?_, rfl⟩
    have hCut := areaEnclosureLogitSpectrum_mask B t (Ioi u) measurableSet_Ioi v i
    rw [hv] at hCut
    refine (volume_ac c).ae_eq ?_
    filter_upwards [hCut,hRead i] with p hp hZ
    change z i p = (areaMonopoleLogitHalf p : ℂ) * y i p
    rw [hZ]
    by_cases h : u < 2*Real.pi*p
    · simp only [m,ite_eq_left h]
    · have hZero : y i p = 0 := by simpa only [mem_Ioi,ite_eq_right h] using hp
      simp only [hZero,mul_zero]
  refine ⟨E sy,⟨(y,sy),hG,?_⟩,?_⟩
  · exact Prod.ext (E.apply_symm_apply v) rfl
  · simpa only [E.norm_map, sy, LinearIsometryEquiv.norm_map, y] using hNorm

/-- The physical low momentum projection followed by the high logarithmic
modular projection has exponential leakage, uniformly in the original
infinite angular multiplicity. -/
theorem areaEnclosureChiralScreen_projectionProduct {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} (B : FlatInverse e H I) (t : ℝ) :
    ∃ C > (0 : ℝ), ∃ d > (0 : ℝ), ∃ a > (0 : ℝ),
      ∀ T ≥ (1 : ℝ), ∀ u ≥ (1 : ℝ),
        ‖(areaEnclosureLogitSpectrum B t).P (Ioi u) * areaEnclosureScreenMomentum.P (Iic T)‖ ≤
          C * Real.exp (d*T-a*u) := by
  let D := max |I.A| |I.B|
  have hD : 0 ≤ D := (abs_nonneg I.A).trans (le_max_left _ _)
  have ha : -D ≤ I.A := by
    have := le_max_left |I.A| |I.B|
    have := neg_le_abs I.A
    linarith
  have hb : I.B ≤ D := (le_abs_self I.B).trans (le_max_right _ _)
  let C₀ := (I.B+2-I.A) * Real.sqrt (2*Real.pi*c.hbar)
  have hab := (areaOrbit_band I).le
  have hC₀ : 0 ≤ C₀ := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h := areaEnclosureProjectionProduct_of_compactProfiles
    (areaEnclosureLogitSpectrum B t) areaEnclosureScreenMomentum hD hab ha hb hC₀
    areaEnclosureProfileConj areaEnclosureProfileConj_smul (ℏ := c.hbar) ?_
  · have hα := areaRadialPropagationExponent_mem
    exact ⟨_, by positivity, _, mul_pos (by positivity) (sub_pos.mpr hα.2), _,
      div_pos hα.1 (by norm_num), h⟩
  · intro u hu v hv hn
    obtain ⟨w,hG,hW⟩ := areaEnclosureChiralScreenTomita_on_logCut B t u v hv
    obtain ⟨q,hq,hQ,hv',hw'⟩ := areaEnclosureChiralScreenTomita_compactProfiles B t hG
    rw [hn,mul_one] at hW
    have hNorm : ‖v‖+‖w‖ ≤ 2 := by
      rw [hn]
      have hh : Real.exp (-u/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    exact ⟨w,q,hq,hQ.trans (mul_le_mul_of_nonneg_left hNorm hC₀),hW,hv',hw'⟩

end QG.Scalar.Laboratory
