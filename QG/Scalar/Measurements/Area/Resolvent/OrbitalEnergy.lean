import QG.Scalar.Measurements.Area.Resolvent.OrbitalModes

/-! The physical half-energy price of the two modular orbit labels. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Resolvent

open private radialSubtypeEquiv radialSubtypeEquiv_ae radialMeasure_coe
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralScreen
open private lp_norm_sq from QG.Scalar.Measurements.Area.Resolvent.OrbitalCoordinates
open private LineData from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private signedMonopole_sqFrequency_integrable from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopole
open private signedMonopole_frequency_deriv_energy from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleEnergy
open private exteriorLineData from QG.Scalar.Measurements.Area.Resolvent.ChiralOrbit
open private areaInteriorLogitProfile_domain areaOrbit_band
  from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private test_radius from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitIsometry
open private logitCompactLine from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitEquiv

private theorem modeLogCayley_halfGraph (j : ModeIndex) {v w : LogFrequencyL2}
    (hvw : (v,w) ∈ logHalfGraph) :
    ∃ z, (modeLogCayley j v,z) ∈ logHalfGraph ∧ ‖z‖ ≤ (2*(j.degree : ℝ)+1)*‖w‖ := by
  by_cases hs : j.type = .scalar
  · simpa only [modeLogCayley, ite_eq_left hs, Nat.cast_zero, zero_add, mul_zero, div_one] using
      logCayleyProduct_halfGraph 0 j.degree hvw
  · obtain ⟨z,hz,hn⟩ := logCayleyProduct_halfGraph 1 (j.degree-1) hvw
    have hj : 1 ≤ j.degree := (by decide : 1 ≤ 2).trans (j.high hs)
    rw [Nat.cast_sub hj, Nat.cast_one] at hn
    have hRate : (2*((1 : ℝ)+((j.degree : ℝ)-1))+1)/(2*(1:ℝ)+1) ≤
        2*(j.degree : ℝ)+1 := by
      apply (div_le_iff₀ (by norm_num : 0 < 2*(1:ℝ)+1)).2
      linarith [Nat.cast_nonneg (α := ℝ) j.degree]
    refine ⟨z, ?_, hn.trans (mul_le_mul_of_nonneg_right hRate (norm_nonneg _))⟩
    simpa only [modeLogCayley, ite_eq_right hs] using hz

/-- The Cayley product transports the physical energy graph with linear
loss in degree and the exact `ξ/2` momentum convention. -/
theorem physicalMode_halfEnergy (c : Constants) (j : ModeIndex)
    (v : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) (w : AreaRadialLp)
    (hw : (w : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
      (Real.sqrt p.val : ℂ) * radialSubtypeEquiv v p) :
    ∃ z : AreaRadialLp, (z : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      (fun p => (Real.sqrt (c.hbar*p.val) : ℂ) * physicalMode j v p) ∧
      ‖z‖ ≤ Real.sqrt (c.hbar/2) * (2*(j.degree : ℝ)+1) * ‖w‖ := by
  let E := radialLogEquiv 2 (by norm_num)
  let F := radialLogEquiv 1 one_pos
  have hw' : (F (radialSubtypeEquiv v),F w) ∈ logHalfGraph :=
    (radialLogEquiv_halfGraph 1 one_pos _ _).2 (by simpa only [one_mul] using hw)
  obtain ⟨z,hz,hzn⟩ := modeLogCayley_halfGraph j hw'
  have hz' : (E (physicalMode j v), E (E.symm z)) ∈ logHalfGraph := by
    change (E (E.symm (modeLogCayley j (F (radialSubtypeEquiv v)))),E (E.symm z)) ∈ logHalfGraph
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hz
  have hRep := (radialLogEquiv_halfGraph 2 (by norm_num) (physicalMode j v) (E.symm z)).1 hz'
  let a := Real.sqrt (c.hbar/2)
  refine ⟨(a : ℂ) • E.symm z, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul (a : ℂ) (E.symm z), hRep] with p hp hq
    rw [hp, Pi.smul_apply, smul_eq_mul, hq, ← mul_assoc, ← Complex.ofReal_mul]
    have hp₀ := p.property
    rw [show a * Real.sqrt (2*p.val) = Real.sqrt (c.hbar*p.val) by
      rw [← Real.sqrt_mul (by positivity [c.quantum] : 0 ≤ c.hbar/2)]
      congr 1
      ring]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), E.symm.norm_map, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [LinearIsometryEquiv.norm_map] using hzn) (Real.sqrt_nonneg _)

private theorem lineHalfEnergy (c : Constants) {u : ℝ → ℝ} (hu : LineData u)
    (v : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hv : (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun p =>
      (Real.sqrt (2*p/c.hbar) : ℂ) * transform1 u p) :
    ∃ w : AreaRadialLp, (w : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      (fun p => (Real.sqrt p.val : ℂ) * radialSubtypeEquiv v p) ∧
      ‖w‖^2 = (∫ r, (deriv u r)^2) / c.hbar := by
  let V (p : Ioi (0 : ℝ)) := (Real.sqrt p.val : ℂ) * radialSubtypeEquiv v p
  let F (p : ℝ) := (2/c.hbar)*(p^2 * ‖transform1 u p‖^2)
  have hV : AEStronglyMeasurable V areaRadialMeasure :=
    ((by fun_prop : Continuous fun p : Ioi (0 : ℝ) => (Real.sqrt p.val : ℂ)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (radialSubtypeEquiv v))
  have hF := (signedMonopole_sqFrequency_integrable hu).const_mul (2/c.hbar)
  have hNorm : (fun p => ‖V p‖^2) =ᵐ[areaRadialMeasure] fun p => F p.val := by
    filter_upwards [radialSubtypeEquiv_ae v, radialMeasure_coe.quasiMeasurePreserving.ae_eq_comp hv]
      with p hp hq
    change radialSubtypeEquiv v p = v p.val at hp
    change v p.val = (Real.sqrt (2*p.val/c.hbar) : ℂ) * transform1 u p.val at hq
    have hp₀ : 0 < p.val := p.property
    dsimp only [V]
    rw [hp, hq, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hp₀.le, Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hp₀.le) c.quantum.le)]
    unfold F
    ring
  have hmem : MemLp V 2 areaRadialMeasure := (memLp_two_iff_integrable_sq_norm hV).2
    (((integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hF.integrableOn).congr hNorm.symm)
  refine ⟨hmem.toLp V, hmem.coeFn_toLp, ?_⟩
  rw [lp_norm_sq hmem, integral_congr_ae hNorm,
    integral_subtype_comap measurableSet_Ioi F, integral_const_mul,
    signedMonopole_frequency_deriv_energy hu]
  ring

private theorem interiorLineData (I : Band) (q : AreaMonopoleLogitTest) :
    LineData (areaInteriorLogitProfile I.A I.B q.1) := by
  obtain ⟨R,hR⟩ := test_radius q
  obtain ⟨hK, _, hs, hSmooth⟩ := areaInteriorLogitProfile_domain (areaOrbit_band I) q.2.2 hR
  exact logitCompactLine (hK.of_isClosed_subset (isClosed_tsupport _) hs) hSmooth

private theorem orbitLineData (I : Band) (q : AreaMonopoleLogitTest) (i : Option (Bool × ℝ)) :
    LineData (chiralOrbitTimeProfile I q.1 i) := by
  cases i with
  | none => exact interiorLineData I q
  | some br =>
    rcases br with ⟨b,r⟩
    cases b
    · exact interiorLineData I (shiftLogitTest q r)
    · exact exteriorLineData I (shiftLogitTest q r)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {I : Band} {H : Harmonics}

/-- Each modular orbit mode is in the actual half-energy domain. The
squared radial cost is controlled by its signed-line derivative norm. -/
theorem physicalMode_orbit_energy (B : FlatInverse e H I) (t : ℝ)
    (q : AreaMonopoleLogitTest) (i : Option (Bool × ℝ)) (j : ModeIndex) :
    let v := physicalMode j (areaEnclosureChiralLogitIsometry B
      (scalarOrbitFrequency B t (scalarLogitTestLabel B t q) i))
    ∃ z : AreaRadialLp, (z : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure]
      (fun p => (Real.sqrt (c.hbar*p.val) : ℂ) * v p) ∧
      ‖z‖^2 ≤ (2*(j.degree : ℝ)+1)^2 * ((∫ r, (deriv (chiralOrbitTimeProfile I q.1 i) r)^2) / 2) := by
  intro v
  obtain ⟨w,hw,hn⟩ := lineHalfEnergy c (orbitLineData I q i) _ (chiralOrbitFrequency_ae B t q i)
  obtain ⟨z,hz,hzn⟩ := physicalMode_halfEnergy c j _ w hw
  refine ⟨z,hz,(pow_le_pow_left₀ (norm_nonneg _) hzn 2).trans_eq ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity [c.quantum]), hn]
  field_simp [c.quantum.ne']

end QG.Scalar.Measurements.Area.Resolvent
