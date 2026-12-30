import QG.Scalar.Measurements.Area.Resolvent.MixedLogitFourier
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralDensity

/-! Chiral positive-frequency representatives of the signed scalar orbit. -/

noncomputable section

open Filter Function MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Resolvent

open private LineData LineData.mk from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private signedTransform1_measurable signedTransform1_product from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopole
open private areaOrbit_band areaInteriorLogitProfile_domain from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private chiralLogit chiralLogitProfile chiralLogit_memLp logitCompactLine chiralCombination
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitEquiv
open private chiralComplex chiralCompactFourier_eq_transform1 from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar
open private test_radius from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitIsometry
open private density_measurable measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private fockLogitPhase from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit
open private mixedLogitKernel from QG.Scalar.Measurements.Area.Resolvent.MixedLogitFourier

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

private abbrev positiveMeasure : Measure ℝ := volume.restrict (Ioi 0)

private def lineChiral (c : Constants) (f : ℝ → ℝ) (p : ℝ) : ℂ :=
  (Real.sqrt (2*p/c.hbar) : ℂ) * transform1 f p

private theorem lineChiral_mul (c : Constants) (f g : ℝ → ℝ) {p : ℝ} (hp : 0 < p) :
    conj (lineChiral c f p) * lineChiral c g p =
      (2 / (c.hbar : ℂ)) * ((p : ℂ) * conj (transform1 f p) * transform1 g p) := by
  have h : (Real.sqrt (2*p/c.hbar) : ℂ)^2 = 2 * (p : ℂ) / (c.hbar : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity [c.quantum])]
    push_cast
    rfl
  unfold lineChiral
  simp only [map_mul, Complex.conj_ofReal]
  linear_combination h * (conj (transform1 f p) * transform1 g p)

private theorem lineChiral_memLp (c : Constants) {f : ℝ → ℝ} (hf : LineData f) :
    MemLp (lineChiral c f) 2 positiveMeasure := by
  have hmeas : Measurable (lineChiral c f) :=
    (by fun_prop : Measurable (fun p : ℝ => (Real.sqrt (2*p/c.hbar) : ℂ))).mul
      (signedTransform1_measurable hf)
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2
  have hi := (((signedTransform1_product hf hf).integrableOn (s := Ioi (0 : ℝ))).const_mul
    (2/(c.hbar : ℂ))).re
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  rw [← lineChiral_mul c f f hp, Complex.conj_mul', ← Complex.ofReal_pow]
  exact Complex.ofReal_re _

private theorem chiralLogitTest_ae (c : Constants) (I : Band) (f : AreaMonopoleLogitTest) :
    (areaEnclosureChiralLogitTest c I f : ℝ → ℂ) =ᵐ[positiveMeasure]
      lineChiral c (areaInteriorLogitProfile I.A I.B f.1) := by
  obtain ⟨_, hR⟩ := test_radius f
  obtain ⟨hK,hKI,hS,hf⟩ := areaInteriorLogitProfile_domain (areaOrbit_band I) f.2.2 hR
  let F := areaInteriorLogitProfile I.A I.B f.1
  have hFc : HasCompactSupport F := hK.of_isClosed_subset isClosed_closure hS
  have hFint : Integrable F := hf.continuous.integrable_of_hasCompactSupport hFc
  have hFS : support F ⊆ Icc I.A I.B := subset_closure.trans (hS.trans (hKI.trans Ioo_subset_Icc_self))
  refine (chiralLogit_memLp c I f).coeFn_toLp.trans (ae_of_all _ fun p => ?_)
  change areaEnclosureChiral (H := chiralComplex) c I.A I.B (fun r => (F r : ℂ)) p = lineChiral c F p
  rw [areaEnclosureChiral, chiralCompactFourier_eq_transform1 hFint hFS]
  exact Complex.real_smul

private theorem exteriorLineData (I : Band) (q : AreaMonopoleLogitTest) :
    LineData (areaReflectedLogitProfile I.A I.B q.1) := by
  obtain ⟨_, hR⟩ := test_radius q
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    areaReflectedLogitProfile_lineData (areaOrbit_band I) (q.2.2.of_le (by simp)) hR
  exact LineData.mk h₁ h₂ h₃ h₄ h₅ h₆

private def exteriorChiralTest (c : Constants) (I : Band) (q : AreaMonopoleLogitTest) : Lp ℂ 2 positiveMeasure :=
  (lineChiral_memLp c (exteriorLineData I q)).toLp
    (lineChiral c (areaReflectedLogitProfile I.A I.B q.1))

private theorem exteriorChiral_inner (B : FlatInverse e H I) (f g : AreaMonopoleLogitTest) :
    ⟪areaEnclosureChiralLogitTest c I f, exteriorChiralTest c I g⟫_ℂ =
      ((1 / (Real.pi*c.hbar) * ∫ u, f.1 u * ∫ z, g.1 z * mixedLogitKernel (u-z) : ℝ) : ℂ) := by
  let F := areaInteriorLogitProfile I.A I.B f.1
  let G := areaReflectedLogitProfile I.A I.B g.1
  obtain ⟨_, hfR⟩ := test_radius f
  obtain ⟨_, hgR⟩ := test_radius g
  obtain ⟨hK, _, hS, hF⟩ := areaInteriorLogitProfile_domain (areaOrbit_band I) f.2.2 hfR
  have hFL := logitCompactLine (hK.of_isClosed_subset isClosed_closure hS) hF
  obtain ⟨hF₁,hF₂,hF₃,hF₄,hF₅,hF₆⟩ := hFL
  obtain ⟨hG₁,hG₂,hG₃,hG₄,hG₅,hG₆⟩ := exteriorLineData I g
  have hGram := scalarMonopoleSignedAmp_gram c H I
    ⟨hF₁,hF₂,hF₃,hF₄,hF₅,hF₆⟩ ⟨hG₁,hG₂,hG₃,hG₄,hG₅,hG₆⟩
  have hShift (q : ℝ → ℝ) : areaMonopoleLogitShift q 0 = q := by
    funext p
    simp [areaMonopoleLogitShift]
  have hFae := areaInteriorMonopoleOrbit_eq_signed B f.2.2 hfR 0
  rw [hShift] at hFae
  have hFE : pairAmp (areaInteriorMonopoleOrbit B f.1 0) (areaExteriorMonopoleOrbit c H I g.1 0) =
      pairAmp (scalarMonopoleSignedAmp c H I F) (scalarMonopoleSignedAmp c H I G) := by
    unfold areaExteriorMonopoleOrbit
    rw [hShift]
    unfold pairAmp
    apply integral_congr_ae
    filter_upwards [hFae] with p hp
    rw [hp]
  have hMixed := (areaMonopoleOrbit_mixedGram B f.2.2 hfR (g.2.2.of_le (by simp)) hgR 0 0).1
  rw [hFE, hShift f.1, hShift g.1] at hMixed
  simp only [mixedLogitKernel, mul_one_div]
  rw [← hMixed, hGram, L2.inner_def]
  have he : (fun p => ⟪areaEnclosureChiralLogitTest c I f p, exteriorChiralTest c I g p⟫_ℂ)
      =ᵐ[positiveMeasure] fun p => (2 / (c.hbar : ℂ)) * ((p : ℂ) * conj (transform1 F p) * transform1 G p) := by
    filter_upwards [chiralLogitTest_ae c I f,
      (lineChiral_memLp c (exteriorLineData I g)).coeFn_toLp, ae_restrict_mem measurableSet_Ioi]
      with p hp hq hpos
    change exteriorChiralTest c I g p = lineChiral c G p at hq
    rw [hp, hq, RCLike.inner_apply', lineChiral_mul c F G hpos]
  rw [integral_congr_ae he, integral_const_mul]
  simp only [modeFourierPair, scalarMonopole_at_mode]
  ring

private theorem exteriorFrequency_inner (B : FlatInverse e H I) (t r : ℝ)
    (f g : AreaMonopoleLogitTest) :
    ⟪areaMonopoleLogitTestFrequency c f,
      scalarOrbitFrequency B t (scalarLogitTestLabel B t g) (some (true, r))⟫_ℂ =
      ((1 / (Real.pi*c.hbar) * ∫ u, f.1 u *
        ∫ z, (shiftLogitTest g r).1 z * mixedLogitKernel (u-z) : ℝ) : ℂ) := by
  rw [L2.inner_def, ← mixedLogit_fourier c f (shiftLogitTest g r)]
  have hg : Integrable g.1 := g.2.2.continuous.integrable_of_hasCompactSupport g.2.1
  have he : (fun p => ⟪areaMonopoleLogitTestFrequency c f p,
      scalarOrbitFrequency B t (scalarLogitTestLabel B t g) (some (true, r)) p⟫_ℂ)
      =ᵐ[areaMonopoleLogitMeasure c] fun p =>
        conj (transform1 f.1 p) * ((areaMonopoleLogitHalf p : ℂ) * transform1 (shiftLogitTest g r).1 p) := by
    filter_upwards [areaMonopoleLogitTestFrequency_ae c f, areaMonopoleLogitTestFrequency_ae c g,
      (measure_ac_volume c).ae_eq (scalarOrbitFrequency_ae B t (scalarLogitTestLabel B t g)
        (some (true, r)))] with p hp hq hr
    rw [hp, hr, scalarOrbitFrequency_test_none, hq, RCLike.inner_apply']
    change _ * ((areaMonopoleLogitHalf p : ℂ) * fockLogitPhase r p * transform1 g.1 p) = _
    have hShift : fockLogitPhase r p * transform1 g.1 p = transform1 (shiftLogitTest g r).1 p :=
      (areaMonopoleLogitShift_fourier hg r p).symm
    rw [mul_assoc (areaMonopoleLogitHalf p : ℂ), hShift]
  rw [integral_congr_ae he, areaMonopoleLogitMeasure,
    integral_withDensity_eq_integral_toReal_smul (density_measurable c) (by simp)]
  simp only [ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, Complex.real_smul]

private theorem exteriorChiral_eq (B : FlatInverse e H I) (t r : ℝ) (g : AreaMonopoleLogitTest) :
    areaEnclosureChiralLogitIsometry B
      (scalarOrbitFrequency B t (scalarLogitTestLabel B t g) (some (true, r))) =
        exteriorChiralTest c I (shiftLogitTest g r) := by
  have hd : DenseRange (chiralCombination c I) := by
    rw [DenseRange, dense_iff_closure_eq]
    change closure (↑(chiralCombination c I).range : Set (Lp ℂ 2 positiveMeasure)) = univ
    rw [chiralCombination, Finsupp.range_linearCombination]
    change (↑(Submodule.span ℂ (range (areaEnclosureChiralLogitTest c I))).topologicalClosure :
      Set (Lp ℂ 2 positiveMeasure)) = univ
    rw [← areaEnclosureChiralLogitIsometry_range B]
    exact range_eq_univ.mpr (areaEnclosureChiralLogitIsometry_surjective B)
  apply hd.eq_of_inner_right (𝕜 := ℂ)
  have hTest (f : AreaMonopoleLogitTest) :
      ⟪areaEnclosureChiralLogitTest c I f, areaEnclosureChiralLogitIsometry B
        (scalarOrbitFrequency B t (scalarLogitTestLabel B t g) (some (true, r)))⟫_ℂ =
      ⟪areaEnclosureChiralLogitTest c I f, exteriorChiralTest c I (shiftLogitTest g r)⟫_ℂ := by
    rw [← areaEnclosureChiralLogitIsometry_apply_test B f,
      (areaEnclosureChiralLogitIsometry B).inner_map_map,
      exteriorFrequency_inner B t r, areaEnclosureChiralLogitIsometry_apply_test]
    exact (exteriorChiral_inner B f (shiftLogitTest g r)).symm
  intro a
  simp only [Finsupp.linearCombination_apply, Finsupp.sum_inner, inner_smul_left, hTest]

/-- On positive physical Lebesgue frequency, the transferred scalar labels
are exactly the chiral transforms of the actual interior and exterior line profiles. -/
theorem chiralOrbitFrequency_ae (B : FlatInverse e H I) (t : ℝ) (q : AreaMonopoleLogitTest)
    (i : Option (Bool × ℝ)) :
    (areaEnclosureChiralLogitIsometry B (scalarOrbitFrequency B t (scalarLogitTestLabel B t q) i) :
      ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] chiralOrbitFrequencyProfile c I q.1 i := by
  cases i with
  | none =>
    rw [scalarOrbitFrequency_test_none, areaEnclosureChiralLogitIsometry_apply_test]
    exact chiralLogitTest_ae c I q
  | some br =>
    rcases br with ⟨b, r⟩
    cases b
    · rw [scalarOrbitFrequency_test_interior, areaEnclosureChiralLogitIsometry_apply_test]
      exact chiralLogitTest_ae c I (shiftLogitTest q r)
    · rw [exteriorChiral_eq]
      exact (lineChiral_memLp c (exteriorLineData I (shiftLogitTest q r))).coeFn_toLp

/-- The exterior orbit is symplectically orthogonal to every compact real
interior test, including a test different from its own displacement. -/
theorem chiralOrbit_mixed_inner_im_zero (B : FlatInverse e H I) (t s r : ℝ)
    (f g : AreaMonopoleLogitTest) :
    (⟪areaEnclosureChiralLogitIsometry B
        (scalarOrbitFrequency B t (scalarLogitTestLabel B t g) (some (true, r))),
      areaEnclosureChiralLogitIsometry B
        (scalarOrbitFrequency B t (scalarLogitTestLabel B t f) (some (false, s)))⟫_ℂ).im = 0 := by
  rw [(areaEnclosureChiralLogitIsometry B).inner_map_map, scalarOrbitFrequency_test_interior,
    ← inner_conj_symm, exteriorFrequency_inner B t r (shiftLogitTest f s) g]
  simp

end QG.Scalar.Measurements.Area.Resolvent
