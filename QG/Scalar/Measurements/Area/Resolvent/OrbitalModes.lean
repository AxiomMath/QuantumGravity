import QG.Scalar.Measurements.Area.Resolvent.OrbitalCoordinates
import QG.Scalar.Measurements.Area.Resolvent.AngularGram
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralScreen

/-! Modewise transport from the chiral transform to the marked inverse. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Area.Cone
open scoped ContDiff ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Area.Resolvent

open private scaledFrequencyDilation scaledFrequencyDilation_cayley_ae
  from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleGram
open private logMomentum logMomentum_qmp
  from QG.Scalar.Measurements.Area.Resolvent.OrbitalCoordinates
open private radialSubtypeEquiv radialSubtypeEquiv_ae radialMeasure_coe
  from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralScreen
open private radialScale radialScale_sq radialWave from QG.Scalar.Measurements.Area.Traces.Modes
open private lowerAll_tensor_eq original_compact from QG.Scalar.Measurements.Area.Traces.ModeRadial
open private smoothList_mode_data smoothList_band_order from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private areaOrbit_band from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleModularOrbit
open private areaLogit_interior_image from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleMixedGram
open private radius from QG.Scalar.Measurements.Area.Resolvent.Logit

private def markedLogFourier (c : Constants) {u : ℝ → ℝ} (hu : GramData u) : LogFrequencyL2 :=
  (Real.sqrt (2/c.hbar) : ℂ) • hu.logMem.toLp _

private theorem markedLogFourier_ae (c : Constants) {u : ℝ → ℝ} (hu : GramData u) :
    (markedLogFourier c hu : ℝ → ℂ) =ᵐ[volume] fun v =>
      (Real.sqrt (2/c.hbar) : ℂ) * logFrequencyProfile (transform1 u) v := by
  unfold markedLogFourier
  filter_upwards [Lp.coeFn_smul (Real.sqrt (2/c.hbar) : ℂ) (hu.logMem.toLp _),
    hu.logMem.coeFn_toLp] with v hv hw
  rw [hv, Pi.smul_apply, hw, smul_eq_mul]

private theorem markedLogFourier_lower (c : Constants) (k : ℕ) (hk : 0 < k)
    {u : ℝ → ℝ} (hu : GramData u) :
    logCayley k (markedLogFourier c hu) = markedLogFourier c (hu.lower k hk) := by
  rw [markedLogFourier, map_smul, markedLogFourier]
  congr 1
  obtain ⟨M, hM⟩ := hu.logBound
  apply Lp.ext
  refine (scaledFrequencyDilation_cayley_ae (k : ℝ) hu.logContinuous hu.logMem M hM).trans ?_
  filter_upwards [(hu.lower k hk).logMem.coeFn_toLp] with v hv
  rw [hv, logFrequencyProfile, logFrequencyProfile, transform1_lower k hk hu.continuous hu.integrable]

private theorem markedLogFourier_lowerAll (c : Constants) (n : ℕ)
    {u : ℝ → ℝ} (hu : GramData u) :
    logCayleyProduct 0 n (markedLogFourier c hu) = markedLogFourier c (hu.lowerAll n) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [logCayleyProduct, LinearIsometry.coe_comp, Function.comp_apply]
    rw [show ((0 : ℕ) : ℝ) + (n : ℝ) + 1 = ((n+1 : ℕ) : ℝ) by push_cast; ring,
      markedLogFourier_lower c (n+1) (Nat.succ_pos n) hu]
    exact ih (hu.lower (n+1) (Nat.succ_pos n))

private theorem markedLogFourier_lowerAboveOne (c : Constants) (n : ℕ)
    {u : ℝ → ℝ} (hu : GramData u) :
    logCayleyProduct 1 n (markedLogFourier c hu) = markedLogFourier c (hu.lowerAboveOne n) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have he : ((1 : ℕ) : ℝ)+(n : ℝ)+1 = ((n+2 : ℕ) : ℝ) := by push_cast; ring
    simp only [logCayleyProduct, LinearIsometry.coe_comp, Function.comp_apply]
    rw [he, markedLogFourier_lower c (n+2) (by omega) hu]
    exact ih (hu.lower (n+2) (by omega))

private theorem markedLogFourier_congr (c : Constants) {u v : ℝ → ℝ}
    (hu : GramData u) (hv : GramData v) (h : u = v) :
    markedLogFourier c hu = markedLogFourier c hv := by
  subst v
  rfl

/-- The mode isometry uses all scalar factors. The tensor shape transform
cancels the factor of rate one on the original compact data. -/
def modeLogCayley (j : ModeIndex) : LogFrequencyL2 →ₗᵢ[ℂ] LogFrequencyL2 :=
  if j.type = .scalar then logCayleyProduct 0 j.degree
  else logCayleyProduct 1 (j.degree-1)

private theorem modeLogCayley_exact (c : Constants) {I : Band} {Y : Profile}
    (hY : smoothList Y I.range) (j : ModeIndex) (h₀ : GramData (Y j)) :
    modeLogCayley j (markedLogFourier c h₀) =
      markedLogFourier c (transformed_lowerAll_data hY j).1 := by
  by_cases hj : j.type = .scalar
  · rw [modeLogCayley, ite_eq_left hj, markedLogFourier_lowerAll]
    apply markedLogFourier_congr
    simp only [transformShape, ite_eq_left hj]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      ((by decide : 0 < 2).trans_le (j.high hj)).ne'
    obtain ⟨hf, hA, hB⟩ := smoothList_mode_data hY j
    obtain ⟨M, hM⟩ := h₀.bound
    have he : lowerAll j.degree (transformShape Y j) = lowerAboveOne n (Y j) := by
      rw [transformShape, ite_eq_right hj, hn]
      exact lowerAll_tensor_eq n hf hM (smoothList_band_order I).1 hA hB
    have hdegree : j.degree - 1 = n := by omega
    rw [modeLogCayley, ite_eq_right hj, hdegree, markedLogFourier_lowerAboveOne]
    exact markedLogFourier_congr c _ _ he.symm

/-- Chiral amplitudes have frequency `ξ` and the physical screen has
momentum `ξ/2`. The conjugating maps include both Jacobians. -/
def physicalMode (j : ModeIndex) :
    Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗᵢ[ℂ] AreaRadialLp :=
  (radialLogEquiv 2 (by norm_num)).symm.toLinearIsometry.comp
    ((modeLogCayley j).comp ((radialLogEquiv 1 one_pos).toLinearIsometry.comp
      radialSubtypeEquiv.toLinearIsometry))

private theorem radialLogEquiv_chiral {c : Constants} {u : ℝ → ℝ} (hu : GramData u)
    (v : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))
    (hv : (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun p =>
      (Real.sqrt (2*p/c.hbar) : ℂ) * transform1 u p) :
    radialLogEquiv 1 one_pos (radialSubtypeEquiv v) = markedLogFourier c hu := by
  apply Lp.ext
  have hv' := (logMomentum_qmp 1 one_pos).ae_eq_comp (radialMeasure_coe.quasiMeasurePreserving.ae_eq_comp hv)
  have hr := (logMomentum_qmp 1 one_pos).ae_eq_comp (radialSubtypeEquiv_ae v)
  filter_upwards [radialLogEquiv_ae 1 one_pos (radialSubtypeEquiv v),
    markedLogFourier_ae c hu, hr, hv'] with z hz hh h₁ h₂
  rw [hz, hh]
  change radialSubtypeEquiv v (logMomentum 1 one_pos z) = _ at h₁
  rw [h₁, h₂]
  have he : (logMomentum 1 one_pos z).val = Real.exp z := by change Real.exp z / 1 = _; ring
  have hScale : Real.sqrt (Real.exp z) * Real.sqrt (2*Real.exp z/c.hbar) =
      Real.sqrt (2/c.hbar) * Real.exp z := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le,
      Real.sq_sqrt (by positivity [c.quantum] : 0 ≤ 2*Real.exp z/c.hbar),
      Real.sq_sqrt (by positivity [c.quantum] : 0 ≤ 2/c.hbar)]
    ring
  simp only [Function.comp_def, he, div_one, logFrequencyProfile, ← mul_assoc, ← Complex.ofReal_mul, hScale]

private theorem radialLogEquiv_marked (c : Constants) {u : ℝ → ℝ} (hu : GramData u)
    (v : AreaRadialLp) (hv : (v : Ioi (0 : ℝ) → ℂ) =ᵐ[areaRadialMeasure] fun p =>
      radialWave c u p.val) :
    radialLogEquiv 2 (by norm_num) v = markedLogFourier c hu := by
  apply Lp.ext
  have ha : 0 < (2 : ℝ) := by norm_num
  filter_upwards [radialLogEquiv_ae 2 ha v, markedLogFourier_ae c hu,
    (logMomentum_qmp 2 ha).ae_eq_comp hv] with z hz hh h₁
  rw [hz, hh]
  change v (logMomentum 2 ha z) = radialWave c u ((logMomentum 2 ha z).val) at h₁
  rw [h₁]
  change ((Real.sqrt (Real.exp z/2) : ℂ) * radialWave c u (Real.exp z/2)) = _
  have he : 2*(Real.exp z/2) = Real.exp z := by ring
  have hScale : Real.sqrt (Real.exp z/2) * radialScale c (Real.exp z/2) =
      Real.sqrt (2/c.hbar) * Real.exp z := by
    have hp : 0 < Real.exp z/2 := by positivity
    apply (sq_eq_sq₀ (by unfold radialScale; positivity [c.quantum]) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le, radialScale_sq c hp,
      Real.sq_sqrt (by positivity [c.quantum] : 0 ≤ 2/c.hbar), he]
    ring
  simp only [radialWave, he, logFrequencyProfile, ← mul_assoc, ← Complex.ofReal_mul, hScale]

private theorem initialChiralProfile_eq {I : Band} {Y : Profile} (hY : smoothList Y I.range)
    (j : ModeIndex) : chiralOrbitTimeProfile I (modeLogitTest hY j).1 none = Y j := by
  funext r
  by_cases h : r ∈ Ioo I.A I.B
  · rw [← areaLogit_interior_image (areaOrbit_band I)] at h
    obtain ⟨v, _, rfl⟩ := h
    exact areaInteriorLogitProfile_pullback (areaOrbit_band I) _ v
  · have hzero : Y j r = 0 := by
      by_contra hn
      have hm := hY.1.choose_spec.2.2 j (subset_tsupport _ hn)
      exact h (hY.1.choose_spec.2.1 hm)
    simp [chiralOrbitTimeProfile, areaInteriorLogitProfile, h, hzero]

set_option maxHeartbeats 600000 in
/-- The physical orbit map sends the initial chiral mode to the exact
radial coordinate of the prescribed marked inverse. -/
theorem physicalMode_initial {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {I : Band} {H : Harmonics} (B : FlatInverse e H I) (t : ℝ)
    {Y : Profile} (hY : smoothList Y I.range) (j : ModeIndex) :
    physicalMode j (areaEnclosureChiralLogitIsometry B
      (scalarOrbitFrequency B t (scalarLogitTestLabel B t (modeLogitTest hY j)) none)) =
    areaEnclosureScreenCoordinates (2*I.center) (modeScreen c I j (transformShape Y j)) j := by
  let v := areaEnclosureChiralLogitIsometry B
    (scalarOrbitFrequency B t (scalarLogitTestLabel B t (modeLogitTest hY j)) none)
  let w := areaEnclosureScreenCoordinates (2*I.center) (modeScreen c I j (transformShape Y j)) j
  have h₀ : GramData (Y j) :=
    gramData_of_smooth_compact (contDiff_infty.mpr (hY.2.1 j)) (original_compact hY j)
  have hChiral : (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun p =>
      (Real.sqrt (2*p/c.hbar) : ℂ) * transform1 (Y j) p := by
    have h := chiralOrbitFrequency_ae B t (modeLogitTest hY j) none
    change (v : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun p =>
      (Real.sqrt (2*p/c.hbar) : ℂ) *
        transform1 (chiralOrbitTimeProfile I (modeLogitTest hY j).1 none) p at h
    rwa [initialChiralProfile_eq hY j] at h
  have hChiral' := radialLogEquiv_chiral (c := c) h₀ v hChiral
  have hPhysical := radialLogEquiv_marked c (transformed_lowerAll_data hY j).1 w
    (modeScreen_coordinate hY c j)
  let E := radialLogEquiv 2 (by norm_num)
  change physicalMode j v = w
  apply E.injective
  change E (E.symm (modeLogCayley j (radialLogEquiv 1 one_pos (radialSubtypeEquiv v)))) = E w
  rw [LinearIsometryEquiv.apply_symm_apply, hChiral', hPhysical, modeLogCayley_exact c hY j h₀]

end QG.Scalar.Measurements.Area.Resolvent
