import QG.Scalar.Measurements.Area.Resolvent.Comparison
import QG.Scalar.Measurements.Area.Resolvent.Cutoff
import QG.Scalar.Measurements.Area.ParameterTail
import QG.Scalar.Measurements.Area.Resolvent.AreaResolventWindow

/-! Physical trial bounds for the resolvent window on a supplied joint orbit. -/

noncomputable section

open Filter MeasureTheory Set QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.Resolvent

open private areaColumnTrial_le_one from QG.Scalar.Measurements.Area.Resolvent.AreaIntervalResolvent
open private area_square_norm_le_of_close from QG.Scalar.Measurements.Area.Resolvent.AreaResolventWindow
open private generated_adjoint_mem from QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualWindow
open private generatedStarAlgebra generatedStarAlgebra_coe from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private interval_generated_idem from QG.Scalar.Measurements.Area.Modular.AreaFrameAlgebra

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

private theorem columnTrial_residual {K : Hilbert} (s : ℝ) (v o : K.E) (X : Op K) :
    areaColumnTrial s v v o X = ‖v‖^2 - ‖v-X v‖^2 - s*‖X.adjoint o‖^2 := by
  rw [areaColumnTrial, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
  ring

private theorem supremum_le_one (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 ≤ s) :
    areaMonopoleFockPrimalSupremum B t u s ≤ 1 := by
  have ho : ‖x.F.o‖ = 1 := by rw [← x.Q.vacuum]; exact Cutoffs.vacuumNorm x.D
  have hv := ((x.F.D (frameRep (u : AreaMonopoleOneBody B t))).norm_map _).trans ho
  unfold areaMonopoleFockPrimalSupremum
  refine csSup_le ⟨_, 1, ?_, rfl⟩ ?_
  · rw [← generatedStarAlgebra_coe]
    exact (generatedStarAlgebra _).one_mem
  · rintro _ ⟨X, _, rfl⟩
    exact areaColumnTrial_le_one hs _ _ hv X

private theorem baseline_le_supremum (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) {s : ℝ} (hs : 0 < s) :
    (1+s)⁻¹ ≤ areaMonopoleFockPrimalSupremum B t u s := by
  let P : Op x.H := (((1+s)⁻¹ : ℝ) : ℂ) • 1
  let v := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
  have ho : ‖x.F.o‖ = 1 := by rw [← x.Q.vacuum]; exact Cutoffs.vacuumNorm x.D
  have hv : ‖v‖ = 1 := ((x.F.D (frameRep (u : AreaMonopoleOneBody B t))).norm_map _).trans ho
  have hP : P ∈ generated (areaMonopoleOrdinaryWeyls B t) := by
    rw [← generatedStarAlgebra_coe]
    exact (generatedStarAlgebra _).smul_mem (generatedStarAlgebra _).one_mem _
  have hVal : areaColumnTrial s v v x.F.o P = (1+s)⁻¹ := by
    have hp : 0 ≤ (1+s)⁻¹ := by positivity
    have ha : P.adjoint = P := by
      change star ((((1+s)⁻¹ : ℝ) : ℂ) • (1 : Op x.H)) = _
      simp only [P, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    rw [areaColumnTrial, ha]
    simp only [P, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, hv, ho, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hp, Complex.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
    field_simp
    ring
  rw [← hVal]
  unfold areaMonopoleFockPrimalSupremum
  refine le_csSup ⟨1, ?_⟩ ⟨P, hP, rfl⟩
  rintro _ ⟨X, _, rfl⟩
  exact areaColumnTrial_le_one hs.le _ _ hv X

private theorem sq_norm_difference_le {K : Hilbert} (a b : K.E) {ε M : ℝ}
    (hε : 0 ≤ ε) (hClose : ‖a-b‖ ≤ ε) (ha : ‖a‖ ≤ M) :
    ‖a‖^2 - ‖b‖^2 ≤ 2*M*ε := by
  by_cases h : ‖b‖ ≤ ‖a‖
  · have hn := (norm_sub_norm_le a b).trans hClose
    have hm : ‖a‖+‖b‖ ≤ 2*M := by linarith
    nlinarith only [mul_le_mul hn hm (by positivity : 0 ≤ ‖a‖+‖b‖) hε]
  · have hM : 0 ≤ M := (norm_nonneg _).trans ha
    have hsq := pow_le_pow_left₀ (norm_nonneg a) (le_of_not_ge h) 2
    linarith only [hsq, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM) hε]

private theorem dilated_orbit_gram (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (g : Amp) (f h : ℝ → Amp)
    (hg : Amplitude g) (hf : ∀ r, Amplitude (f r)) (hh : ∀ r, Amplitude (h r))
    (hGram : ∀ i j, ⟪ampLp (orbitLabels g f h i), ampLp (orbitLabels g f h j)⟫_ℂ =
      ⟪ampLp (scalarOrbitLabels B t u i), ampLp (scalarOrbitLabels B t u j)⟫_ℂ)
    {L : ℝ} (hL : 0 < L) (i j : Option (Bool × ℝ)) :
    ⟪ampLp (orbitLabels (dilate L g) (fun r => dilate L (f r)) (fun r => dilate L (h r)) i),
      ampLp (orbitLabels (dilate L g) (fun r => dilate L (f r)) (fun r => dilate L (h r)) j)⟫_ℂ =
    ⟪ampLp (scalarOrbitLabels B t u i), ampLp (scalarOrbitLabels B t u j)⟫_ℂ := by
  have hA (i : Option (Bool × ℝ)) : Amplitude (orbitLabels g f h i) := by
    cases i with
    | none => exact hg
    | some br =>
      rcases br with ⟨b,r⟩
      cases b
      · exact hf r
      · exact hh r
  have hEq (i : Option (Bool × ℝ)) :
      orbitLabels (dilate L g) (fun r => dilate L (f r)) (fun r => dilate L (h r)) i =
        dilate L (orbitLabels g f h i) := by
    cases i with
    | none => rfl
    | some br =>
      rcases br with ⟨b,r⟩
      cases b <;> rfl
  rw [hEq i, hEq j, ampLp_inner (dilate_valid hL (hA i)) (dilate_valid hL (hA j)), dilate_pair hL,
    ← ampLp_inner (hA i) (hA j), hGram]

set_option maxHeartbeats 1800000 in
/-- For the supplied joint orbit, physical primal and dual trials bound the
original ordinary scalar supremum on the actual interval. -/
theorem physicalWindow_trials (w : Field x) (B : FlatInverse e H I) (S : Set Species)
    (A : Shear c) (T : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = A.boundary T b)
    {factors : Factors x} (hAssigned : Assigned x factors)
    {Y : Profile} (hYS : chosen S Y) (hY : smoothList Y I.range)
    (t : ℝ) (u : areaMonopolePhysicalLogitRealSpan B t) (f h : ℝ → Amp)
    (hf : OrbitBounds c f) (hh : OrbitBounds c h)
    (hfI : ∀ L : ℝ, 0 < L → ∀ r,
      unitaryOp (w.W (dilate L (f r))) ∈ intervalAlgebra w B S L)
    (hhE : ∀ r Z, chosen S Z → smoothList Z I.range → (pairAmp (h r) (B.test Z)).im = 0)
    (hGram : ∀ i j, ⟪ampLp (orbitLabels (B.test Y) f h i), ampLp (orbitLabels (B.test Y) f h j)⟫_ℂ =
      ⟪ampLp (scalarOrbitLabels B t u i), ampLp (scalarOrbitLabels B t u j)⟫_ℂ)
    (hMoment : Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (u : AreaMonopoleOneBody B t) p‖^2 * |2 * Real.pi * p|^2) (areaMonopoleLogitMeasure c)) :
    ∃ γ C K : ℝ, 0 < γ ∧ 0 ≤ C ∧ 0 ≤ K ∧ ∀ᶠ L in atTop,
      1 ≤ L ∧ ∀ (hL : 0 < L) (s : ℝ), 0 < s →
      let M := intervalAlgebra w B S L
      let v := intervalRead w B L Y x.o
      let X := physicalPrimalOrbitTrial w (B.test Y) f hf L hL s
      let Q := physicalDualOrbitTrial w h hh L hL s
      let P := areaMonopoleFockPrimalSupremum B t u s
      let ε := C * L^(-γ)
      let d := (1+Real.sqrt s)*ε
      X ∈ generated M ∧ ‖X‖ ≤ C*(1+Real.log L) ∧
      P - areaColumnTrial s v v x.o X ≤
        (1+s) * (K*(L⁻¹)^2*(1+|Real.log s|)^2 + 2*(1+C*(1+Real.log L))*ε) ∧
      Q ∈ commutant M ∧ ‖Q‖ ≤ Real.sqrt s/2 ∧
      ‖v-Q x.o‖^2 + s⁻¹*‖Q.adjoint v‖^2 ≤ P + (4*d+2*d^2) := by
  obtain ⟨γ,C,hγ,hC,hComp⟩ := physicalCentral_trial_comparison w B S A T b hBoundary
    hAssigned hYS hY f h hf hh hfI hhE
  obtain ⟨K,hK,hCut⟩ := ordinaryPrimal_cutoff_loss B t u hMoment
  refine ⟨γ,C,K,hγ,hC,hK,?_⟩
  have ho : x.J x.F.o = x.o := by rw [← x.Q.vacuum]; exact fieldMap_preserves_vacuum hAssigned
  have hg := (B.finite Y hY).1
  filter_upwards [hComp] with L hCL
  refine ⟨hCL.1, fun hL s hs => ?_⟩
  intro M v X Q P ε d
  let v₀ := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
  let Q₀ := areaMonopoleFockDualTrial B t u s
  obtain ⟨hXm,hQm,_,hXn,hQn,_,_,hXres,hXadj,hQres,_,hQadj⟩ := hCL.2 hL s hs
  have hInv : 0 < L⁻¹ := inv_pos.mpr hL
  have htr := ordinaryOrbit_trial_transfer B t u x.J (dilate L (B.test Y))
    (fun r => dilate L (f r)) (fun r => dilate L (h r)) (dilate_valid hL hg)
    (fun r => dilate_valid hL (hf.valid r)) (fun r => dilate_valid hL (hh.valid r))
    (dilated_amp_continuous hL hf.valid hf.continuous) (dilated_amp_continuous hL hh.valid hh.continuous)
    (dilated_orbit_gram B t u (B.test Y) f h hg hf.valid hh.valid hGram hL) s hInv
  dsimp only at htr
  rw [ho] at htr
  obtain ⟨_,_,hPr,hQr,hQa⟩ := htr
  let X' := ordinaryPrimalOrbitZ x.J (dilate L (B.test Y)) (fun r => dilate L (f r))
    (fun r => dilate_valid hL (hf.valid r)) (dilated_amp_continuous hL hf.valid hf.continuous)
    s L⁻¹ hInv * (unitaryOp (areaOrdinaryWeyl (x := x) x.J (dilate L (B.test Y)))).adjoint
  let Q' := ordinaryDualOrbitTrial x.J (fun r => dilate L (h r))
    (fun r => dilate_valid hL (hh.valid r)) (dilated_amp_continuous hL hh.valid hh.continuous) s
  let v' := areaOrdinaryWeyl (x := x) x.J (dilate L (B.test Y)) x.o
  change areaColumnTrial s v' v' x.o X' =
    areaColumnTrial s v₀ v₀ x.F.o (areaMonopoleFockPrimalTrial B t u s L⁻¹) at hPr
  change ‖v' - Q' x.o‖ = ‖v₀-Q₀ x.F.o‖ at hQr
  change ‖Q'.adjoint v'‖ = ‖Q₀.adjoint v₀‖ at hQa
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hεd : ε ≤ d := by dsimp only [d]; nlinarith [Real.sqrt_nonneg s]
  have ho₁ : ‖x.o‖ = 1 := Cutoffs.vacuumNorm x.D
  have hv : ‖v‖ = 1 := ((w.W (dilate L (B.test Y))).norm_map _).trans ho₁
  have hv' : ‖v'‖ = 1 := ((areaOrdinaryWeyl (x := x) x.J (dilate L (B.test Y))).norm_map _).trans ho₁
  let N := C*(1+Real.log L)
  have hN : 0 ≤ N := mul_nonneg hC (by linarith [Real.log_nonneg hCL.1])
  have hRes : ‖v-X v‖ ≤ 1+N :=
    (norm_sub_le _ _).trans (add_le_add hv.le ((X.le_opNorm v).trans (by rw [hv,mul_one]; exact hXn)))
  have hAdj : ‖X.adjoint x.o‖ ≤ 1+N := by
    refine (X.adjoint.le_opNorm x.o).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, ho₁, mul_one]
    exact hXn.trans (by linarith)
  have hRs := sq_norm_difference_le (v-X v) (v'-X' v') hε hXres hRes
  have hAs := sq_norm_difference_le (X.adjoint x.o) (X'.adjoint x.o) hε hXadj hAdj
  have hPrLoss : areaColumnTrial s v' v' x.o X' - areaColumnTrial s v v x.o X ≤
      (1+s)*(2*(1+N)*ε) := by
    rw [columnTrial_residual, columnTrial_residual, hv, hv']
    linarith only [hRs, mul_le_mul_of_nonneg_left hAs hs.le]
  have hLow : P - areaColumnTrial s v v x.o X ≤
      (1+s)*(K*(L⁻¹)^2*(1+|Real.log s|)^2 + 2*(1+N)*ε) := by
    have h := hCut s L⁻¹ hs hInv
    rw [← hPr] at h
    linarith only [h,hPrLoss]
  have hM : generated M = M := interval_generated_idem _
  refine ⟨hM.symm ▸ hXm, hXn, hLow, hQm, hQn, ?_⟩
  have hNorm (U : Op x.H) (z : x.H.E) :
      ‖((↑(Real.sqrt s)⁻¹ : ℂ) • U.adjoint z)‖^2 = s⁻¹ * ‖U.adjoint z‖^2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow, Real.sq_sqrt hs.le]
  have hId : P = ‖v'-Q' x.o‖^2 + ‖((↑(Real.sqrt s)⁻¹ : ℂ) • Q'.adjoint v')‖^2 := by
    rw [hNorm, hQr, hQa]
    exact areaMonopoleFockPrimalSupremum_eq B t u hs
  have hP : P ≤ 1 := supremum_le_one B t u hs.le
  rw [hId] at hP
  have hR : ‖v'-Q' x.o‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    linarith only [hP, sq_nonneg ‖((↑(Real.sqrt s)⁻¹ : ℂ) • Q'.adjoint v')‖]
  have hAd : ‖((↑(Real.sqrt s)⁻¹ : ℂ) • Q'.adjoint v')‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    linarith only [hP, sq_nonneg ‖v'-Q' x.o‖]
  have h₁ := area_square_norm_le_of_close (v-Q x.o) (v'-Q' x.o) hQres hR
  have h₂ := area_square_norm_le_of_close
    ((↑(Real.sqrt s)⁻¹ : ℂ) • Q.adjoint v) ((↑(Real.sqrt s)⁻¹ : ℂ) • Q'.adjoint v')
    (hQadj.trans hεd) hAd
  rw [hNorm] at h₂
  rw [hId]
  linarith only [h₁,h₂]

end QG.Scalar.Measurements.Area.Resolvent
