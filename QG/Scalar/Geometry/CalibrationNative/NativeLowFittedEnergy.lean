import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarNativeJetsCoefficients
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarNativeJetsNormalization
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedWindowDerivative
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedVelocityCutoff
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshStageInstallPhysical
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

/-! The actual fitted energy on directions below the stage probes and mesh. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate InnerProductSpace ContDiff ENNReal

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Fields
open QG.Scalar.Geometry.NativeStageDifferentiation
open private amplitude_translated normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution

private theorem lowWindow_mesh_zero {s : Schedule} {j : ℕ} {f : Space3 → ℂ}
    {ρ : ℝ} (hf : ∀ k, ρ < ‖k‖ → f k = 0)
    (hGap : ∀ i : Fin (nativeRadialMeshWindows s j).count,
      ρ ≤ radialMeshRadius ((nativeRadialMeshWindows s j).left i)) :
    radialMeshScalarOperator (nativeRadialMeshWindows s j) f = 0 := by
  let W := nativeRadialMeshWindows s j
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  funext k
  change (∑ i, W.window i k • radialMeshLocalReconstruction W.period (W.left i) _
    (fun p => W.window i p • f p) k) = 0
  apply Finset.sum_eq_zero
  intro i _
  have hInput : (fun p => W.window i p • f p) = 0 := by
    funext p
    by_cases h : W.window i p = 0
    · simp [h]
    · have hp := not_not.mp (mt (W.supported i p) h)
      simp [hf p ((hGap i).trans_lt hp.1)]
  rw [hInput]
  simp [radialMeshLocalReconstruction, radialMeshCoefficient]

private theorem low_translate_pair_zero {v p : Amp} {ρ : ℝ}
    (hv : ∀ k, ρ < ‖k‖ → v k = 0) (hp : ∀ k, ‖k‖ ≤ ρ → p k = 0)
    (x : Space3) : pairAmp p (DS.translate x v) = 0 := by
  rw [pairAmp, ← integral_zero (α := Space3) (μ := volume) (G := ℂ)]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    by_cases hk : ‖k‖ ≤ ρ
    · simp [hp k hk]
    · simp [DS.translate, hv k (lt_of_not_ge hk)]

private theorem translate_affine (z v : Amp) (x : Space3) (τ : ℝ) :
    DS.translate x (z + τ • v) = DS.translate x z + τ • DS.translate x v := by
  funext k a
  simp only [DS.translate, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
  ring

private theorem lowEnergy_pair_affine {p z v : Amp} (hp : Amplitude p)
    (hz : Amplitude z) (hv : Amplitude v) (t : ℝ) :
    pairAmp p (z + t • v) = pairAmp p z + (t : ℂ) * pairAmp p v := by
  change pairAmp p (z + (t : ℂ) • v) = _
  rw [pair_add_right hz (amplitude_smul _ hv) hp, pair_smul_right]

private theorem lowEnergy_project_affine {s : Schedule} {j : ℕ} (S : Stage s j)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v) (τ : ℝ) :
    S.project (z + τ • v) = S.project z + τ • S.project v := by
  have hCoord : (fun i => pairAmp (S.modes.b i) (z + τ • v)) =
      (fun i => pairAmp (S.modes.b i) z) + (τ : ℂ) • (fun i => pairAmp (S.modes.b i) v) :=
    funext fun i => lowEnergy_pair_affine (S.modes.valid i) hz hv τ
  change S.project (z + τ • v) = S.project z + (τ : ℂ) • S.project v
  simp only [Stage.project, meshProject, hCoord, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rfl

/-- On every translate of a physical ray the exterior probe power and
the entire projected datum are constant when the direction lies below
the probes and all installed windows. The actual spatial correction is
therefore constant, for the literal normalized quotient or any fixed
extension of it. -/
theorem regularNativeEnergySymbol_low_ray {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
    (E B : Amp → ℝ) {z v : Amp} (hz : Amplitude z) (hv : Amplitude v)
    {ρ : ℝ} (hLow : ∀ k, ρ < ‖k‖ → v k = 0)
    (hProbe : ∀ i k, ‖k‖ ≤ ρ → S.probe i k = 0)
    (hMesh : ∀ i : Fin (nativeRadialMeshWindows s j).count,
      ρ ≤ radialMeshRadius ((nativeRadialMeshWindows s j).left i)) (τ : ℝ) :
    regularNativeEnergySymbol S.probe E B S.project (z + τ • v) =
      E (z + τ • v) +
        ∫ x : Space3, (regularEnergyProbePower S.probe (DS.translate x z)) ^ 2 *
          B (S.project (DS.translate x z)) := by
  have hKernel (x : Space3) : S.project (DS.translate x v) = 0 := by
    have hValid := amplitude_translated hv x
    rw [hInstalled _ hValid]
    funext k
    unfold nativeRadialPhysicalProject
    rw [nativeRadialMeshCoordinate_project_eq_screen _ hValid]
    have hEach (a : Component) :
        radialMeshScalarOperator (nativeRadialMeshWindows s j) (fun p => DS.translate x v p a) = 0 :=
      lowWindow_mesh_zero (fun p hp => by simp [DS.translate, hLow p hp]) hMesh
    have hFibre :
        (fun a => radialMeshScalarOperator (nativeRadialMeshWindows s j)
          (fun p => DS.translate x v p a) k) = 0 := by
      funext a
      exact congrFun (hEach a) k
    rw [hFibre]
    funext a
    simp [radialMeshFibreProjection]
  have hPower (x : Space3) :
      regularEnergyProbePower S.probe (DS.translate x (z + τ • v)) =
        regularEnergyProbePower S.probe (DS.translate x z) := by
    unfold regularEnergyProbePower
    apply Finset.sum_congr rfl
    intro i _
    rw [translate_affine, lowEnergy_pair_affine (S.probes i).1.1
      (amplitude_translated hz x) (amplitude_translated hv x),
      low_translate_pair_zero hLow (hProbe i), mul_zero, add_zero]
  have hProject (x : Space3) :
      S.project (DS.translate x (z + τ • v)) = S.project (DS.translate x z) := by
    rw [translate_affine, lowEnergy_project_affine S (amplitude_translated hz x)
      (amplitude_translated hv x), hKernel, smul_zero, add_zero]
  simp only [regularNativeEnergySymbol, hPower, hProject]

/-- Signed energy identification on the actual germ transfers the free
slope to the installed fitted row. The free derivative is taken on the
same native ray, with the prescribed stage taper. -/
theorem regularNativeEnergySymbol_low_hasDerivAt {s : Schedule} {j : ℕ}
    (S : Stage s j) (b : Fits) (hInstalled : ∀ u, Amplitude u →
      S.project u = nativeRadialPhysicalProject s j u)
    (B : Amp → ℝ) {z v : Amp} (hz : Amplitude z) (hv : Amplitude v)
    {ρ : ℝ} (hLow : ∀ k, ρ < ‖k‖ → v k = 0)
    (hProbe : ∀ i k, ‖k‖ ≤ ρ → S.probe i k = 0)
    (hMesh : ∀ i : Fin (nativeRadialMeshWindows s j).count,
      ρ ≤ radialMeshRadius ((nativeRadialMeshWindows s j).left i))
    (hSigned : (fun τ : ℝ => b.energy j (z + τ • v)) =ᶠ[𝓝 0]
      fun τ => regularNativeEnergySymbol S.probe (regularEnergyNativeFree S) B S.project
        (z + τ • v))
    {d : ℝ} (hFree : HasDerivAt (fun τ : ℝ => regularEnergyNativeFree S (z + τ • v)) d 0) :
    HasDerivAt (fun τ : ℝ => b.energy j (z + τ • v)) d 0 := by
  let C := ∫ x : Space3, (regularEnergyProbePower S.probe (DS.translate x z)) ^ 2 *
    B (S.project (DS.translate x z))
  refine (hFree.add_const C).congr_of_eventuallyEq ?_
  filter_upwards [hSigned] with τ hτ
  exact hτ.trans (regularNativeEnergySymbol_low_ray S hInstalled _ B hz hv hLow hProbe hMesh τ)

private theorem energyNorm_hasDerivAt_affine {y u : Amp} (hy : Amplitude y) (hu : Amplitude u) :
    HasDerivAt (fun τ : ℝ => e₀ (y + τ • u)) (2 * (pairAmp y u).re) 0 := by
  have hRe {f : Amp} (hf : Amplitude f) : (pairAmp f f).re = e₀ f := by
    rw [pair_norm_sq hf, ← Complex.ofReal_pow, Complex.ofReal_re]
    rfl
  have hSym : (pairAmp u y).re = (pairAmp y u).re := by
    rw [← pair_conj y u, Complex.conj_re]
  have hEq (τ : ℝ) :
      e₀ (y + τ • u) =
        e₀ y + τ * (2 * (pairAmp y u).re) + τ ^ 2 * e₀ u := by
    change e₀ (y + (τ : ℂ) • u) = _
    rw [← hRe (amplitude_add hy (amplitude_smul (τ : ℂ) hu)),
      pair_add_left hy (amplitude_smul (τ : ℂ) hu) (amplitude_add hy (amplitude_smul (τ : ℂ) hu)),
      pair_smul_left, pair_add_right hy (amplitude_smul (τ : ℂ) hu) hy,
      pair_add_right hy (amplitude_smul (τ : ℂ) hu) hu, pair_smul_right, pair_smul_right]
    simp only [Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul, hSym, hRe hy, hRe hu]
    ring
  have hId : HasDerivAt (fun τ : ℝ => τ) 1 0 := hasDerivAt_id 0
  have hPoly := ((hId.mul_const (2 * (pairAmp y u).re)).const_add (e₀ y)).fun_add
    ((hId.pow 2).mul_const (e₀ u))
  have hD : HasDerivAt (fun τ : ℝ => e₀ y + τ * (2 * (pairAmp y u).re) + τ ^ 2 * e₀ u)
      (2 * (pairAmp y u).re) 0 := by
    simpa using hPoly
  exact hD.congr_of_eventuallyEq (.of_forall hEq)

private theorem native_affine (R : ℝ) (j : ℕ) (y u : Amp) (τ : ℝ) :
    native R j (y + τ • u) = native R j y + τ • native R j u := by
  funext k a
  simp only [native, dilate, toAmp, weightedAmp, Pi.smul_apply, Pi.add_apply, Complex.real_smul]
  ring

private def taperedNativeEnergy {s : Schedule} {j : ℕ} (S : Stage s j) (u : Amp) : Amp :=
  toEnergy units (weightedAmp u fun k => S.taper ‖k‖)

private theorem taperedNativeEnergy_affine {s : Schedule} {j : ℕ} (S : Stage s j)
    (z v : Amp) (τ : ℝ) :
    taperedNativeEnergy S (z + τ • v) =
      taperedNativeEnergy S z + τ • taperedNativeEnergy S v := by
  funext k a
  simp only [taperedNativeEnergy, toEnergy, weightedAmp, Pi.smul_apply, Pi.add_apply,
    Complex.real_smul]
  ring

theorem regularEnergyNativeFree_hasDerivAt_affine {s : Schedule} {j : ℕ}
    (S : Stage s j) {z v : Amp}
    (hz : Amplitude (toEnergy units (weightedAmp z fun k => S.taper ‖k‖)))
    (hv : Amplitude (toEnergy units (weightedAmp v fun k => S.taper ‖k‖))) :
    HasDerivAt (fun τ : ℝ => regularEnergyNativeFree S (z + τ • v))
      (2 * (pairAmp (toEnergy units (weightedAmp z fun k => S.taper ‖k‖))
        (toEnergy units (weightedAmp v fun k => S.taper ‖k‖))).re) 0 := by
  have h := energyNorm_hasDerivAt_affine hz hv
  change HasDerivAt (fun τ : ℝ => e₀ (taperedNativeEnergy S z + τ • taperedNativeEnergy S v)) _ 0 at h
  have hEq (τ : ℝ) :
      e₀ (taperedNativeEnergy S z + τ • taperedNativeEnergy S v) =
        regularEnergyNativeFree S (z + τ • v) := by rw [← taperedNativeEnergy_affine]; rfl
  exact h.congr_of_eventuallyEq (.of_forall fun τ => (hEq τ).symm)

/-- The low-ray slope of the installed fitted energy minus any common
reference energy germ. The free terms use the prescribed tapers and the
window derivatives multiply the actual native value discrepancies. -/
theorem fittedSchedule_low_hasDerivAt_sub_common (s : Schedule) (b : Fits) (R : ℝ)
    (S : ∀ j, Stage s j) (B : ℕ → Amp → ℝ) (y u : Amp)
    (hy : Amplitude y) (hu : Amplitude u) (hHigh : 2 * r s.floor < R * e₀ y)
    (m : ℝ → ℝ) {m' : ℝ} (hm : HasDerivAt m m' 0)
    (hRows : ∀ j, R * e₀ y ∈ tsupport (s.χ j) →
      let z := native R j y
      let v := native R j u
      (∀ w, Amplitude w → (S j).project w = nativeRadialPhysicalProject s j w) ∧
      Amplitude z ∧ Amplitude v ∧
      Amplitude (toEnergy units (weightedAmp z fun k => (S j).taper ‖k‖)) ∧
      Amplitude (toEnergy units (weightedAmp v fun k => (S j).taper ‖k‖)) ∧
      (∃ ρ : ℝ, (∀ k, ρ < ‖k‖ → v k = 0) ∧
        (∀ i k, ‖k‖ ≤ ρ → (S j).probe i k = 0) ∧
        ∀ i : Fin (nativeRadialMeshWindows s j).count,
          ρ ≤ radialMeshRadius ((nativeRadialMeshWindows s j).left i)) ∧
      ((fun τ : ℝ => b.energy j (z + τ • v)) =ᶠ[𝓝 0]
        fun τ => regularNativeEnergySymbol (S j).probe (regularEnergyNativeFree (S j))
          (B j) (S j).project (z + τ • v))) :
    let e := R * e₀ y
    let w (j : ℕ) (E : ℝ) := s.χ j E ^ 2
    let g' (j : ℕ) := (r j / R) *
      (2 * (pairAmp (toEnergy units (weightedAmp (native R j y) fun k => (S j).taper ‖k‖))
        (toEnergy units (weightedAmp (native R j u) fun k => (S j).taper ‖k‖))).re)
    let e' := R * (2 * (pairAmp y u).re)
    ∃ N : ℕ, (∑ j ∈ Finset.range N, w j e) = 1 ∧
      (∑ j ∈ Finset.range N, deriv (w j) e) = 0 ∧
      HasDerivAt (fun τ : ℝ => fitted s b R (y + τ • u) - m τ)
        ((∑ j ∈ Finset.range N, w j e * (g' j - m')) +
          e' * ∑ j ∈ Finset.range N, deriv (w j) e *
            ((r j / R) * b.energy j (native R j y) - m 0)) 0 := by
  intro e w g' e'
  have hSlope (j : ℕ) (hj : e ∈ tsupport (s.χ j)) :
      HasDerivAt (fun τ : ℝ => (r j / R) * b.energy j (native R j (y + τ • u))) (g' j) 0 := by
    obtain ⟨hInstalled, hz, hv, hzT, hvT, ⟨ρ, hLow, hProbe, hMesh⟩, hSigned⟩ := hRows j hj
    have hNative := regularNativeEnergySymbol_low_hasDerivAt (S j) b hInstalled (B j)
      hz hv hLow hProbe hMesh hSigned (regularEnergyNativeFree_hasDerivAt_affine (S j) hzT hvT)
    simpa only [g', native_affine] using hNative.const_mul (r j / R)
  have he := (energyNorm_hasDerivAt_affine hy hu).const_mul R
  simpa only [zero_smul, add_zero] using
    fittedSchedule_hasDerivAt_sub_common s b R (fun τ : ℝ => y + τ • u) he
      (by simpa only [zero_smul, add_zero] using hHigh) m hm g'
      (fun j hj => hSlope j (by simpa only [zero_smul, add_zero] using hj))

private theorem low_translate_probePower_eq {s : Schedule} {j : ℕ} (S : Stage s j)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v) {ρ : ℝ}
    (hLow : ∀ k, ρ < ‖k‖ → v k = 0) (hProbe : ∀ i k, ‖k‖ ≤ ρ → S.probe i k = 0)
    (x : Space3) (τ : ℝ) :
    regularEnergyProbePower S.probe (DS.translate x (z + τ • v)) =
      regularEnergyProbePower S.probe (DS.translate x z) := by
  unfold regularEnergyProbePower
  apply Finset.sum_congr rfl
  intro i _
  rw [translate_affine, lowEnergy_pair_affine (S.probes i).1.1
    (amplitude_translated hz x) (amplitude_translated hv x),
    low_translate_pair_zero hLow (hProbe i), mul_zero, add_zero]

private theorem nativeLow_project_support {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    {v : Amp} (hv : Amplitude v) {ρ : ℝ} (hLow : ∀ k, ρ < ‖k‖ → v k = 0)
    {k : Space3} (hk : 4 * ρ < ‖k‖) : S.project v k = 0 := by
  rw [hInstalled _ hv]
  unfold nativeRadialPhysicalProject
  rw [nativeRadialMeshCoordinate_project_eq_screen _ hv]
  have hFibre :
      (fun a => radialMeshScalarOperator (nativeRadialMeshWindows s j) (fun p => v p a) k) = 0 := by
    funext a
    exact nativeRadialMeshScalar_zero_above_of_low s j
      (fun p hp => by simp [hLow p hp]) hk
  rw [hFibre]
  funext a
  simp [radialMeshFibreProjection]

/-- The actual translated quotient on low directions retained by the
mesh. The mesh enlarges support by at most four. Above that enlarged
band the probes are insensitive to the direction, so the literal
projected cutoff, probe power and Lebesgue normalization are constant
along the ray. The only residual is the projected slope of `F - E`. -/
theorem regularNativeEnergySymbol_low_retained_integrand {s : Schedule} {j : ℕ}
    (S : Stage s j) (hInstalled : ∀ w, Amplitude w →
      S.project w = nativeRadialPhysicalProject s j w)
    (F E : Amp → ℝ) {z v : Amp} (hz : Amplitude z) (hv : Amplitude v)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hLow : ∀ k, ρ < ‖k‖ → v k = 0)
    (hProbe : ∀ i k, ‖k‖ ≤ 4 * ρ → S.probe i k = 0) (x : Space3) (τ : ℝ) :
    let Z (τ : ℝ) := DS.translate x (z + τ • v)
    let P (τ : ℝ) := S.project (Z τ)
    let A := regularEnergyProbePower S.probe (DS.translate x z)
    let a := regularEnergyProbePower S.probe (S.project (DS.translate x z))
    let d := regularEnergyNormalization S.probe S.cutoff (S.project (DS.translate x z))
    (regularEnergyProbePower S.probe (Z τ)) ^ 2 *
        regularEnergyLocalQuotient S.probe S.cutoff F E (P τ) =
      (A ^ 2 * (S.cutoff a / a ^ 2) / d) * (F (P τ) - E (P τ)) := by
  intro Z P A a d
  have hOuter : regularEnergyProbePower S.probe (Z τ) = A :=
    low_translate_probePower_eq S hz hv hLow
      (fun i k hk => hProbe i k (hk.trans (by linarith))) x τ
  have hP : P τ = S.project (DS.translate x z) + τ • S.project (DS.translate x v) := by
    dsimp only [P, Z]
    rw [translate_affine, lowEnergy_project_affine S
      (amplitude_translated hz x) (amplitude_translated hv x)]
  have hProjected (y : Space3) : regularEnergyProbePower S.probe (DS.translate y (P τ)) =
      regularEnergyProbePower S.probe (DS.translate y (S.project (DS.translate x z))) := by
    rw [hP]
    exact low_translate_probePower_eq S (stage_project_amplitude S _)
      (stage_project_amplitude S _)
      (fun k hk => nativeLow_project_support S hInstalled (amplitude_translated hv x)
        (fun p hp => by simp [DS.translate, hLow p hp]) hk) hProbe y τ
  have hPower : regularEnergyProbePower S.probe (P τ) = a := by
    have hZero (w : Amp) : DS.translate (0 : Space3) w = w := by
      funext k a
      simp [DS.translate, cis]
    simpa only [hZero, a] using hProjected 0
  have hNorm : regularEnergyNormalization S.probe S.cutoff (P τ) = d := by
    simp only [regularEnergyNormalization, d, hProjected]
  rw [hOuter, regularEnergyLocalQuotient, hPower, hNorm]
  ring

/-- The integrated first coefficient of the signed fitted symbol on a
low direction. On the actual compact extension and signed-symbol germs,
only the literal tapered free slope and the projected reduced-energy
slope remain. The window may retain part of the direction. -/
theorem regularNativeEnergySymbol_low_retained_hasDerivAt {s : Schedule} {j : ℕ}
    (S : Stage s j) (b : Fits)
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    (F : Amp → ℝ) {z v : Amp} (hz : Amplitude z) (hv : Amplitude v)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hLow : ∀ k, ρ < ‖k‖ → v k = 0)
    (hProbe : ∀ i k, ‖k‖ ≤ 4 * ρ → S.probe i k = 0)
    (c : EuclideanSpace ℂ (Fin S.modes.d) → ℝ) (hc : ContDiff ℝ 1 c)
    (hZero : ∀ p, regularEnergyMeshLocal S.modes S.mesh (regularEnergyProbePower S.probe) p ≤ S.edge →
      c p = 0) :
    let E := regularEnergyNativeFree S
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
    let w (τ : ℝ) := z + τ • v
    let Z (τ : ℝ) (x : Space3) := DS.translate x (w τ)
    let P (τ : ℝ) (x : Space3) := S.project (Z τ x)
    let a (τ : ℝ) (x : Space3) := regularEnergyProbePower S.probe (Z τ x)
    let label (τ : ℝ) (x : Space3) :=
      WithLp.toLp 2 (fun i => pairAmp (S.modes.b i) (Z τ x))
    let power (x : Space3) := regularEnergyProbePower S.probe (P 0 x)
    let d (x : Space3) := regularEnergyNormalization S.probe S.cutoff (P 0 x)
    let W (x : Space3) := a 0 x ^ 2 * (S.cutoff (power x) / (power x) ^ 2) / d x
    (∀ δ > (0 : ℝ), ∀ᶠ τ in 𝓝 0, Amplitude (w τ) ∧
      lpNorm (fun k => w τ k sc - w 0 k sc) 2 volume < δ) →
    ContDiffAt ℝ 1 (E ∘ w) 0 →
    ContDiff ℝ 1 (fun p : ℝ × Space3 => a p.1 p.2) →
    ContDiff ℝ 1 (fun p : ℝ × Space3 => label p.1 p.2) →
    (∀ᶠ τ in 𝓝 0, ∀ x : Space3, a τ x ^ 2 * c (label τ x) = a τ x ^ 2 * Q (P τ x)) →
    ((fun τ : ℝ => b.energy j (w τ)) =ᶠ[𝓝 0]
      fun τ => regularNativeEnergySymbol S.probe E Q S.project (w τ)) →
    ∃ H : ℝ, HasDerivAt (fun τ : ℝ => b.energy j (w τ))
      (deriv (E ∘ w) 0 +
        ∫ x in Metric.closedBall (0 : Space3) H,
          W x * deriv (fun τ : ℝ => F (P τ x) - E (P τ x)) 0) 0 := by
  intro E Q w Z P a label power d W hZ hFree hPower hLabel hExtension hSigned
  have hAgree : ∀ᶠ τ in 𝓝 0,
      E (w τ) + (∫ x : Space3, a τ x ^ 2 * c (label τ x)) =
        regularNativeEnergySymbol S.probe E Q S.project (w τ) := by
    filter_upwards [hExtension] with τ hτ
    unfold regularNativeEnergySymbol
    exact congrArg (E (w τ) + ·) (integral_congr_ae (.of_forall hτ))
  have hw₀ : Amplitude (w 0) := by simpa only [w, zero_smul, add_zero] using hz
  obtain ⟨H,hSmooth,hCoeffs⟩ := regularEnergyPreparedScalar_native_integrated_coefficients
    S F E c w 1 hw₀ hZ hc hZero hFree hPower hLabel hAgree
  have hDer := (hSmooth.differentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)).hasDerivAt
  refine ⟨H,(hDer.congr_of_eventuallyEq hSigned).congr_deriv ?_⟩
  have hCoeff :
      deriv (fun τ => regularNativeEnergySymbol S.probe E Q S.project (w τ)) 0 =
        deriv (E ∘ w) 0 +
          ∫ x in Metric.closedBall (0 : Space3) H, deriv (fun τ => a τ x ^ 2 * c (label τ x)) 0 := by
    simpa only [QG.Geometry.rayCoeff_one] using hCoeffs 1 le_rfl
  rw [hCoeff]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x => by
    have hEq : (fun τ : ℝ => a τ x ^ 2 * c (label τ x)) =ᶠ[𝓝 0]
        fun τ => W x * (F (P τ x) - E (P τ x)) := by
      filter_upwards [hExtension] with τ hτ
      have hI := regularNativeEnergySymbol_low_retained_integrand S hInstalled
        F E hz hv hρ hLow hProbe x τ
      have hZ₀ : w 0 = z := by simp only [w, zero_smul, add_zero]
      simpa only [W, power, d, P, a, Z, hZ₀] using (hτ x).trans hI
    change deriv (fun τ => a τ x ^ 2 * c (label τ x)) 0 =
      W x * deriv (fun τ => F (P τ x) - E (P τ x)) 0
    rw [hEq.deriv_eq, deriv_const_mul_field]

/-- A common bound for the active native slope residuals enters the
scheduled residual with coefficient one. The other contribution is
the actual window slopes times the native value residuals. The native
slope input can be supplied by the integrated low retained formula. -/
theorem fittedSchedule_sub_common_le_of_nativeResiduals
    (s : Schedule) (b : Fits) (R : ℝ) (y u : Amp)
    (hy : Amplitude y) (hu : Amplitude u) (hHigh : 2 * r s.floor < R * e₀ y)
    (m : ℝ → ℝ) {m' : ℝ} (hm : HasDerivAt m m' 0) (g' : ℕ → ℝ) {η : ℝ}
    (hRows : ∀ j, R * e₀ y ∈ tsupport (s.χ j) →
      HasDerivAt (fun τ : ℝ => (r j / R) * b.energy j (native R j (y + τ • u))) (g' j) 0 ∧
        |g' j - m'| ≤ η) :
    let e := R * e₀ y
    let w (j : ℕ) (E : ℝ) := s.χ j E ^ 2
    let e' := R * (2 * (pairAmp y u).re)
    ∃ N : ℕ, ∃ D : ℝ,
      HasDerivAt (fun τ : ℝ => fitted s b R (y + τ • u) - m τ) D 0 ∧
      |D| ≤ η + |e'| * ∑ j ∈ Finset.range N, |deriv (w j) e| *
        |(r j / R) * b.energy j (native R j y) - m 0| := by
  intro e w e'
  have he := (energyNorm_hasDerivAt_affine hy hu).const_mul R
  have hH : 2 * r s.floor < R * e₀ (y + (0 : ℝ) • u) := by
    simpa only [zero_smul, add_zero] using hHigh
  obtain ⟨N,hOne,_,hD⟩ :=
    fittedSchedule_hasDerivAt_sub_common s b R (fun τ : ℝ => y + τ • u) he hH m hm g'
      (fun j hj => (hRows j (by simpa only [zero_smul, add_zero] using hj)).1)
  simp only [zero_smul, add_zero] at hOne hD
  change (∑ j ∈ Finset.range N, w j e) = 1 at hOne
  refine ⟨N,_,hD,?_⟩
  change |(∑ j ∈ Finset.range N, w j e * (g' j - m')) +
    e' * ∑ j ∈ Finset.range N, deriv (w j) e *
      ((r j / R) * b.energy j (native R j y) - m 0)| ≤ _
  apply (abs_add_le _ _).trans
  apply add_le_add
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range N, w j e * η := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : e ∈ tsupport (s.χ j)
        · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hRows j hj).2 (sq_nonneg _)
        · have hOff : s.χ j e = 0 := by
            by_contra hn
            exact hj (subset_tsupport _ hn)
          simp [w, hOff]
      _ = η := by rw [← Finset.sum_mul, hOne, one_mul]
  · rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
      (fun j => deriv (w j) e * ((r j / R) * b.energy j (native R j y) - m 0)) (Finset.range N)

/-- The derivative residual on the literal fitted Hamiltonian ray is
the derivative of the physical amplitude difference reading within the
original activation slab. Keeping the derivative within the slab also
covers endpoints where the fitted-path law is only supplied on one side. -/
theorem fittedPath_low_reading_derivative_of_energy_residual {J : ℝ}
    {a : QG.Canonical.BH.Pair J} {s : Schedule} (P : FittedPath s a) (i : Bool) (R : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * activation s R / R))
    (hMotion : ∀ q ∈ Icc 0 (2 * activation s R / R), motion s P.symbols R (P.z i R) q)
    {v : Amp} (hv : Annular v) (m : ℝ → ℝ) {m' D : ℝ} (hm : HasDerivAt m m' 0)
    (hReference : HasDerivAt
      (fun q => 2 * (pairAmp (toAmp units (QG.Canonical.ClockMargins.referencePath a i q)) v).im) m' t)
    (hResidual : HasDerivAt
      (fun τ : ℝ => fitted s P.symbols R (P.z i R t + τ • toEnergy units v) - m τ) D 0) :
    HasDerivWithinAt
      (fun q => 2 * (pairAmp
        (toAmp units (P.z i R q - QG.Canonical.ClockMargins.referencePath a i q)) v).im)
      D (Icc 0 (2 * activation s R / R)) t := by
  obtain ⟨f',hReading,hFit⟩ := (hMotion t ht).2.2 v hv
  have hD := (hFit.sub hm).unique hResidual
  refine ((hReading.sub hReference).hasDerivWithinAt.congr_deriv hD).congr_of_mem ?_ ht
  intro q hq
  have hF := (hMotion q hq).2.1
  have hR : Amplitude (toAmp units (QG.Canonical.ClockMargins.referencePath a i q)) := by
    unfold QG.Canonical.ClockMargins.referencePath
    exact ((a.ref i).evolution.lift _).2.2.1
  rw [toAmp_sub_eq, ← ampLp_inner (amplitude_sub hF hR) hv.1, ampLp_sub hF hR,
    inner_sub_left, Complex.sub_im, ampLp_inner hF hv.1, ampLp_inner hR hv.1]
  simp only [Pi.sub_apply]
  ring

/-- A projected scalar slope represented by the Fourier transform of a
physical configuration correction and momentum current has a quadratic
low-ball bound. This applies to every translated low test, independently
of whether that test survives the mesh. -/
theorem stage_project_lowVelocity_pair_le {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    {U : Function3} {V : Vector3} (hU : Integrable U) (hV : ∀ i, Integrable (V i))
    {G v : Amp} (hScalar : scalar G = G)
    (hSpectrum : ∀ᵐ k ∂volume, G k sc = scalarVelocitySpectrum units.hbar U V k)
    (hv : Amplitude v) {ρ : ℝ} (hρ : 0 ≤ ρ) (hLow : ∀ k, ρ < ‖k‖ → v k = 0) :
    ‖pairAmp G (S.project v)‖ ≤
      (16 * (Real.sqrt (4 * Real.pi / 3) * scalarVelocityFourierFactor /
        Real.sqrt (2 * units.hbar))) * scalarVelocityL1 U V * ρ ^ 2 * normAmp v := by
  let q := S.project v
  have hq : Amplitude q := stage_project_amplitude S v
  let φ : Space3 → ℂ := fun k => q k sc
  let v₂ := (hq.1 sc).toLp φ
  obtain ⟨g₂, hRep, hPrice⟩ := scalarVelocitySpectrum_low_pair units.quantum hU hV
    (show 0 ≤ 4 * ρ by positivity)
  have hPair : ⟪g₂, v₂⟫_ℂ = pairAmp G q := by
    rw [L2.inner_def, pairAmp]
    apply integral_congr_ae
    filter_upwards [hRep, (hq.1 sc).coeFn_toLp, hSpectrum] with k hk hr hS
    simp only [RCLike.inner_apply', hk, v₂, φ] at *
    rw [show v₂ k = q k sc from hr, Fintype.sum_sum_type]
    have hTT (a : Axis × Axis) : G k (.inl a) = 0 := by
      exact (congrFun (congrFun hScalar k) (.inl a)).symm
    simp only [hTT, map_zero, zero_mul, Finset.sum_const_zero, Fintype.sum_unique, zero_add]
    by_cases hBall : k ∈ Metric.closedBall (0 : Space3) (4 * ρ)
    · rw [indicator_of_mem hBall, ← hS]
      rfl
    · have hk' : 4 * ρ < ‖k‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hBall
      have hq₀ : q k = 0 := nativeLow_project_support S hInstalled hv hLow hk'
      simp [hq₀]
  have hv₂ : ‖v₂‖ ≤ normAmp v := by
    rw [Lp.norm_toLp, toReal_eLpNorm, ← normAmp_scalar_eq_lpNorm hq]
    exact (normAmp_scalar_part_le hq).trans (S.normControl v hv)
  rw [← hPair]
  refine (hPrice v₂).trans ?_
  apply (mul_le_mul_of_nonneg_left hv₂ ?_).trans_eq
  · ring
  · have hL1 : 0 ≤ scalarVelocityL1 U V :=
      add_nonneg (integral_nonneg fun _ => norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    have hC : 0 ≤ scalarVelocityFourierFactor := by unfold scalarVelocityFourierFactor; positivity
    positivity

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
