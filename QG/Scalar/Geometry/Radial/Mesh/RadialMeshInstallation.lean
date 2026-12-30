import QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Orthonormal stage coordinates for a finite family of actual continuous amplitudes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 2048

open private ampLp_sum from QG.Scalar.Geometry.Normalization.EpochProjection

/-- A stage coordinate certificate expressed in the original continuous
amplitudes and their Fourier Lebesgue inner product. -/
structure RadialMeshCoordinates {ι : Type} [Fintype ι] (v : ι → Amp) where
  modes : DS.Modes
  coordinate : ι → Fin modes.d → ℂ
  exactMode : ∀ q, v q = ∑ i, coordinate q i • modes.b i
  basisCombination : ∀ i, ∃ a : ι → ℂ, modes.b i = ∑ q, a q • v q
  rankBound : modes.d ≤ Fintype.card ι

private theorem amplitude_sum_valid {ι : Type} [Fintype ι] {v : ι → Amp}
    (hv : ∀ i, Amplitude (v i)) (c : ι → ℂ) :
    Amplitude (∑ i, c i • v i) :=
  Finset.sum_induction _ Amplitude (fun _ _ => amplitude_add) zero_amplitude
    (fun i _ => amplitude_smul _ (hv i))

/-- Obtain exact coordinates by orthonormalizing in Lebesgue L² and
taking continuous representatives in the original span. -/
def radialMeshCoordinatesOfContinuous {ι : Type} [Fintype ι] (v : ι → Amp)
    (hv : ∀ i, Amplitude (v i)) (hC : ∀ i, Continuous (v i)) :
    RadialMeshCoordinates v := by
  let V := Submodule.span ℂ (range (ampLp ∘ v))
  haveI : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite _ (finite_range _)
  let b := stdOrthonormalBasis ℂ V
  have hExists (i : Fin (Module.finrank ℂ V)) : ∃ c : ι → ℂ,
      ∑ q, c q • ampLp (v q) = (b i).val :=
    (Submodule.mem_span_range_iff_exists_fun (R := ℂ)).mp (b i).property
  let a (i : Fin (Module.finrank ℂ V)) : ι → ℂ := (hExists i).choose
  let e (i : Fin (Module.finrank ℂ V)) : Amp := ∑ q, a i q • v q
  have he (i) : Amplitude (e i) := amplitude_sum_valid hv (a i)
  have heC (i) : Continuous (e i) := by
    convert (continuous_finsetSum Finset.univ (fun q _ =>
      (hC q).const_smul (a i q)) : Continuous (fun k => ∑ q, a i q • v q k)) using 1
    funext k
    simp only [e, Finset.sum_apply, Pi.smul_apply]
  have heLp (i) : ampLp (e i) = (b i).val := by
    rw [show e i = _ from rfl, ampLp_sum _ _ (fun q => amplitude_smul (a i q) (hv q))]
    simp only [ampLp_smul _ (hv _)]
    exact (hExists i).choose_spec
  let w (q : ι) : V := ⟨ampLp (v q), Submodule.subset_span (mem_range_self q)⟩
  let c (q : ι) (i : Fin (Module.finrank ℂ V)) := (b.repr (w q)).ofLp i
  refine {
    modes := {
      d := Module.finrank ℂ V
      b := e
      valid := he
      ortho := fun i j => ?_ }
    coordinate := c
    exactMode := fun q => ?_
    basisCombination := fun i => ⟨a i, rfl⟩
    rankBound := finrank_range_le_card (ampLp ∘ v) }
  · rw [← ampLp_inner (he i) (he j), heLp, heLp]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  · have hc : ampLp (∑ i, c q i • e i) = ampLp (v q) := by
      rw [ampLp_sum _ _ (fun i => amplitude_smul (c q i) (he i))]
      simp only [ampLp_smul _ (he _), heLp]
      have hb := congrArg (V.subtype : V →ₗ[ℂ] RealFrameAmbient) (b.sum_repr (w q))
      simpa only [map_sum, map_smul, Submodule.subtype_apply, w, c] using hb
    have hAe : v q =ᵐ[volume] (∑ i, c q i • e i) :=
      (frameRep_ampLp (hv q)).symm.trans
        ((congrArg frameRep hc).symm ▸ frameRep_ampLp (amplitude_sum_valid he (c q)))
    apply Measure.eq_of_ae_eq hAe (hC q)
    convert (continuous_finsetSum Finset.univ (fun i _ =>
      (heC i).const_smul (c q i)) : Continuous (fun k => ∑ i, c q i • e i k)) using 1
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply]



open private radialMeshCoordinates radialMeshNonzero radialMeshWeight
  from QG.Scalar.Geometry.Radial.Mesh.RadialMeshLocalModes
open private momentumMeshWindow momentumMeshWindow_supported retainedIndex from QG.Scalar.Geometry.Radial.Mesh.RadialMeshRetainedWindows

private def ambientLogCoordinates (T : ℝ) (p : ({(0 : Space3)}ᶜ : Set Space3)) :
    Angle × AddCircle T :=
  ((homeomorphUnitSphereProd Space3 p).1, (radialMeshLog ‖p.val‖ : ℝ))

private theorem ambientLogCoordinates_continuous (T : ℝ) :
    Continuous (ambientLogCoordinates T) := by
  have hLog : Continuous (fun k : ({(0 : Space3)}ᶜ : Set Space3) => radialMeshLog ‖k.val‖) := by
    unfold radialMeshLog
    apply Continuous.div_const
    rw [continuous_iff_continuousAt]
    intro k
    have hk : k.val ≠ (0 : Space3) := mem_compl_singleton_iff.mp k.property
    exact ContinuousAt.comp' (f := fun p : ({(0 : Space3)}ᶜ : Set Space3) => ‖p.val‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hk))
      (show ContinuousAt (fun p : ({(0 : Space3)}ᶜ : Set Space3) => ‖p.val‖) k from
        continuous_subtype_val.norm.continuousAt)
  have hQ : Continuous (fun x : ℝ => (x : AddCircle T)) := continuous_quotient_mk'
  exact (continuous_fst.comp (homeomorphUnitSphereProd Space3).continuous).prodMk (hQ.comp hLog)

private theorem native_window_continuousOn (m : ℤ) :
    ContinuousOn (momentumMeshWindow m) ({(0 : Space3)}ᶜ : Set Space3) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hd : Continuous (fun k : ({(0 : Space3)}ᶜ : Set Space3) => radialMeshLog ‖k.val‖) := by
    unfold radialMeshLog
    apply Continuous.div_const
    rw [continuous_iff_continuousAt]
    intro k
    exact ContinuousAt.comp' (f := fun p : ({(0 : Space3)}ᶜ : Set Space3) => ‖p.val‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp k.property)))
      (show ContinuousAt (fun p : ({(0 : Space3)}ᶜ : Set Space3) => ‖p.val‖) k from
        continuous_subtype_val.norm.continuousAt)
  convert (logMeshWindow_smooth m).continuous.comp hd using 1
  funext k
  exact ite_eq_right (mem_compl_singleton_iff.mp k.property)

private theorem localMode_on_band {a T : ℝ} [Fact (0 < T)] (q : RadialMeshIndex)
    {k : Space3} (hk : k ∈ radialMeshBand a T) :
    let x : radialMeshBand a T := ⟨k, hk⟩
    radialMeshLocalMode T a q k =
      (Real.sqrt (T * Real.log 2 * ‖k‖ ^ 3))⁻¹ •
        radialMeshProductMode q (ambientLogCoordinates T (radialMeshNonzero x)) := by
  have hpos : 0 < ‖k‖ := (radialMeshRadius_pos a).trans hk.1
  have hl : radialMeshLog ‖k‖ ∈ Ioc a (a + T) := by
    refine ⟨radialMeshRadius_mono.lt_iff_lt.mp ?_, radialMeshRadius_mono.le_iff_le.mp ?_⟩
    · rw [radialMeshRadius_log hpos]
      exact hk.1
    · rw [radialMeshRadius_log hpos]
      exact hk.2
  dsimp only
  conv_lhs => rw [show k = (⟨k, hk⟩ : radialMeshBand a T).val from rfl]
  rw [radialMeshLocalMode, Subtype.val_injective.extend_apply, radialMeshWeight, radialMeshDensity]
  change (Real.sqrt (T * Real.log 2 *
    radialMeshRadius (radialMeshLift T a (radialMeshLog ‖k‖ : AddCircle T)) ^ 3))⁻¹ • _ = _
  rw [radialMeshLift_coe hl, radialMeshRadius_log hpos]
  rfl

variable {s : ScalarModel.BH.Schedule} {j : ℕ}

/-- The weighted scalar modes are genuinely continuous in momentum,
including at the chart edges and at the origin. -/
theorem nativeRadialMeshWindowMode_continuous (q : Fin (nativeRadialMeshWindows s j).count ×
    (nativeRadialMeshWindows s j).Cutoff) : Continuous ((nativeRadialMeshWindows s j).mode q) := by
  let W := nativeRadialMeshWindows s j
  let m := (retainedIndex s j q.1).val
  let a := (m : ℝ) / 2 - 1
  let : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  apply continuous_pi
  intro c
  by_cases hc : c = sc
  · subst c
    change Continuous (fun k => if sc = sc then
      momentumMeshWindow m k • radialMeshLocalMode 2 a q.2.val k else 0)
    simp only [ite_true]
    let g := fun k => momentumMeshWindow m k • radialMeshLocalMode 2 a q.2.val k
    have hAway : ContinuousOn g ({(0 : Space3)}ᶜ : Set Space3) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let G := fun p : ({(0 : Space3)}ᶜ : Set Space3) =>
        momentumMeshWindow m p.val •
          ((Real.sqrt (2 * Real.log 2 * ‖p.val‖ ^ 3))⁻¹ •
            radialMeshProductMode q.2.val (ambientLogCoordinates 2 p))
      have hp (p : ({(0 : Space3)}ᶜ : Set Space3)) :
          Real.sqrt (2 * Real.log 2 * ‖p.val‖ ^ 3) ≠ 0 :=
        (Real.sqrt_pos.mpr
          (mul_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
            (pow_pos (norm_pos_iff.mpr (mem_compl_singleton_iff.mp p.property)) _))).ne'
      have hCont : Continuous G :=
        (continuousOn_iff_continuous_domRestrict.mp (native_window_continuousOn m)).smul
          (((Real.continuous_sqrt.comp
              (continuous_const.mul (continuous_subtype_val.norm.pow 3))).inv₀ hp).smul
            ((radialMeshProductMode q.2.val).continuous.comp (ambientLogCoordinates_continuous 2)))
      convert hCont using 1
      funext p
      change g p.val = G p
      by_cases hmem : p.val ∈ radialMeshBand a 2
      · dsimp only [g]
        rw [localMode_on_band q.2.val hmem]
        rfl
      · simp [g, G, momentumMeshWindow_supported m p.val hmem]
    rw [continuous_iff_continuousAt]
    intro k
    by_cases hk : k = 0
    · subst k
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Space3) (radialMeshRadius_pos a)] with k hk
      have hnorm : ‖k‖ < radialMeshRadius a := by simpa only [Metric.mem_ball, dist_zero_right] using hk
      have hn : k ∉ radialMeshBand a 2 := fun h => h.1.not_gt hnorm
      simp [momentumMeshWindow_supported m k hn]
    · exact hAway.continuousAt (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hk))
  · simpa only [RadialMeshWindows.mode, radialMeshWindowMode, ite_eq_right hc] using
      (continuous_const : Continuous (fun _ : Space3 => (0 : ℂ)))



theorem nativeRadialMeshWindowMode_amplitude
    (q : Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff) :
    Amplitude ((nativeRadialMeshWindows s j).mode q) := by
  let W := nativeRadialMeshWindows s j
  let : Fact (0 < W.period) := ⟨W.period_pos⟩
  let φ := radialMeshLocalMode W.period (W.left q.1) q.2.val
  have hφ : MemLp φ 2 volume := radialMeshLocalMode_memLp q.2.val
  constructor
  · intro c
    by_cases hc : c = sc
    · simp only [RadialMeshWindows.mode, radialMeshWindowMode, ite_eq_left hc]
      refine hφ.of_le_mul (c := 1) ((W.measurable _).aestronglyMeasurable.smul hφ.aestronglyMeasurable)
        (.of_forall fun k => ?_)
      change ‖W.window q.1 k • φ k‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (W.window_abs_le_one _ _) (norm_nonneg _)
    · simp only [RadialMeshWindows.mode, radialMeshWindowMode, ite_eq_right hc]
      exact MemLp.zero
  · exact .of_forall fun k => by
      simp [Screen, RadialMeshWindows.mode, radialMeshWindowMode, sc, tt]

theorem nativeRadialMeshWindowMode_zero
    (q : Fin (nativeRadialMeshWindows s j).count × (nativeRadialMeshWindows s j).Cutoff)
    {k : Space3} (hk : 2 * s.band j < ‖k‖) :
    (nativeRadialMeshWindows s j).mode q k = 0 := by
  have hu : (nativeRadialMeshWindows s j).window q.1 k = 0 := by
    by_contra h
    exact hk.not_ge (nativeRadialMeshWindows_support s j q.1 (subset_closure h))
  ext c
  by_cases hc : c = sc
  · simp [RadialMeshWindows.mode, radialMeshWindowMode, hc, hu]
  · simp [RadialMeshWindows.mode, radialMeshWindowMode, hc]

/-- Explicit orthonormal coordinate space of the retained scalar modes. -/
def nativeRadialMeshScalarCoordinates (s : ScalarModel.BH.Schedule) (j : ℕ) :
    RadialMeshCoordinates (nativeRadialMeshWindows s j).mode :=
  radialMeshCoordinatesOfContinuous _ nativeRadialMeshWindowMode_amplitude
    nativeRadialMeshWindowMode_continuous

/-- The coordinate matrix of the scalar compression on the explicitly
constructed scalar space. -/
def nativeRadialMeshScalarGram (s : ScalarModel.BH.Schedule) (j : ℕ) :
    Matrix (Fin (nativeRadialMeshScalarCoordinates s j).modes.d)
      (Fin (nativeRadialMeshScalarCoordinates s j).modes.d) ℂ :=
  radialMeshGram (nativeRadialMeshScalarCoordinates s j).coordinate

theorem nativeRadialMeshScalarCoordinates_band (s : ScalarModel.BH.Schedule) (j : ℕ)
    (i : Fin (nativeRadialMeshScalarCoordinates s j).modes.d) :
    tsupport ((nativeRadialMeshScalarCoordinates s j).modes.b i) ⊆
      {k : Space3 | ‖k‖ ≤ 2 * s.band j} := by
  apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
  intro k hk
  by_contra h
  obtain ⟨a, ha⟩ := (nativeRadialMeshScalarCoordinates s j).basisCombination i
  apply hk
  rw [ha, Finset.sum_apply]
  simp only [Pi.smul_apply, nativeRadialMeshWindowMode_zero _ (lt_of_not_ge h), smul_zero,
    Finset.sum_const_zero]



namespace RadialMeshCoordinates

variable {ι : Type} [Fintype ι] {v : ι → Amp}

/-- Transport the original coordinates across the installation of the
same amplitude basis in a physical stage. -/
def inModes (C : RadialMeshCoordinates v) {E : DS.Modes} (h : C.modes = E) :
    ι → Fin E.d → ℂ :=
  h ▸ C.coordinate

theorem inModes_exact (C : RadialMeshCoordinates v) {E : DS.Modes} (h : C.modes = E) (q : ι) :
    v q = ∑ i, C.inModes h q i • E.b i := by
  subst E
  exact C.exactMode q

theorem band (C : RadialMeshCoordinates v) (B : ℝ)
    (h : ∀ q k, B < ‖k‖ → v q k = 0) (i : Fin C.modes.d) :
    tsupport (C.modes.b i) ⊆ {k : Space3 | ‖k‖ ≤ B} := by
  apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
  intro k hk
  by_contra hOutside
  obtain ⟨c, hc⟩ := C.basisCombination i
  apply hk
  rw [hc, Finset.sum_apply]
  simp only [Pi.smul_apply, h _ k (lt_of_not_ge hOutside), smul_zero, Finset.sum_const_zero]

end RadialMeshCoordinates

open QG.Canonical.BH.FractionSymbol

/-- Orthonormalize the actual scalar windows jointly with the supplied
physical TT family. The TT amplitudes are used without modification. -/
def nativeRadialMeshCoordinatesWithTT {ι : Type} [Fintype ι]
    (s : ScalarModel.BH.Schedule) (j : ℕ) (vTT : ι → Amp)
    (hA : ∀ q, Amplitude (vTT q)) (hC : ∀ q, Continuous (vTT q)) :
    RadialMeshCoordinates (Sum.elim (nativeRadialMeshWindows s j).mode vTT) :=
  radialMeshCoordinatesOfContinuous _ (by
    rintro (q | q)
    · exact nativeRadialMeshWindowMode_amplitude q
    · exact hA q) (by
    rintro (q | q)
    · exact nativeRadialMeshWindowMode_continuous q
    · exact hC q)

theorem nativeRadialMeshCoordinatesWithTT_band {ι : Type} [Fintype ι]
    (s : ScalarModel.BH.Schedule) (j : ℕ) (vTT : ι → Amp)
    (hA : ∀ q, Amplitude (vTT q)) (hC : ∀ q, Continuous (vTT q))
    (hTT : ∀ q k, 2 * s.band j < ‖k‖ → vTT q k = 0)
    (i : Fin (nativeRadialMeshCoordinatesWithTT s j vTT hA hC).modes.d) :
    tsupport ((nativeRadialMeshCoordinatesWithTT s j vTT hA hC).modes.b i) ⊆
      {k : Space3 | ‖k‖ ≤ 2 * s.band j} :=
  (nativeRadialMeshCoordinatesWithTT s j vTT hA hC).band _ (by
    rintro (q | q) k hk
    · exact nativeRadialMeshWindowMode_zero q hk
    · exact hTT q k hk) i

theorem radialMeshGram_sum {ι κ α : Type} [Fintype ι] [Fintype κ]
    (c : ι ⊕ κ → α → ℂ) :
    radialMeshGram c = radialMeshGram (fun q => c (.inl q)) + radialMeshGram (fun q => c (.inr q)) := by
  ext i l
  rw [Matrix.add_apply]
  exact Fintype.sum_sum_type _

/-- Match the full installed matrix on the same physical stage. When the
supplied TT amplitudes have zero scalar channel, the result is the exact
native scalar window reconstruction. -/
theorem nativeRadialMesh_identify_stage {ι : Type} [Fintype ι]
    (S : Stage s j) (vTT : ι → Amp)
    (hA : ∀ q, Amplitude (vTT q)) (hC : ∀ q, Continuous (vTT q))
    (hTT : ∀ q k, vTT q k sc = 0)
    (hBasis : (nativeRadialMeshCoordinatesWithTT s j vTT hA hC).modes = S.modes)
    (hMesh : S.mesh = radialMeshGram
      ((nativeRadialMeshCoordinatesWithTT s j vTT hA hC).inModes hBasis))
    {z : Amp} (hz : Amplitude z) :
    let W := nativeRadialMeshWindows s j
    letI : Fact (0 < W.period) := ⟨W.period_pos⟩
    (fun k => S.project z k sc) = fun k => ∑ i, W.window i k •
      radialMeshLocalReconstruction W.period (W.left i)
        (radialMeshCutoff ⌈s.band j ^ (32 : ℕ)⌉₊) (fun p => W.window i p • z p sc) k := by
  let C := nativeRadialMeshCoordinatesWithTT s j vTT hA hC
  exact radialMesh_stage_scalar_withTT S (nativeRadialMeshWindows s j) hz
    (fun q => C.inModes hBasis (.inl q)) vTT (fun q => C.inModes hBasis (.inr q))
    (fun q => C.inModes_exact hBasis (.inl q)) (fun q => C.inModes_exact hBasis (.inr q))
    hTT (hMesh.trans (radialMeshGram_sum _))

end QG.Scalar.Geometry
