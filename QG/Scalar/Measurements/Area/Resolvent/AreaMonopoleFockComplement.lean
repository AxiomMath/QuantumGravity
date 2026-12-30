import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPairedDensity
import QG.Scalar.Geometry.CalibrationNative.NativeCoherentAnalytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The modular-conjugate displacement space on the installed scalar Fock carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open QG.Recognition
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private fockWeyl_eq D D_neg from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPairedDensity
open private ordinary_vacuum_exp from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockColumns
open private faceCoherent_congr from QG.Scalar.Measurements.NullFaces.Operators.FaceBandwiseCoherent

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

private abbrev J (B : FlatInverse e H I) (t : ℝ) := areaMonopolePhysicalLogitModularConj B t

private theorem anti_inner {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (K : Y ≃ₛₗᵢ[starRingEnd ℂ] Y) (u v : Y) :
    ⟪K u, K v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (K u) (K v),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) u v]
  have hadd : ‖K u + K v‖ = ‖u + v‖ := by rw [← map_add, K.norm_map]
  have hsub : ‖K u - K v‖ = ‖u - v‖ := by rw [← map_sub, K.norm_map]
  have hplus : ‖K u + Complex.I • K v‖ = ‖u - Complex.I • v‖ := by
    rw [← K.norm_map (u - Complex.I • v), map_sub, map_smulₛₗ,
      Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hminus : ‖K u - Complex.I • K v‖ = ‖u + Complex.I • v‖ := by
    rw [← K.norm_map (u + Complex.I • v), map_add, map_smulₛₗ,
      Complex.conj_I, neg_smul, sub_eq_add_neg]
  simp only [RCLike.I_to_complex, hadd, hsub, hplus, hminus, map_div₀, map_add,
    map_sub, map_mul, map_pow, RCLike.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private theorem half_on_real (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    ((u : AreaMonopoleOneBody B t), J B t u) ∈
      areaMonopolePhysicalLogitMulGraph B t areaMonopoleLogitHalf := by
  obtain ⟨w, hw, he⟩ := (areaMonopolePhysicalLogitTomita_polar_graph B t u u).mp
    (areaMonopoleFockRealLabel_fixed B t u)
  have h := congrArg (J B t) he
  rw [areaMonopolePhysicalLogitModularConj_involutive B t w] at h
  rwa [h]

set_option maxHeartbeats 800000 in
/-- The physical modular-conjugate labels are symplectically orthogonal to
the closed real displacement space in the installed scalar one-body space. -/
theorem areaMonopoleFockComplement_inner_swap (B : FlatInverse e H I) (t : ℝ)
    (u v : areaMonopolePhysicalLogitRealSpan B t) :
    ⟪J B t u, (v : AreaMonopoleOneBody B t)⟫_ℂ = ⟪(v : AreaMonopoleOneBody B t), J B t u⟫_ℂ := by
  have hc : Continuous areaMonopoleLogitHalf := by
    unfold areaMonopoleLogitHalf
    fun_prop
  have hs := (areaMonopolePhysicalLogitMulGraph_adjoint_iff B t hc v (J B t v)).mpr
    (half_on_real B t v) u (J B t u) (half_on_real B t u)
  calc
    _ = conj ⟪(u : AreaMonopoleOneBody B t), J B t v⟫_ℂ := by
      rw [← anti_inner, areaMonopolePhysicalLogitModularConj_involutive B t]
    _ = conj ⟪J B t u, (v : AreaMonopoleOneBody B t)⟫_ℂ := by rw [hs]
    _ = _ := inner_conj_symm (𝕜 := ℂ) (v : AreaMonopoleOneBody B t) (J B t u)

/-- The ordinary displacement of a modular-conjugate real label in the
original Fock space. -/
def areaMonopoleFockComplementWeyl (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) : Unitary x.H x.H :=
  x.F.D (frameRep (J B t u))

private theorem complement_commutes (B : FlatInverse e H I) (t : ℝ)
    (u v : areaMonopolePhysicalLogitRealSpan B t) :
    Commute (unitaryOp (areaMonopoleFockComplementWeyl B t u)) (unitaryOp (D B t v)) := by
  let a := J B t u
  let b : AreaMonopoleOneBody B t := v
  let f := frameRep a
  let g := frameRep b
  have hf : Amplitude f := areaMonopoleFockAmp_valid B t a
  have hg : Amplitude g := areaMonopoleFockAmp_valid B t b
  have hp : pairAmp f g = pairAmp g f := by
    rw [← ampLp_inner hf hg, ← ampLp_inner hg hf,
      frameRep_ext (frameRep_ampLp hf), frameRep_ext (frameRep_ampLp hg)]
    exact areaMonopoleFockComplement_inner_swap B t u v
  let S := faceFockSectors x.F
  apply ContinuousLinearMap.ext
  intro z
  change x.F.D f (x.F.D g z) = x.F.D g (x.F.D f z)
  rw [fockWeyl_eq hf, fockWeyl_eq hg, S.displacement_mul hf hg, S.displacement_mul hg hf,
    real_phase hp, real_phase hp.symm, add_comm f g]

theorem areaMonopoleFockComplementWeyl_mem (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    unitaryOp (areaMonopoleFockComplementWeyl B t u) ∈
      commutant (areaMonopoleOrdinaryWeyls B t ∪
        (fun A => A.adjoint) '' areaMonopoleOrdinaryWeyls B t) := by
  rintro A (⟨v, rfl⟩ | ⟨_, ⟨v, rfl⟩, rfl⟩)
  · exact complement_commutes B t u v
  · change Commute _ (unitaryOp (D B t v)).adjoint
    rw [show (unitaryOp (D B t v)).adjoint = unitaryOp (D B t v).symm from (D B t v).adjoint_eq_symm,
      D_neg B t v]
    exact complement_commutes B t u (-v)

private theorem exp_continuous (B : FlatInverse e H I) (t : ℝ) :
    Continuous (fun a : AreaMonopoleOneBody B t => x.F.expVec (frameRep a)) := by
  let S := QG.Scalar.Geometry.NativeCoherentAnalytic.sectors x.F
  have hvalid (u : AreaMonopoleOneBody B t) := areaMonopoleFockAmp_valid B t u
  have hclass (u : AreaMonopoleOneBody B t) : ampLp (frameRep u) = (u : RealFrameAmbient) :=
    frameRep_ext (frameRep_ampLp (hvalid u))
  have hd : Continuous fun u : AreaMonopoleOneBody B t => ampLp (frameRep u) := by
    simp_rw [hclass]
    exact continuous_subtype_val
  rw [continuous_iff_continuousAt]
  intro u
  change Tendsto _ _ _
  simpa only [← QG.Scalar.Geometry.NativeCoherentAnalytic.fock_expVec_eq x.F (hvalid _), S] using
    S.expVec_tendsto hvalid (hvalid u) (hd.continuousAt (x := u))

private theorem exp_analytic_line (B : FlatInverse e H I) (t : ℝ)
    (a b : AreaMonopoleOneBody B t) :
    AnalyticOnNhd ℂ (fun z : ℂ => x.F.expVec (frameRep (a + z • b : AreaMonopoleOneBody B t))) univ := by
  let L : ℂ →ₗ[ℂ] Amp := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (frameRep b)
  have hb := areaMonopoleFockAmp_valid B t b
  have hL (z : ℂ) : Amplitude (L z) := amplitude_smul z hb
  have hnorm (z : ℂ) : normAmp (L z) ≤ normAmp (frameRep b) * ‖z‖ := by
    rw [← ampLp_norm (hL z), show L z = z • frameRep b from rfl, ampLp_smul z hb, norm_smul,
      ampLp_norm hb, mul_comm]
  have ha := areaMonopoleFockAmp_valid B t a
  have h := QG.Scalar.Geometry.NativeCoherentAnalytic.analytic_expVec_affine L hL
    (by rw [← ampLp_norm hb]; exact norm_nonneg _) hnorm x.F ha
  have he (z : ℂ) : (frameRep a + L z) =ᵐ[volume] frameRep (a + z • b : AreaMonopoleOneBody B t) :=
    ((frameRep_add _ _).trans (EventuallyEq.rfl.add (frameRep_smul z b))).symm
  simpa only [faceCoherent_congr x.F (amplitude_add ha (hL _)) (areaMonopoleFockAmp_valid B t _) (he _)]
    using h

private theorem frequently_real_approach :
    ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ range ((↑) : ℝ → ℂ) := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
      simpa only [ContinuousWithinAt, Complex.ofReal_zero] using hc.continuousWithinAt (s := Ioi (0 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hr).ne')
  exact ht.frequently (Eventually.of_forall fun r => mem_range_self r).frequently

set_option maxHeartbeats 1000000 in
private theorem exp_complement_annihilator (B : FlatInverse e H I) (t : ℝ)
    (w : (areaMonopoleFock B t).E)
    (hw : ∀ u : areaMonopolePhysicalLogitRealSpan B t,
      ⟪w, areaMonopoleFockExp B t (J B t u)⟫_ℂ = 0) : w = 0 := by
  let K := J B t
  let f (a : AreaMonopoleOneBody B t) : ℂ := ⟪(w : x.H.E), x.F.expVec (frameRep a)⟫_ℂ
  have hcont : Continuous f := continuous_const.inner (exp_continuous B t)
  have hline (u v : areaMonopolePhysicalLogitRealSpan B t) (z : ℂ) :
      f (K u + z • K v) = 0 := by
    let p (z : ℂ) := f (K u + z • K v)
    have hA : AnalyticOnNhd ℂ p univ := by
      intro a ha
      exact ((innerSL ℂ (w : x.H.E)).analyticAt _).comp (exp_analytic_line B t (K u) (K v) a ha)
    refine hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ (0 : ℂ)) ?_ (mem_univ z)
    apply frequently_real_approach.mono
    intro a ha
    obtain ⟨r, rfl⟩ := ha
    have he : K (u + r • v : areaMonopolePhysicalLogitRealSpan B t) = K u + (r : ℂ) • K v := by
      change K ((u : AreaMonopoleOneBody B t) + (r : ℂ) • (v : AreaMonopoleOneBody B t)) = _
      rw [map_add, map_smulₛₗ, Complex.conj_ofReal]
    change f (K u + (r : ℂ) • K v) = 0
    rw [← he]
    exact hw (u + r • v)
  have hd := areaMonopolePhysicalLogitRealSpan_total B t
  have hzero (a : AreaMonopoleOneBody B t) : f (K a) = 0 := by
    have hs := isClosed_eq (hcont.comp K.continuous) (continuous_const (y := (0 : ℂ)))
    refine closure_minimal (t := {b : AreaMonopoleOneBody B t | f (K b) = 0}) ?_ hs (hd a)
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    let u' : areaMonopolePhysicalLogitRealSpan B t := ⟨u, hu⟩
    let v' : areaMonopolePhysicalLogitRealSpan B t := ⟨v, hv⟩
    change f (K ((u' : AreaMonopoleOneBody B t) + Complex.I • (v' : AreaMonopoleOneBody B t))) = 0
    rw [map_add, map_smulₛₗ, Complex.conj_I]
    exact hline u' v' (-Complex.I)
  apply eqByTotal (areaMonopoleFockExp_total B t)
  intro a
  have he : ⟪w, areaMonopoleFockExp B t a⟫_ℂ = 0 := by
    obtain ⟨b, rfl⟩ := K.surjective a
    exact hzero b
  rw [← inner_conj_symm, he, map_zero, inner_zero_right]

/-- The complementary ordinary Weyl vacuum column in the scalar Fock subspace. -/
def areaMonopoleFockComplementColumn (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) : (areaMonopoleFock B t).E :=
  Complex.exp (-pairAmp (frameRep (J B t u)) (frameRep (J B t u)) / 2) •
    areaMonopoleFockExp B t (J B t u)

theorem areaMonopoleFockComplementColumn_coe (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) :
    (areaMonopoleFockComplementColumn B t u : x.H.E) = areaMonopoleFockComplementWeyl B t u x.F.o := by
  exact (ordinary_vacuum_exp (areaMonopoleFockAmp_valid B t (J B t u))).symm

/-- The original complementary Weyl vacuum columns span a dense complex
subspace of the installed scalar Fock factor. -/
theorem areaMonopoleFockComplementColumn_total (B : FlatInverse e H I) (t : ℝ) :
    Total (areaMonopoleFockComplementColumn B t) := by
  rw [totalSpan, dense_iff_closure_eq]
  let M := Submodule.span ℂ (range (areaMonopoleFockComplementColumn B t))
  change (↑M.topologicalClosure : Set (areaMonopoleFock B t).E) = univ
  rw [← M.orthogonal_orthogonal_eq_closure]
  have ho : Mᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro w hw
    rw [Submodule.mem_bot]
    apply exp_complement_annihilator B t w
    intro u
    have he := (M.mem_orthogonal' w).mp hw _ (Submodule.subset_span (mem_range_self u))
    change ⟪w, areaMonopoleFockComplementColumn B t u⟫_ℂ = 0 at he
    rw [areaMonopoleFockComplementColumn, inner_smul_right] at he
    exact (mul_eq_zero.mp he).resolve_left (Complex.exp_ne_zero _)
  rw [ho, Submodule.bot_orthogonal_eq_top]
  rfl

end QG.Scalar.Laboratory
