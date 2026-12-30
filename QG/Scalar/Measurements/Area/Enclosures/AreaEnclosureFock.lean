import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalLabels
import QG.Scalar.Geometry.CalibrationNative.NativeCoherentAnalytic
import QG.Boson.Ordinary
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-! Cyclicity and separation on the original ordinary Fock carrier for
the Gaussian enlargement of the physical enclosure. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson QG.Recognition
open QG.Scalar.Barriers QG.Scalar.Evaporation.TerminalAngularTranslation
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory.Enlargement

open private dialScreen_valid dialScreen_rep dialScreenPoint from QG.Scalar.Laboratory.Dials.DialOrderedSector
open QG.Scalar.Geometry.NativeCoherentAnalytic (analytic_expVec_affine fock_expVec_eq sectors)

private theorem mem_mulI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : ClosedSubmodule ℝ E) {z : E} : z ∈ S.mulI ↔ -Complex.I • z ∈ S := by
  rw [ClosedSubmodule.mem_mapEquiv_iff]
  rfl

private theorem complexDomain_eq_sup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : ClosedSubmodule ℝ E) :
    complexDomain S.toSubmodule = (S.toSubmodule ⊔ S.mulI.toSubmodule : Submodule ℝ E) := by
  ext z
  change (∃ f ∈ S, ∃ g ∈ S, f + Complex.I • g = z) ↔
    z ∈ S.toSubmodule ⊔ S.mulI.toSubmodule
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨f, hf, g, hg, rfl⟩
    refine ⟨f, hf, Complex.I • g, (mem_mulI S).2 ?_, rfl⟩
    simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using hg
  · rintro ⟨f, hf, g, hg, rfl⟩
    refine ⟨f, hf, -Complex.I • g, (mem_mulI S).1 hg, ?_⟩
    simp only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

private def standardSubspaceOf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℝ E) (hClosed : IsClosed (S : Set E))
    (hSep : Separated S) (hDense : Dense (complexDomain S)) : StandardSubspace E := by
  let L : ClosedSubmodule ℝ E := ⟨S, hClosed⟩
  refine ⟨L, ?_, ?_⟩
  · apply bot_unique
    intro z hz
    obtain ⟨hzL, hzI⟩ := ClosedSubmodule.mem_inf.mp hz
    have hi : -Complex.I • z ∈ L := (mem_mulI L).mp hzI
    have hs := hSep z hzL (-(-Complex.I • z)) (S.neg_mem hi) (by
      simp only [smul_neg, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, add_neg_cancel])
    simpa using hs.1
  · apply top_unique
    intro z _
    have hd : z ∈ closure (complexDomain L.toSubmodule) := hDense z
    rw [complexDomain_eq_sup] at hd
    exact ClosedSubmodule.mem_sup.mpr hd

private theorem standard_complexDomain_dense {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : StandardSubspace E) :
    Dense (complexDomain S.toClosedSubmodule.toSubmodule) := by
  intro z
  have hz : z ∈ S.toClosedSubmodule ⊔ S.toClosedSubmodule.mulI := by
    rw [S.IsCyclic]
    trivial
  rw [complexDomain_eq_sup]
  exact ClosedSubmodule.mem_sup.mp hz

local instance : CompleteSpace dialScreen := areaEnclosureScreenHilbert.complete

variable {K : Hilbert} {hbar : ℝ}

private def screenAmp (a : dialScreen) : Amp := frameRep (a : RealFrameAmbient)

private theorem screenAmp_valid (a : dialScreen) : Amplitude (screenAmp a) :=
  dialScreen_valid a

private theorem screenAmp_pair (a b : dialScreen) :
    pairAmp (screenAmp a) (screenAmp b) = ⟪a, b⟫_ℂ := by
  rw [← ampLp_inner (screenAmp_valid a) (screenAmp_valid b)]
  change ⟪ampLp (frameRep (a : RealFrameAmbient)), ampLp (frameRep (b : RealFrameAmbient))⟫_ℂ = _
  rw [dialScreen_rep, dialScreen_rep]
  rfl

private theorem screenExp_continuous (F : Fock K hbar) :
    Continuous (fun a : dialScreen => F.expVec (screenAmp a)) := by
  have hClass (a : dialScreen) : ampLp (screenAmp a) = (a : RealFrameAmbient) := dialScreen_rep a
  have hA : Continuous (fun a : dialScreen => ampLp (screenAmp a)) := by
    simp_rw [hClass]
    exact continuous_subtype_val
  rw [continuous_iff_continuousAt]
  intro a
  change Tendsto _ _ _
  simpa only [← fock_expVec_eq F (screenAmp_valid _)] using
    (sectors F).expVec_tendsto screenAmp_valid (screenAmp_valid a) (hA.continuousAt (x := a))

private theorem screenExp_analytic_line (F : Fock K hbar) (a b : dialScreen) :
    AnalyticOnNhd ℂ (fun z : ℂ => F.expVec (screenAmp (a + z • b))) univ := by
  let L : ℂ →ₗ[ℂ] Amp := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (screenAmp b)
  have hb := screenAmp_valid b
  have hL (z : ℂ) : Amplitude (L z) := amplitude_smul z hb
  have hnorm (z : ℂ) : normAmp (L z) ≤ normAmp (screenAmp b) * ‖z‖ := by
    rw [← ampLp_norm (hL z), show L z = z • screenAmp b from rfl, ampLp_smul z hb, norm_smul,
      ampLp_norm hb, mul_comm]
  have ha := screenAmp_valid a
  have h := analytic_expVec_affine L hL
    (by rw [← ampLp_norm hb]; exact norm_nonneg _) hnorm F ha
  have he (z : ℂ) : screenAmp a + L z =ᵐ[volume] screenAmp (a + z • b) :=
    ((frameRep_add _ _).trans (EventuallyEq.rfl.add (frameRep_smul z (b : RealFrameAmbient)))).symm
  have hExp (z : ℂ) : F.expVec (screenAmp a + L z) = F.expVec (screenAmp (a + z • b)) := by
    rw [fock_expVec_eq F (amplitude_add ha (hL z)), fock_expVec_eq F (screenAmp_valid _)]
    exact (sectors F).expVec_congr (amplitude_add ha (hL z)) (screenAmp_valid _) (he z)
  simpa only [hExp] using h

private theorem frequently_real_approach :
    ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ range ((↑) : ℝ → ℂ) := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
      simpa only [ContinuousWithinAt, Complex.ofReal_zero] using hc.continuousWithinAt (s := Ioi (0 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_compl_singleton_iff.mpr (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hr).ne')
  exact ht.frequently (Eventually.of_forall fun r => mem_range_self r).frequently

set_option maxHeartbeats 900000 in
private theorem screenExp_annihilator (F : Fock K hbar) (S : Submodule ℝ dialScreen)
    (hDense : Dense (complexDomain S)) (v : K.E)
    (hZero : ∀ a ∈ S, ⟪v, F.expVec (screenAmp a)⟫_ℂ = 0) : v = 0 := by
  let f (a : dialScreen) : ℂ := ⟪v, F.expVec (screenAmp a)⟫_ℂ
  have hCont : Continuous f := continuous_const.inner (screenExp_continuous F)
  have hLine {a b : dialScreen} (ha : a ∈ S) (hb : b ∈ S) (z : ℂ) :
      f (a + z • b) = 0 := by
    let p (z : ℂ) := f (a + z • b)
    have hA : AnalyticOnNhd ℂ p univ := by
      intro u hu
      exact ((innerSL ℂ v).analyticAt _).comp (screenExp_analytic_line F a b u hu)
    refine hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ (0 : ℂ)) ?_ (mem_univ z)
    apply frequently_real_approach.mono
    rintro _ ⟨r, rfl⟩
    exact hZero _ (S.add_mem ha (S.smul_mem r hb))
  have hAll (a : dialScreen) : f a = 0 := by
    apply closure_minimal (t := {b | f b = 0}) _ (isClosed_eq hCont continuous_const) (hDense a)
    rintro _ ⟨u, hu, w, hw, rfl⟩
    exact hLine hu hw Complex.I
  have hTotal : Total (fun a : ValidAmp => F.expVec a) := by
    rw [totalSpan, coherent_range]
    exact F.total
  apply eqByTotal hTotal
  rintro ⟨a, ha⟩
  have he : screenAmp (dialScreenPoint a ha) =ᵐ[volume] a := frameRep_ampLp ha
  have hEq : F.expVec (screenAmp (dialScreenPoint a ha)) = F.expVec a := by
    rw [fock_expVec_eq F (screenAmp_valid _), fock_expVec_eq F ha]
    exact (sectors F).expVec_congr (screenAmp_valid _) ha he
  have hz := hAll (dialScreenPoint a ha)
  change ⟪v, F.expVec (screenAmp (dialScreenPoint a ha))⟫_ℂ = 0 at hz
  rw [hEq] at hz
  change ⟪F.expVec a, v⟫_ℂ = ⟪F.expVec a, 0⟫_ℂ
  rw [← inner_conj_symm, hz, map_zero, inner_zero_right]

/-- Ordinary physical displacement of a one-particle screen class. -/
def screenWeyl (F : Fock K hbar) (a : dialScreen) : Unitary K K := F.D (screenAmp a)

private theorem fockWeyl_eq (F : Fock K hbar) {a : Amp} (ha : Amplitude a) :
    F.D a = (sectors F).displacement a := by
  apply unitaryOnTotal (sectors F).total
  rintro ⟨b, hb⟩
  change F.D a ((sectors F).expVec b) = (sectors F).displacement a ((sectors F).expVec b)
  rw [← fock_expVec_eq F hb, F.ordinary a b ha hb, fock_expVec_eq F (amplitude_add ha hb),
    fock_expVec_eq F hb, (sectors F).ordinary ha hb]
  rfl

private theorem screenWeyl_vacuum (F : Fock K hbar) (a : dialScreen) :
    screenWeyl F a F.o = Complex.exp (-pairAmp (screenAmp a) (screenAmp a) / 2) •
      F.expVec (screenAmp a) := by
  rw [screenWeyl, Fock.o, F.ordinary _ 0 (screenAmp_valid a) zero_amplitude, add_zero]
  simp [pairAmp]

private theorem screenWeyl_neg (F : Fock K hbar) (a : dialScreen) :
    (screenWeyl F a).symm = screenWeyl F (-a) := by
  have he : screenAmp (-a) =ᵐ[volume] -screenAmp a := by
    change frameRep (-(a : RealFrameAmbient)) =ᵐ[volume] -frameRep (a : RealFrameAmbient)
    simpa only [neg_one_smul] using frameRep_smul (-1 : ℂ) (a : RealFrameAmbient)
  rw [screenWeyl, screenWeyl, fockWeyl_eq F (screenAmp_valid a),
    fockWeyl_eq F (screenAmp_valid (-a)), (sectors F).displacement_symm (screenAmp_valid a)]
  exact (sectors F).displacement_congr (amplitude_neg (screenAmp_valid a)) (screenAmp_valid _) he.symm

/-- The ordinary Weyl vacuum columns of any real screen subspace with
dense complex domain are total in the original Fock carrier. -/
theorem screenWeyl_vacuum_total (F : Fock K hbar) (S : Submodule ℝ dialScreen)
    (hDense : Dense (complexDomain S)) : Total (fun a : S => screenWeyl F a F.o) := by
  rw [totalSpan, Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  apply screenExp_annihilator F S hDense v
  intro a ha
  have he := (Submodule.mem_orthogonal' _ _).mp hv _ (Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_range_self (⟨a, ha⟩ : S))))
  change ⟪v, screenWeyl F a F.o⟫_ℂ = 0 at he
  rw [screenWeyl_vacuum, inner_smul_right] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.exp_ne_zero _)

/-- The Weyl generators with the literal screen labels. -/
def screenWeylGenerators (F : Fock K hbar) (S : Submodule ℝ dialScreen) : Algebra K :=
  range (fun a : S => unitaryOp (screenWeyl F a))

private theorem screenWeyl_commute (F : Fock K hbar) {a b : dialScreen}
    (h : (⟪a, b⟫_ℂ).im = 0) :
    Commute (unitaryOp (screenWeyl F a)) (unitaryOp (screenWeyl F b)) := by
  have hp : pairAmp (screenAmp a) (screenAmp b) = pairAmp (screenAmp b) (screenAmp a) := by
    rw [screenAmp_pair, screenAmp_pair]
    calc
      ⟪a, b⟫_ℂ = conj ⟪a, b⟫_ℂ :=
        Complex.ext (Complex.conj_re _).symm (by rw [Complex.conj_im, h, neg_zero])
      _ = ⟪b, a⟫_ℂ := inner_conj_symm b a
  apply ContinuousLinearMap.ext
  intro z
  change screenWeyl F a (screenWeyl F b z) = screenWeyl F b (screenWeyl F a z)
  simp only [screenWeyl, fockWeyl_eq F (screenAmp_valid a), fockWeyl_eq F (screenAmp_valid b)]
  rw [(sectors F).displacement_mul (screenAmp_valid a) (screenAmp_valid b),
    (sectors F).displacement_mul (screenAmp_valid b) (screenAmp_valid a),
    real_phase hp, real_phase hp.symm, add_comm (screenAmp a) (screenAmp b)]

private theorem screenWeyl_complement_mem (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen)
    {b : S.symplComp} :
    unitaryOp (screenWeyl F b) ∈ commutant (generated (screenWeylGenerators F S.toSubmodule)) := by
  have hb : unitaryOp (screenWeyl F b) ∈
      commutant (screenWeylGenerators F S.toSubmodule ∪ (fun A => A.adjoint) ''
        screenWeylGenerators F S.toSubmodule) := by
    rintro _ (⟨a, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩)
    · exact (screenWeyl_commute F ((ClosedSubmodule.mem_symplComp_iff.mp b.property) a a.property)).symm
    · change Commute (unitaryOp (screenWeyl F b)) (unitaryOp (screenWeyl F a)).adjoint
      rw [show (unitaryOp (screenWeyl F a)).adjoint = unitaryOp (screenWeyl F a).symm from
        (screenWeyl F a).adjoint_eq_symm, screenWeyl_neg]
      exact (screenWeyl_commute F ((ClosedSubmodule.mem_symplComp_iff.mp b.property)
        (-(a : dialScreen)) (S.neg_mem a.property))).symm
  exact fun T hT => (hT _ hb).symm

private theorem screenWeyl_mem_generated (F : Fock K hbar) (S : Submodule ℝ dialScreen) (a : S) :
    unitaryOp (screenWeyl F a) ∈ generated (screenWeylGenerators F S) :=
  fun _ h => (h _ (Or.inl (mem_range_self a))).symm

private theorem cyclic_of_weyl_total (F : Fock K hbar) (S : Submodule ℝ dialScreen) (M : Algebra K)
    (hTotal : Total (fun a : S => screenWeyl F a F.o))
    (hMem : ∀ a : S, unitaryOp (screenWeyl F a) ∈ M) :
    Dense (Submodule.span ℂ ((fun T : Op K => T F.o) '' M) : Set K.E) := by
  apply ((totalSpan _).mp hTotal).mono
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨_, hMem a, rfl⟩

private theorem separating_of_weyl_total (F : Fock K hbar) (S : Submodule ℝ dialScreen) (M : Algebra K)
    (hTotal : Total (fun a : S => screenWeyl F a F.o))
    (hCommute : ∀ a : S, unitaryOp (screenWeyl F a) ∈ commutant M)
    (T : Op K) (hT : T ∈ M) (hVac : T F.o = 0) : T = 0 := by
  apply onTotal hTotal
  intro a
  have h := DFunLike.congr_fun (hCommute a T hT).eq F.o
  change screenWeyl F a (T F.o) = T (screenWeyl F a F.o) at h
  rw [← h, hVac, map_zero, zero_apply]

/-- The vacuum is cyclic and separating for the ordinary Weyl algebra of
a standard screen space and for its commutant on the same Fock carrier. -/
theorem screenWeyl_cyclic_separating (F : Fock K hbar) (S : StandardSubspace dialScreen) :
    let M := generated (screenWeylGenerators F S.toClosedSubmodule.toSubmodule)
    (Dense (Submodule.span ℂ ((fun T : Op K => T F.o) '' M) : Set K.E) ∧
      ∀ T ∈ M, T F.o = 0 → T = 0) ∧
    (Dense (Submodule.span ℂ ((fun T : Op K => T F.o) '' commutant M) : Set K.E) ∧
      ∀ T ∈ commutant M, T F.o = 0 → T = 0) := by
  intro M
  let L := S.toClosedSubmodule.toSubmodule
  let L' := S.symplComp.toClosedSubmodule.toSubmodule
  have hL := screenWeyl_vacuum_total F L (standard_complexDomain_dense S)
  have hL' := screenWeyl_vacuum_total F L' (standard_complexDomain_dense S.symplComp)
  refine ⟨⟨cyclic_of_weyl_total F L M hL (screenWeyl_mem_generated F L), ?_⟩,
    ⟨cyclic_of_weyl_total F L' (commutant M) hL' (fun _ => screenWeyl_complement_mem F _), ?_⟩⟩
  · exact separating_of_weyl_total F L' M hL' (fun _ => screenWeyl_complement_mem F _)
  · exact separating_of_weyl_total F L (commutant M) hL (fun a _ h => (h _ (screenWeyl_mem_generated F L a)).symm)

/-- The zero-shift physical configuration label uses the same ordinary
displacement as its image on the screen. -/
theorem screenWeyl_whiteConfiguration (F : Fock K hbar) (u : realFrameSpace) :
    screenWeyl F (whiteConfigurationScreen u) = F.D (configuration u) := by
  rw [screenWeyl, fockWeyl_eq F (screenAmp_valid _), fockWeyl_eq F (config_valid u)]
  exact (sectors F).displacement_congr (screenAmp_valid _) (config_valid u) (whiteConfigurationScreen_rep u)

section Cartesian

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The exact Gaussian enclosure, bundled as a standard subspace. -/
def physical_enlargedStandard (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) :
    StandardSubspace dialScreen := by
  let S := screenInterval B t ⊔ screenWhiteBand R
  have h := physical_enlargement B t R hR
  have hDense : Dense (complexDomain S) := by
    rw [← tomitaGraph_domain S]
    exact h.2.2.2.2.1
  exact standardSubspaceOf S h.2.1 h.2.2.1 hDense

theorem physical_enlargedStandard_labels (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) :
    (physical_enlargedStandard B t R hR).toClosedSubmodule.toSubmodule =
      screenInterval B t ⊔ screenWhiteBand R := rfl

/-- The standard symplectic complement uses the original screen pairing. -/
theorem physical_enlargedSymplecticComplement_mem_iff (B : FlatInverse e H I)
    (t R : ℝ) (hR : 1 ≤ R) {b : dialScreen} :
    b ∈ (physical_enlargedStandard B t R hR).symplComp.toClosedSubmodule ↔
      ∀ a ∈ screenInterval B t ⊔ screenWhiteBand R, (⟪a, b⟫_ℂ).im = 0 :=
  ClosedSubmodule.mem_symplComp_iff

/-- The ordinary vacuum columns for the physical enlargement and its
symplectic complement are both total on the original Fock factor. -/
theorem physical_enlargedWeyl_vacuum_total (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) :
    let S := physical_enlargedStandard B t R hR
    Total (fun a : S.toClosedSubmodule => screenWeyl x.F a x.F.o) ∧
      Total (fun a : S.symplComp.toClosedSubmodule => screenWeyl x.F a x.F.o) := by
  intro S
  exact ⟨screenWeyl_vacuum_total x.F _ (standard_complexDomain_dense S),
    screenWeyl_vacuum_total x.F _ (standard_complexDomain_dense S.symplComp)⟩

/-- Cyclicity and separation on the installed ordinary Fock carrier. -/
theorem physical_enlargedWeyl_cyclic_separating (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) :
    let M := generated (screenWeylGenerators x.F (screenInterval B t ⊔ screenWhiteBand R))
    (Dense (Submodule.span ℂ ((fun T : Op x.H => T x.F.o) '' M) : Set x.H.E) ∧
      ∀ T ∈ M, T x.F.o = 0 → T = 0) ∧
    (Dense (Submodule.span ℂ ((fun T : Op x.H => T x.F.o) '' commutant M) : Set x.H.E) ∧
      ∀ T ∈ commutant M, T x.F.o = 0 → T = 0) :=
  screenWeyl_cyclic_separating x.F (physical_enlargedStandard B t R hR)

/-- Every original white displacement with the literal a.e. support
condition belongs to the ordinary enlarged algebra. -/
theorem physical_enlargedWeyl_white_mem (B : FlatInverse e H I) (t R : ℝ)
    (u : realFrameSpace) (hSupport : ∀ᵐ k ∂volume, R < ‖k‖ →
      frameRep (u : RealFrameAmbient) k = 0) :
    unitaryOp (x.F.D (configuration u)) ∈
      generated (screenWeylGenerators x.F (screenInterval B t ⊔ screenWhiteBand R)) := by
  rw [← screenWeyl_whiteConfiguration]
  have hBand := screenWhiteBand_mem_iff.mpr ⟨u, rfl, hSupport⟩
  exact screenWeyl_mem_generated x.F _ ⟨_, Submodule.mem_sup.mpr
    ⟨0, Submodule.zero_mem _, _, hBand, zero_add _⟩⟩

private theorem screenWeyl_cauchy (z : Label) :
    screenWeyl x.F (areaEnclosureCauchyPoint c.quantum z) =
      x.F.D (amplitude c.hbar z) := by
  rw [screenWeyl, fockWeyl_eq x.F (screenAmp_valid _),
    fockWeyl_eq x.F (amplitude_valid c.quantum z)]
  apply (sectors x.F).displacement_congr (screenAmp_valid _) (amplitude_valid c.quantum z)
  change frameRep (ampLp (amplitude c.hbar z)) =ᵐ[volume] amplitude c.hbar z
  exact frameRep_ampLp (amplitude_valid c.quantum z)

set_option maxHeartbeats 800000 in
/-- The original ordinary master displacement, the completed shaped
displacement and the literal white configuration displacement all belong
to a single algebra on the installed Fock carrier at the translated tip. -/
theorem physical_enlargedWeyl_commonLabels (B : FlatInverse e H I)
    {a b h : ℝ} (hab : a < b) (hA : I.A = -1+h) (hB : I.B = 2*b+1+h)
    (z : Label) (hQ : SliceSupport z.1 (Metric.closedBall 0 a))
    (hP : SliceSupport z.2 (Metric.closedBall 0 a))
    (R : ℝ) (u : realFrameSpace)
    (hu : ∀ᵐ k ∂volume, R < ‖k‖ → frameRep (u : RealFrameAmbient) k = 0) :
    let K := screenInterval B (b+h) ⊔ screenWhiteBand R
    let M := generated (screenWeylGenerators x.F K)
    unitaryOp (x.F.D (amplitude c.hbar z)) ∈ M ∧
      unitaryOp (screenWeyl x.F (areaEnclosureShapePoint hab c.quantum z hQ hP)) ∈ M ∧
      unitaryOp (x.F.D (configuration u)) ∈ M := by
  dsimp only
  have ⟨hMaster,hShape,hWhite⟩ :=
    areaEnclosurePhysicalLabels_in_enlargement B hab hA hB z hQ hP R u hu
  rw [← screenWeyl_cauchy, ← screenWeyl_whiteConfiguration]
  exact ⟨screenWeyl_mem_generated x.F _ ⟨_,hMaster⟩,
    screenWeyl_mem_generated x.F _ ⟨_,hShape⟩,
    screenWeyl_mem_generated x.F _ ⟨_,hWhite⟩⟩

end Cartesian

end QG.Scalar.Laboratory.Enlargement
