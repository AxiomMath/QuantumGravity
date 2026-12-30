import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticCompactTransport

/-!
One finite phase chart for a supplied list of initial amplitudes and signed
omission amplitudes. The span is the complex span of the original amplitude
L² representatives, with its real coordinates ordered as in the Weyl lift.
The physical rows and the size of the omission remain inputs.
-/

noncomputable section

set_option autoImplicit false

open scoped Classical InnerProductSpace NNReal

namespace QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates

open ScalarModel Boson Oscillator Recognition Approximation Witness QG.Scalar.Microscopic
open QG.Scalar.Geometry.PriorGaussian
open QG.Scalar.Geometry.DifferenceProof (amplitudeSum amplitudeReal real_smul_amp)
open TerminalQuadraticGraph TerminalQuadraticCompactTransport TerminalSymplecticPath
open Matrix

open private ampLp_portSum from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private finiteLabel_valid from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticGraph

abbrev commonSpan {ι : Type*} (g : ι → Amp) : Submodule ℂ RealFrameAmbient :=
  Submodule.span ℂ (Set.range fun i => ampLp (g i))

abbrev realSpan {ι : Type*} (g : ι → Amp) : Submodule ℝ RealFrameAmbient :=
  (commonSpan g).restrictScalars ℝ

/-- Orthonormal physical representatives for precisely the supplied span. -/
structure PhaseChart {ι : Type*} (g : ι → Amp) where
  n : ℕ
  basis : OrthonormalBasis (Fin n) ℂ (commonSpan g)
  modes : Fin n → Amp
  valid : ∀ i, Amplitude (modes i)
  representatives : ∀ i, ampLp (modes i) = (basis i : RealFrameAmbient)

/-- Choose one basis, with amplitudes that are finite sums of the original
supplied modes. A joint list can be formed with `Sum.elim`. -/
def chooseChart {ι : Type*} [Fintype ι] (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) :
    PhaseChart g := Classical.choice (by
  let index := Fintype.equivFin ι
  let rows (i : Fin (Fintype.card ι)) := g (index.symm i)
  have hRows (i : Fin (Fintype.card ι)) : Amplitude (rows i) := hg _
  have hRange : Set.range (fun i => ampLp (g i)) = Set.range (fun i => ampLp (rows i)) := by
    apply Set.ext
    intro v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨index i, by simp [rows]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨index.symm i, rfl⟩
  let _ : FiniteDimensional ℂ (commonSpan g) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let b := stdOrthonormalBasis ℂ (commonSpan g)
  have hRep (j : Fin (Module.finrank ℂ (commonSpan g))) :
      ∃ w : Fin (Fintype.card ι) →₀ ℂ, ampLp (portSum rows w) = (b j : RealFrameAmbient) := by
    have hj : (b j : RealFrameAmbient) ∈ commonSpan rows := by
      rw [show commonSpan rows = commonSpan g from congrArg (Submodule.span ℂ) hRange.symm]
      exact (b j).property
    obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hj
    exact ⟨w, (ampLp_portSum rows hRows w).trans hw⟩
  choose w hw using hRep
  exact ⟨⟨_, b, fun j => portSum rows (w j), fun j => portSum_valid rows hRows (w j), hw⟩⟩)

private def phaseEquiv (n : ℕ) :
    TerminalQuadraticGraph.Phase n ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) where
  toFun z := complexLabel z.ofLp
  invFun z := WithLp.toLp 2 (realLabel z)
  left_inv z := by
    apply PiLp.ext
    intro i
    cases i <;> rfl
  right_inv := complexLabel_realLabel
  map_add' z w := by
    apply PiLp.ext
    intro i
    rfl
  map_smul' t z := by
    apply PiLp.ext
    intro i
    apply Complex.ext <;> simp [complexLabel]
  norm_map' z := by
    change ‖complexLabel z.ofLp‖ = ‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [complexLabel_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]

/-- The skew form on the ordered Euclidean phase coordinates, as a unit. -/
def positionMomentumUnit (n : ℕ) :
    (TerminalQuadraticGraph.Phase n →L[ℝ] TerminalQuadraticGraph.Phase n)ˣ where
  val := phaseMap n positionMomentumJ
  inv := phaseMap n (-positionMomentumJ)
  val_inv := by rw [← map_mul, mul_neg, positionMomentumJ_square, neg_neg, map_one]
  inv_val := by rw [← map_mul, neg_mul, positionMomentumJ_square, neg_neg, map_one]

theorem positionMomentumUnit_coe (n : ℕ) :
    (↑(positionMomentumUnit n) : TerminalQuadraticGraph.Phase n →L[ℝ]
      TerminalQuadraticGraph.Phase n) = phaseMap n positionMomentumJ := rfl

namespace PhaseChart

variable {ι : Type*} {g : ι → Amp} (C : PhaseChart g)

/-- The number of active complex modes is at most the size of the supplied list. -/
theorem dimension_le [Fintype ι] : C.n ≤ Fintype.card ι := by
  have hDim : Module.finrank ℂ (commonSpan g) = C.n := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis C.basis.toBasis
  rw [← hDim]
  exact finrank_range_le_card (R := ℂ) (fun i => ampLp (g i))

theorem gram (i j : Fin C.n) : pairAmp (C.modes i) (C.modes j) = if i = j then 1 else 0 := by
  rw [← ampLp_inner (C.valid i) (C.valid j), C.representatives, C.representatives]
  exact orthonormal_iff_ite.mp C.basis.orthonormal i j

/-- The chart is a real-linear isometry onto all position and momentum coordinates. -/
def coordinates : realSpan g ≃ₗᵢ[ℝ] TerminalQuadraticGraph.Phase C.n :=
  (⟨C.basis.repr.toLinearEquiv.restrictScalars ℝ, C.basis.repr.norm_map⟩ :
    realSpan g ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin C.n)).trans (phaseEquiv C.n).symm

private theorem complex_coordinates (u : realSpan g) :
    complexLabel (C.coordinates u).ofLp = C.basis.repr u :=
  (phaseEquiv C.n).apply_symm_apply _

/-- The literal amplitude used by the Weyl endpoint for a chart coordinate. -/
def amplitudeAt (z : TerminalQuadraticGraph.Phase C.n) : Amp :=
  finiteLabel C.modes (oscillatorLabel z.ofLp)

theorem amplitudeAt_valid (z : TerminalQuadraticGraph.Phase C.n) : Amplitude (C.amplitudeAt z) :=
  finiteLabel_valid C.modes C.valid _

private theorem amplitudeAt_mem (z : TerminalQuadraticGraph.Phase C.n) :
    ampLp (C.amplitudeAt z) ∈ commonSpan g := by
  rw [amplitudeAt, finiteLabel, ampLp_portSum C.modes C.valid]
  apply (Submodule.span_le.mpr ?_)
    (Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨_, rfl⟩)
  rintro _ ⟨i, rfl⟩
  change ampLp (C.modes i) ∈ commonSpan g
  rw [C.representatives]
  exact (C.basis i).property

/-- Reading the literal amplitude yields exactly the inverse chart in amplitude L². -/
theorem ampLp_amplitudeAt (z : TerminalQuadraticGraph.Phase C.n) :
    ampLp (C.amplitudeAt z) = (C.coordinates.symm z : RealFrameAmbient) := by
  let u : commonSpan g := ⟨ampLp (C.amplitudeAt z), C.amplitudeAt_mem z⟩
  have h : C.basis.repr u = complexLabel z.ofLp := by
    apply PiLp.ext
    intro i
    rw [OrthonormalBasis.repr_apply_apply]
    change ⟪(C.basis i : RealFrameAmbient), ampLp (C.amplitudeAt z)⟫_ℂ = _
    rw [← C.representatives i, ampLp_inner (C.valid i) (C.amplitudeAt_valid z),
      amplitudeAt, finiteLabel, pairAmp_portSum_right C.modes C.valid C.gram, coefficients_apply]
    rfl
  have hz := C.complex_coordinates (C.coordinates.symm z)
  rw [LinearIsometryEquiv.apply_symm_apply] at hz
  exact congrArg (fun v : commonSpan g => (v : RealFrameAmbient))
    (C.basis.repr.injective (h.trans hz))

/-- The physical symplectic pairing is exactly the ordered phase pairing. -/
theorem coordinates_pairing (u v : realSpan g) :
    (⟪(u : RealFrameAmbient), (v : RealFrameAmbient)⟫_ℂ).im =
      ⟪C.coordinates u, phaseMap C.n positionMomentumJ (C.coordinates v)⟫_ℝ := by
  let uc : commonSpan g := ⟨u.val, u.property⟩
  let vc : commonSpan g := ⟨v.val, v.property⟩
  change (⟪uc, vc⟫_ℂ).im = _
  rw [← C.basis.repr.inner_map_map uc vc]
  change (⟪C.basis.repr u, C.basis.repr v⟫_ℂ).im = _
  rw [← C.complex_coordinates u, ← C.complex_coordinates v,
    complexLabel_inner_im, EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM]
  rw [star_trivial, dotProduct_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Read any supplied real-linear frame operator whose range is in the common span. -/
def coordinateMap (A : E →L[ℝ] RealFrameAmbient) (hA : ∀ a, A a ∈ commonSpan g) :
    E →L[ℝ] TerminalQuadraticGraph.Phase C.n :=
  C.coordinates.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.codRestrict (realSpan g) hA)

theorem coordinateMap_apply_norm (A : E →L[ℝ] RealFrameAmbient)
    (hA : ∀ a, A a ∈ commonSpan g) (a : E) :
    ‖C.coordinateMap A hA a‖ = ‖A a‖ :=
  C.coordinates.norm_map ⟨A a, hA a⟩

/-- In particular, reading the signed omission preserves its operator norm exactly. -/
theorem coordinateMap_norm (A : E →L[ℝ] RealFrameAmbient)
    (hA : ∀ a, A a ∈ commonSpan g) : ‖C.coordinateMap A hA‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
    rw [C.coordinateMap_apply_norm]
    exact A.le_opNorm a
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
    rw [← C.coordinateMap_apply_norm A hA]
    exact (C.coordinateMap A hA).le_opNorm a

/-- The frame read is exact for every coefficient vector. -/
theorem ampLp_coordinateMap (A : E →L[ℝ] RealFrameAmbient)
    (hA : ∀ a, A a ∈ commonSpan g) (a : E) :
    ampLp (C.amplitudeAt (C.coordinateMap A hA a)) = A a := by
  rw [C.ampLp_amplitudeAt]
  change (C.coordinates.symm (C.coordinates ⟨A a, hA a⟩) : RealFrameAmbient) = A a
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem coordinateMap_pairing (A B : E →L[ℝ] RealFrameAmbient)
    (hA : ∀ a, A a ∈ commonSpan g) (hB : ∀ a, B a ∈ commonSpan g) (a b : E) :
    (⟪A a, B b⟫_ℂ).im =
      ⟪C.coordinateMap A hA a, phaseMap C.n positionMomentumJ (C.coordinateMap B hB b)⟫_ℝ :=
  C.coordinates_pairing ⟨A a, hA a⟩ ⟨B b, hB b⟩

/-- Reading and then correcting the affine frame gives the same physical
amplitude as correcting the original affine frame. -/
theorem ampLp_affine_comp (A Δ : E →L[ℝ] RealFrameAmbient)
    (hA : ∀ a, A a ∈ commonSpan g) (hΔ : ∀ a, Δ a ∈ commonSpan g)
    (t : ℝ) (D : E →L[ℝ] E) (a : E) :
    ampLp (C.amplitudeAt (((C.coordinateMap A hA + t • C.coordinateMap Δ hΔ).comp D) a)) =
      ((A + t • Δ).comp D) a := by
  rw [C.ampLp_amplitudeAt]
  change (C.coordinates.symm
      (C.coordinates ⟨A (D a), hA (D a)⟩ + t • C.coordinates ⟨Δ (D a), hΔ (D a)⟩) :
        RealFrameAmbient) = A (D a) + t • Δ (D a)
  rw [map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- Supply the frame-form equality used by the compact endpoint directly
from a physical pairing identity on the initial frame. -/
theorem frameForm_coordinateMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] RealFrameAmbient) (hA : ∀ a, A a ∈ commonSpan g) (J₀ : H →L[ℝ] H)
    (hForm : ∀ a b : H, (⟪A a, A b⟫_ℂ).im = ⟪a, J₀ b⟫_ℝ) :
    frameForm (↑(positionMomentumUnit C.n)) (C.coordinateMap A hA) = J₀ := by
  apply ContinuousLinearMap.ext
  intro b
  apply ext_inner_left ℝ
  intro a
  change ⟪a, (C.coordinateMap A hA).adjoint
    (phaseMap C.n positionMomentumJ (C.coordinateMap A hA b))⟫_ℝ = ⟪a, J₀ b⟫_ℝ
  rw [ContinuousLinearMap.adjoint_inner_right, ← C.coordinateMap_pairing A A hA hA a b]
  exact hForm a b

section Endpoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {J₀ : (H →L[ℝ] H)ˣ} {A Δ : H →L[ℝ] RealFrameAmbient}
  {hA : ∀ a, A a ∈ commonSpan g} {hΔ : ∀ a, Δ a ∈ commonSpan g}

/-- The finite Weyl label at the endpoint is the original compact amplitude
evaluated at the corrected coefficients. -/
theorem ampLp_correctedFrame
    (T : CompactTransport (positionMomentumUnit C.n) J₀
      (C.coordinateMap A hA) (C.coordinateMap Δ hΔ)) (a : H) :
    ampLp (C.amplitudeAt (T.correctedFrame a)) = ((A + Δ).comp (T.correction 1)) a := by
  simpa only [CompactTransport.correctedFrame, one_smul] using
    C.ampLp_affine_comp A Δ hA hΔ 1 (T.correction 1) a

/-- Apply the compact endpoint using the original physical label amplitudes. -/
theorem endpoint_physical
    (T : CompactTransport (positionMomentumUnit C.n) J₀
      (C.coordinateMap A hA) (C.coordinateMap Δ hΔ))
    {c : Constants} (x : Realized c)
    (hSmall : (transportMajorant (positionMomentumUnit C.n) J₀
      (C.coordinateMap A hA) (C.coordinateMap Δ hΔ) : ℝ) ≤ Real.log (3 / 2))
    (a : H) (z w : Label) (hz : ampLp (amplitude c.hbar z) = A a)
    (hw : ampLp (amplitude c.hbar w) = ((A + Δ).comp (T.correction 1)) a) (v : x.H.E) :
    let U := T.endpoint x C.modes C.valid C.gram hSmall
    U (x.F.D (amplitude c.hbar z) v) = x.F.D (amplitude c.hbar w) (U v) :=
  T.endpoint_physical x C.modes C.valid C.gram hSmall a z w
    (hz.trans (C.ampLp_coordinateMap A hA a).symm)
    (hw.trans (C.ampLp_correctedFrame T a).symm) v

end Endpoint

end PhaseChart

section List

variable {ι κ : Type*} [Fintype ι]

/-- The original physical superposition of the supplied amplitude rows. -/
def amplitudeCombination (f : ι → Amp) (u : EuclideanSpace ℝ ι) : Amp :=
  ∑ i, u i • f i

theorem amplitudeCombination_valid (f : ι → Amp) (hf : ∀ i, Amplitude (f i))
    (u : EuclideanSpace ℝ ι) : Amplitude (amplitudeCombination f u) :=
  amplitudeSum _ fun i _ => amplitudeReal (u i) (hf i)

/-- Operator on the original amplitude L² space determined by the finite rows. -/
def amplitudeOperator (f : ι → Amp) : EuclideanSpace ℝ ι →L[ℝ] RealFrameAmbient :=
  ({ toFun := fun u => ∑ i, u i • ampLp (f i)
     map_add' := fun u v => by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
     map_smul' := fun t u => by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
       RingHom.id_apply] } : EuclideanSpace ℝ ι →ₗ[ℝ] RealFrameAmbient).toContinuousLinearMap

theorem ampLp_amplitudeCombination (f : ι → Amp) (hf : ∀ i, Amplitude (f i))
    (u : EuclideanSpace ℝ ι) : ampLp (amplitudeCombination f u) = amplitudeOperator f u := by
  have h (s : Finset ι) : ampLp (∑ i ∈ s, u i • f i) = ∑ i ∈ s, u i • ampLp (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ampLp_add (amplitudeReal (u i) (hf i))
        (amplitudeSum s fun j _ => amplitudeReal (u j) (hf j)), ih, real_smul_amp,
        ampLp_smul _ (hf i)]
      rfl
  exact h Finset.univ

/-- The finite real-linear operator takes values in the span of any supplied
list containing its rows, in particular their joint initial and omission list. -/
theorem amplitudeOperator_mem (f : ι → Amp) (g : κ → Amp)
    (h : ∀ i, ampLp (f i) ∈ commonSpan g) (u : EuclideanSpace ℝ ι) :
    amplitudeOperator f u ∈ commonSpan g := by
  change (∑ i, u i • ampLp (f i)) ∈ commonSpan g
  apply Submodule.sum_mem
  intro i _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact (commonSpan g).smul_mem _ (h i)

/-- The signed omission for the affine transport is the compact frame
minus the initial frame in the original amplitude space. -/
theorem amplitudeOperator_sub (f k : ι → Amp) (hf : ∀ i, Amplitude (f i))
    (hk : ∀ i, Amplitude (k i)) :
    amplitudeOperator (fun i => k i - f i) = amplitudeOperator k - amplitudeOperator f := by
  ext1 u
  change (∑ i, u i • ampLp (k i - f i)) =
    (∑ i, u i • ampLp (k i)) - ∑ i, u i • ampLp (f i)
  simp only [ampLp_sub (hk _) (hf _), smul_sub, Finset.sum_sub_distrib]

end List

end QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates
