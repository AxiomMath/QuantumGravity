import QG.Scalar.Measurements.NullFaces.Operators.FaceCurvedWardProbe
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicGreenTail
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedSwap
import QG.Scalar.Measurements.NullFaces.Operators.FaceLocalizedGreenTranspose

/-! The localized curved Ward current supplies the two signed marked rows.
The same weighted real space supplies the two replacement directions in the
writer estimate on its original combined dyadic cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProduct InnerProductSpace Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Boson QG.Boson.Removal
open QG.Recognition QG.Spectral QG.Witness

attribute [local instance] InnerProductSpace.complexToReal

@[reducible] local instance faceWardClippedNormed : NormedSpace ℝ FaceOneBody :=
  (InnerProductSpace.complexToReal (G := FaceOneBody)).toNormedSpace

@[reducible] local instance faceWardClippedSubmoduleInner (N : Submodule ℝ FaceOneBody) :
    InnerProductSpace ℝ N := Submodule.innerProductSpace N

@[reducible] local instance faceWardClippedSubmoduleNormed (N : Submodule ℝ FaceOneBody) :
    NormedSpace ℝ N := (faceWardClippedSubmoduleInner N).toNormedSpace

@[reducible] local instance faceWardClippedNorm (N : Submodule ℝ FaceOneBody) :
    Norm (N →L[ℝ] FaceOneBody) :=
  @ContinuousLinearMap.hasOpNorm ℝ ℝ N FaceOneBody _ _ _ _
    (faceWardClippedSubmoduleNormed N) faceWardClippedNormed (RingHom.id ℝ)

section Ward

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}

/-- The trace data for one source on the actual original face, with the
advanced-minus-retarded sign. The geometry retains the same lift for all
probes and both phase orientations. -/
structure FaceWardTraceGeometry (V : Inverse H D positive C) (J : Source)
    (Z : Source → FaceMasterCauchy) (B rIn : ℝ) where
  retarded : Source
  advanced : Source
  retardedGreen : Green c D.g D.field D.slab J retarded true
  advancedGreen : Green c D.g D.field D.slab J advanced false
  trace : QG.Canonical.Null.NullData D H positive (advanced - retarded) (V.read J)
  support : ∀ j r, (Z (advanced - retarded)).1 j r ≠ 0 ∨
    (Z (advanced - retarded)).2 j r ≠ 0 → r ∈ Icc 0 rIn
  configuration : MemLp (faceMasterProfile (Z (advanced - retarded)).1) 2 faceMasterRadialMeasure
  momentum : MemLp (faceMasterProfile (Z (advanced - retarded)).2) 2 faceMasterRadialMeasure
  green : ∀ v : Label, sourcePair D.g J (faceWardVariation D v) =
    c.hbar * faceMasterCauchySigma B (Z (faceWardVariation D v)) (Z (advanced - retarded))

set_option maxHeartbeats 900000 in
/-- A common cutoff, chosen before the source, yields its original inverse's
continuous weighted row. At the mark the two actual transported probes give
`2 Im` and `-2 Re` in incident coordinates. -/
theorem faceWard_clipped_trace_rows
    (V : Inverse H D positive C) {ι : Type*} (J : ι → Source)
    (hJ : ∀ i, completeIn D (J i)) (Z : Source → FaceMasterCauchy)
    {B rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) (hB : rIn < B)
    (G : ∀ i, FaceWardTraceGeometry V (J i) Z B rIn)
    (S : History → Tangent) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ)
    {K : ℝ} (hK : 0 ≤ K) (a : ModeIndex → ℝ)
    (ha : Summable fun j => (a j)^2) (ha₀ : ∀ j, 0 ≤ a j)
    (hLift : ∀ (χ : ContDiffBump (0 : ℝ)), (∀ r ∈ Icc 0 rIn, χ r = 1) →
      tsupport χ ⊆ Metric.ball 0 rOut →
      ∀ v : Label, Annular (amplitude c.hbar v) →
        (∃ T : ℝ, T < 1 ∧ ∀ k, T ≤ c.hbar * ‖k‖ → amplitude c.hbar v k = 0) →
        let y := faceMasterCauchyCut χ (Z (faceWardVariation D v))
        let E := K * normAmp (toEnergy c (amplitude c.hbar v))
        (∀ j, Measurable (y.1 j)) ∧ (∀ j, Measurable (faceMasterRadialDerivative y.1 j)) ∧
        (∀ j, Measurable (y.2 j)) ∧
        (∀ j r, 0 < r →
          let d := E * (Ioo (0 : ℝ) rOut).indicator (fun _ => a j) r
          |y.1 j r| ≤ d ∧ |faceMasterRadialDerivative y.1 j r| ≤ d ∧
            |faceMasterCentrifugal positive y.1 j r| ≤ d ∧ |y.2 j r| ≤ d) ∧
        (∀ h : FaceMasterFormDomain positive y.1,
          faceMasterFormCoordinates h ∈ faceMasterRegularForm positive)) :
    ∃ χ : ContDiffBump (0 : ℝ), (∀ r ∈ Icc 0 rIn, χ r = 1) ∧
      tsupport χ ⊆ Metric.ball 0 rOut ∧ ∀ i,
      let g := G i
      let f := V.f (V.read (J i))
      let fMark := faceWardMarkedAmp (z := z) S ℓ t f
      let W := fun k : Space3 => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹
      let price := Real.sqrt (‖g.configuration.toLp _‖ ^ 2 +
        ‖faceMasterMomentumDual positive (g.momentum.toLp _)‖ ^ 2)
      (Amplitude (weightAmp W f) ∧ normAmp (weightAmp W f) ≤
        2 * normAmp f + (Real.sqrt (rOut * ∑' j, (a j)^2) * K) * price) ∧
      ∀ (v vI : Label) (u : Amp), amplitude c.hbar v =ᵐ[volume] u →
        amplitude c.hbar vI =ᵐ[volume] Complex.I • u →
        let current (p : Label) := faceMasterCauchySigma B
          (faceMasterCauchyCut χ (Z (faceWardVariation D p))) (Z (g.advanced - g.retarded))
        (2 * (pairAmp (faceWardMarkedAmp (z := z) S ℓ t (amplitude c.hbar v)) fMark).im =
          current v ∧
        2 * (pairAmp (faceWardMarkedAmp (z := z) S ℓ t (amplitude c.hbar vI)) fMark).im =
          current vI) ∧
        (current v = 2 * (pairAmp u f).im ∧ current vI = -2 * (pairAmp u f).re) := by
  obtain ⟨χ, hone, hsupp⟩ := faceMasterCutoff_exists hIn hOut
  refine ⟨χ, hone, hsupp, fun i => ?_⟩
  let g := G i
  let label := Z (g.advanced - g.retarded)
  have hsupport (j r) (hr : r ∈ Ioi (0 : ℝ) \ Ioo 0 B) :
      label.1 j r = 0 ∧ label.2 j r = 0 := by
    constructor
    · by_contra hn
      exact hr.2 ⟨hr.1, (g.support j r (Or.inl hn)).2.trans_lt hB⟩
    · by_contra hn
      exact hr.2 ⟨hr.1, (g.support j r (Or.inr hn)).2.trans_lt hB⟩
  have hχ (j r) (hr : label.1 j r ≠ 0 ∨ label.2 j r ≠ 0) : χ r = 1 :=
    hone r (g.support j r hr)
  refine ⟨faceWard_continuousWeight_of_master_envelopes V (J i) (hJ i) Z label
    (hIn.trans hOut).le hK χ hsupport hχ g.green g.configuration g.momentum a ha ha₀
    (hLift χ hone hsupp), ?_⟩
  intro v vI u hu huI
  have hAt (p : Label) := faceWard_sourcePair_atMark V S hℓ t (J i) (hJ i) p
  have hPair (p : Label) :
      2 * (pairAmp (faceWardMarkedAmp (z := z) S ℓ t (amplitude c.hbar p))
        (faceWardMarkedAmp (z := z) S ℓ t (V.f (V.read (J i))))).im =
          faceMasterCauchySigma B (faceMasterCauchyCut χ (Z (faceWardVariation D p))) label := by
    apply mul_left_cancel₀ c.quantum.ne'
    rw [faceMasterCauchySigma_cut_left _ _ _ _ hχ, ← g.green p, hAt p]
    ring
  have hSigned := faceWard_localizedGreen_quadratures V (J i) (hJ i) v vI hu huI B χ
    (Z (faceWardVariation D v)) (Z (faceWardVariation D vI)) label hχ (g.green v) (g.green vI)
  exact ⟨⟨hPair v, hPair vI⟩, hSigned.1.symm, hSigned.2.symm⟩

set_option maxHeartbeats 1000000 in
/-- The two lifts of physical probes at a mark are independent. The transport
is real symplectic, so each physical phase direction is matched to its own
incident label before applying the signed Green identity. -/
theorem faceWard_clipped_marked_quadratures
    (V : Inverse H D positive C) (J : Source) (hJ : completeIn D J)
    (Z : Source → FaceMasterCauchy) {B rIn : ℝ}
    (G : FaceWardTraceGeometry V J Z B rIn)
    (S : History → Tangent) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) (χ : ℝ → ℝ)
    (hχ : ∀ r ∈ Icc 0 rIn, χ r = 1)
    (v vI : Label) (u : Amp)
    (hu : faceWardMarkedAmp (z := z) S ℓ t (amplitude c.hbar v) =ᵐ[volume] u)
    (huI : faceWardMarkedAmp (z := z) S ℓ t (amplitude c.hbar vI) =ᵐ[volume] Complex.I • u) :
    let f := faceWardMarkedAmp (z := z) S ℓ t (V.f (V.read J))
    let current (p : Label) := faceMasterCauchySigma B
      (faceMasterCauchyCut χ (Z (faceWardVariation D p))) (Z (G.advanced - G.retarded))
    2 * (pairAmp u f).im = current v ∧ -2 * (pairAmp u f).re = current vI := by
  let f := faceWardMarkedAmp (z := z) S ℓ t (V.f (V.read J))
  let label := Z (G.advanced - G.retarded)
  have hPair (p : Label) (w : Amp)
      (hw : faceWardMarkedAmp (z := z) S ℓ t (amplitude c.hbar p) =ᵐ[volume] w) :
      2 * (pairAmp w f).im = faceMasterCauchySigma B
        (faceMasterCauchyCut χ (Z (faceWardVariation D p))) label := by
    have hAt := faceWard_sourcePair_atMark V S hℓ t J hJ p
    rw [realFrame_pair_congr hw EventuallyEq.rfl] at hAt
    apply mul_left_cancel₀ c.quantum.ne'
    rw [faceMasterCauchySigma_cut_left B χ _ _ (fun j r hr => hχ r (G.support j r hr)),
      ← G.green p, hAt]
    ring
  refine ⟨hPair v u hu, ?_⟩
  have hi := hPair vI (Complex.I • u) huI
  rw [pair_smul_left, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im] at hi
  linarith

set_option maxHeartbeats 1200000 in
/-- Apply the original master form estimate to the marked probes and bound
the resulting continuous weight on the rotated writer core. The new supplier
is a half-energy bound on the localized lift of the pulled-back physical
probe. -/
theorem faceWard_clipped_weight_at_mark
    (V : Inverse H D positive C) {ι : Type*} (J : ι → Source)
    (hJ : ∀ i, completeIn D (J i)) (Z : Source → FaceMasterCauchy)
    {B rIn : ℝ} (hB : rIn < B) (G : ∀ i, FaceWardTraceGeometry V (J i) Z B rIn)
    (S : History → Tangent) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) (χ : ℝ → ℝ)
    (hχ : ∀ r ∈ Icc 0 rIn, χ r = 1)
    {P K : ℝ} (hP : 0 ≤ P)
    (hSize : ∀ i, let g := G i
      Real.sqrt (‖g.configuration.toLp _‖ ^ 2 +
        ‖faceMasterMomentumDual positive (g.momentum.toLp _)‖ ^ 2) ≤
        K * normAmp (faceWardMarkedAmp (z := z) S ℓ t (V.f (V.read (J i)))))
    (hLift : ∀ u : Amp, Annular u →
      (∃ T : ℝ, T < 1 ∧ ∀ k, T ≤ c.hbar * ‖k‖ → u k = 0) →
      ∃ v : Label, faceWardMarkedAmp (z := z) S ℓ t (amplitude c.hbar v) =ᵐ[volume] u ∧
        let y := faceMasterCauchyCut χ (Z (faceWardVariation D v))
        ∃ (hq : FaceMasterFormDomain positive y.1)
          (hp : MemLp (faceMasterProfile y.2) 2 faceMasterRadialMeasure),
          faceMasterFormCoordinates hq ∈ faceMasterRegularForm positive ∧
          Real.sqrt (‖faceMasterFormCoordinates hq‖^2 + ‖hp.toLp _‖^2) ≤
            P * normAmp (weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖)) u)) :
    ∃ (f : ι → Amp) (hf : ∀ i, Amplitude (f i)),
      (∀ i, f i = faceWardMarkedAmp (z := z) S ℓ t (V.f (V.read (J i)))) ∧
      ∀ x ∈ range (fun i => Complex.I • faceOneBodyOfAmp (f i) (hf i)),
        Amplitude (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) (frameRep x)) ∧
        normAmp (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) (frameRep x)) ≤
          (2 + P * K / 2) * ‖x‖ := by
  let f₀ (i : ι) := V.f (V.read (J i))
  let f (i : ι) := faceWardMarkedAmp (z := z) S ℓ t (f₀ i)
  obtain ⟨_, hDirect⟩ := (S [(z,t)]).continuous.1
  have hf (i : ι) : Amplitude (f i) := dilate_valid hℓ
    (hDirect (f₀ i) ((V.norm (V.read (J i)) (V.trace (J i) (hJ i)).1.1).1)).1
  refine ⟨f, hf, fun i => rfl, ?_⟩
  rintro _ ⟨i, rfl⟩
  let g := G i
  let label := Z (g.advanced - g.retarded)
  let size := Real.sqrt (‖g.configuration.toLp _‖ ^ 2 +
    ‖faceMasterMomentumDual positive (g.momentum.toLp _)‖ ^ 2)
  have hs (j r) (hr : r ∈ Ioi (0 : ℝ) \ Ioo 0 B) :
      label.1 j r = 0 ∧ label.2 j r = 0 := by
    constructor
    · by_contra hn
      exact hr.2 ⟨hr.1, (g.support j r (Or.inl hn)).2.trans_lt hB⟩
    · by_contra hn
      exact hr.2 ⟨hr.1, (g.support j r (Or.inr hn)).2.trans_lt hB⟩
  have hSize₀ : 0 ≤ size := Real.sqrt_nonneg _
  have hSizeI : size ≤ K * normAmp (f i) := hSize i
  have hCost : 0 ≤ P * size / 2 := by positivity
  have hLow := faceGreen_lowWeight_of_smooth_tests c.quantum (hf i) hCost ?_
  · have hW := faceGreen_continuousWeight_of_low (hf i) hLow
    have hRot := faceGreen_rotated_core (hf i) _ hW.1
    refine ⟨hRot.1, ?_⟩
    rw [hRot.2, norm_smul, Complex.norm_I, one_mul]
    change _ ≤ (2 + P * K / 2) * ‖ampLp (f i)‖
    rw [ampLp_norm (hf i)]
    have h := mul_le_mul_of_nonneg_left hSizeI hP
    linarith only [hW.2, h]
  · intro u hu hLow
    obtain ⟨v, hv, hq, hp, hReg, hNorm⟩ := hLift u hu hLow
    let probe := Z (faceWardVariation D v)
    let y := faceMasterCauchyCut χ probe
    let eProbe := normAmp (weightAmp (fun k => Real.sqrt (c.hbar * ‖k‖)) u)
    have hCurrent := faceMasterCauchySigma_orderOne hq hReg hp g.configuration g.momentum hs
    have hBound := hCurrent.trans (mul_le_mul_of_nonneg_right hNorm hSize₀)
    have hAt := faceWard_sourcePair_atMark V S hℓ t (J i) (hJ i) v
    rw [realFrame_pair_congr hv EventuallyEq.rfl] at hAt
    have hPair : 2 * (pairAmp u (f i)).im = faceMasterCauchySigma B y label := by
      dsimp only [y]
      apply mul_left_cancel₀ c.quantum.ne'
      rw [faceMasterCauchySigma_cut_left B χ _ _ (fun j r hr => hχ r (g.support j r hr)),
        ← g.green v, hAt]
      unfold f f₀
      ring
    change |faceMasterCauchySigma B y label| ≤ (P * eProbe) * size at hBound
    rw [← hPair, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] at hBound
    change |(pairAmp u (f i)).im| ≤ (P * size / 2) * eProbe
    linarith only [hBound]

end Ward

@[reducible] local instance faceWardClippedOutNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Norm (FaceOneBody →L[ℝ] E) :=
  @ContinuousLinearMap.hasOpNorm ℝ ℝ FaceOneBody E _ _ _ _
    faceWardClippedNormed inferInstance (RingHom.id ℝ)

section Projection

/-- The sign of the real transpose for the unused-space projection.
The imaginary rotation is on the input label space, so the current on the
unrotated test enters with factor `-1/2`. -/
theorem faceWard_clipped_real_transpose_sign {f u : Amp}
    (hf : Amplitude f) (hu : Amplitude u) {σ : ℝ}
    (hGreen : 2 * (pairAmp u f).im = σ) :
    ⟪faceOneBodyOfAmp u hu, Complex.I • faceOneBodyOfAmp f hf⟫_ℝ = -σ / 2 := by
  rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex]
  change (⟪ampLp u, Complex.I • ampLp f⟫_ℂ).re = _
  rw [inner_smul_right, ampLp_inner hu hf, Complex.I_mul_re]
  linarith only [hGreen]


set_option maxHeartbeats 3000000 in
/-- Two copies of the continuous-to-dyadic tail theorem, with one exhaustion
index for the marked faces. The nuclear expansion comes from the localized
master approximants, and the weight on the real writer space comes from its
specified dense core. -/
theorem faceWard_clipped_common_tail
    {c : Constants} {R : ℝ} (hR : 0 < R)
    (N : Bool → Submodule ℝ FaceOneBody) [∀ m, CompleteSpace (N m)]
    {κ : Bool → Type*} (basis : ∀ m, HilbertBasis (κ m) ℝ (N m))
    (core : Bool → Set FaceOneBody)
    (hDenseCore : ∀ m, (N m : Set FaceOneBody) ⊆ closure (core m))
    (K : Bool → ℝ) (hK : ∀ m, 0 ≤ K m)
    (hCore : ∀ m, ∀ f ∈ core m,
      Amplitude (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) (frameRep f)) ∧
      normAmp (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) (frameRep f)) ≤ K m * ‖f‖)
    {E : Bool → Type*} [∀ m, NormedAddCommGroup (E m)]
    [∀ m, InnerProductSpace ℝ (E m)] [∀ m, CompleteSpace (E m)]
    (A : ∀ m, FaceOneBody →L[ℝ] E m) (B : ∀ m, N m →L[ℝ] E m)
    (hTranspose : ∀ m (v : N m), frameRep (((A m)†) (B m v) : FaceOneBody) =ᵐ[volume]
      {k : Space3 | c.hbar * ‖k‖ ≤ R}.indicator
        (weightAmp (fun k => 1 + (Real.sqrt (c.hbar * ‖k‖))⁻¹) (frameRep (v : FaceOneBody))))
    (M : ∀ m, ℕ → Submodule ℝ (E m)) [∀ m j, FiniteDimensional ℝ (M m j)]
    (Aₙ : ∀ m j, FaceOneBody →L[ℝ] M m j)
    (rank : Bool → ℕ) (err : Bool → ℝ) (hErrNonneg : ∀ m, 0 ≤ err m)
    (hRank : ∀ m j, Module.finrank ℝ (M m j) ≤ rank m * 8 ^ j)
    (hErr : ∀ m j, ‖A m - (M m j).subtypeL ∘L Aₙ m j‖ ≤ err m * ((1 : ℝ) / 32) ^ j)
    (X : Bool → ℕ → Submodule ℂ FaceOneBody) [∀ m n, (X m n).HasOrthogonalProjection]
    [∀ m n, ((faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R}) ⊓
      (X m n)ᗮ).HasOrthogonalProjection]
    (hX : ∀ m, Monotone (X m))
    (hDense : ∀ m, (⨆ n, X m n).topologicalClosure =
      faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ∀ m, N m →L[ℝ] FaceOneBody,
      (∀ m, ‖C m‖ ≤ K m) ∧
      (∀ m (v : N m), frameRep (C m v : FaceOneBody) =ᵐ[volume]
        weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹)
          (frameRep (v : FaceOneBody))) ∧
      ∀ᶠ n : ℕ in atTop, ∀ m,
        let U := faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R} ⊓ (X m n)ᗮ
        Summable (fun k => ‖U.starProjection (C m (basis m k))‖^2) ∧
          (∑' k, ‖U.starProjection (C m (basis m k))‖^2) ≤ ε^2 := by
  have hWeights (m : Bool) := faceGreen_dyadicWeight_of_core (N m) (core m) (hDenseCore m)
    c.quantum.le hR (hK m) (hCore m)
  choose C hCbound hC using hWeights
  refine ⟨C, hCbound, hC, eventually_all.mpr fun m => ?_⟩
  obtain ⟨_, u, v, hu, hv, _, hNuclear⟩ := faceGreenTranspose_nuclear_of_dyadic
    (V := N m) (K := FaceOneBody) (E := E m) (A m) (B m) (M m) (Aₙ m) (rank m) (hErrNonneg m) (hRank m) (hErr m)
  have hMeas : MeasurableSet {k : Space3 | c.hbar * ‖k‖ ≤ R} :=
    measurableSet_le (by fun_prop) measurable_const
  exact faceDyadicGreen_tail_of_continuous (V := N m) (basis m) c.quantum.le hR hMeas
    (fun v => (v : FaceOneBody)) (C m) ((A m)† ∘L B m) (hC m) (hTranspose m)
    u v hu hv hNuclear (X m) (hX m) (hDense m) hε

variable {H Y : Hilbert} {c : Constants} {ι : Type} {u : ι → Amp} {s : Finset ι}

set_option maxHeartbeats 1500000 in
/-- The original writer uses the skew complement of its entire marked core.
The common projected Green column bound supplies both real directions, with
the original combined spectrum and selected auxiliary family. -/
theorem faceWard_clipped_writer_of_green_tail
    (F : Fock H c.hbar) (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (J : Split H (faceSelectedFock F u s) Y)
    (B : Spectrum (faceSelectedFock F u s)) (w : s → ℝ) (hw : ∀ i, 0 < w i)
    (hB : ∀ t z, B.bounded (wave t) (faceSelectedExp F u s z) =
      faceSelectedExp F u s (faceStepCoordinates w t z))
    {R L P : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, faceDyadicSymbol c.hbar R k ≠ w i → u i k = 0)
    (hSmall : ∀ i, w i ≤ R) (A : Shear c) (white : WhiteBasis)
    {K : Shell 3 → Spins 3 → ℂ} (hKm : ∀ a, Measurable fun k => K k a)
    (hKb : ∀ k a, ‖K k a‖ ≤ P * resetCutRatio A.cut k)
    (hK : ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep u) (frameRep v) (frameRep w) p).re)
    (a : FaceWickCubic)
    (ha : ∀ u v w,
      let h := fun k : Space3 => c.hbar * ‖k‖
      let hm : Measurable h := by dsimp [h]; fun_prop
      let he : ∀ k, h (-k) = h k := by simp [h]
      let V := fun z => resetDilateReal (zero_lt_one.trans_le hL) (faceHighBandWhite hm he R z)
      a.A u v w = A.A (V u) (V v) (V w))
    (E : Spectrum Y) (hE : ∀ x y,
      E.law (J.pair x y) = faceCombinedLaw (faceStepEnergy F (faceDyadicSymbol_measurable c.hbar R)) B x y)
    (hVac : B.law (faceSelectedVacuum F u s) = Measure.dirac 0)
    (A₀ : Between H (joint H ℕ)) (hA₀ : ‖A₀‖ ≤ 1) {D : ℝ} (hD : 0 ≤ D)
    (v : (joint H ℕ).E) (hv : ‖v‖ ≤ 1)
    (Z : Set Amp) (hZ : ∀ f ∈ Z, Amplitude f)
    (hEntries : ∀ k, faceWriterEntry A₀ k ∈
      generated (unitaryOp '' ((fun f => a.weyl c.hbar (faceFockSectors F) white f) '' Z)))
    (N : Submodule ℝ FaceOneBody) [CompleteSpace N]
    (hWriter : ∀ f (hf : f ∈ Z), Complex.I • faceOneBodyOfAmp f (hZ f hf) ∈ N)
    (X : Submodule ℂ FaceOneBody)
    (hUnused : ∀ i : s, faceOneBodyOfAmp (u i) (hu i) ∈ Xᗮ)
    (C : N →L[ℝ] FaceOneBody)
    (hC : ∀ v : N, frameRep (C v : FaceOneBody) =ᵐ[volume]
      weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹)
        (frameRep (v : FaceOneBody)))
    {κ : Type*} (basis : HilbertBasis κ ℝ N) {ε : ℝ} (hε : 0 ≤ ε)
    [((faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R}) ⊓ Xᗮ).HasOrthogonalProjection]
    (hs : Summable fun k =>
      ‖((faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R}) ⊓ Xᗮ).starProjection
        (C (basis k))‖ ^ 2)
    (hTail : (∑' k, ‖((faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R}) ⊓ Xᗮ).starProjection
        (C (basis k))‖ ^ 2) ≤ ε ^ 2) :
    Nonempty (FaceUnusedModeComparison (H := H) (K := joint H ℕ) A₀ F.o
      (amplify ℕ (F.energy.P (Iic D)) v) (amplify ℕ (faceFamilyOccupation F u s))
      ((Real.pi / 2) * faceProjectedSwapError c P (2 * D) R
        (fun _ => ((Real.sqrt 2)⁻¹ * ‖C‖) * ε))) := by
  let Low := faceOneBodyMomentumSubspace {k : Space3 | c.hbar * ‖k‖ ≤ R}
  let U := Low ⊓ Xᗮ
  have hU (i : s) : faceOneBodyOfAmp (u i) (hu i) ∈ U := by
    refine ⟨?_, hUnused i⟩
    have hf : ∀ᵐ k ∂volume, k ∉ {k : Space3 | c.hbar * ‖k‖ ≤ R} → u i k = 0 := by
      filter_upwards [hSupport i] with k hk hkOut
      have hle := (faceDyadicRound_bounds (zero_lt_one.trans_le hR)
        (mul_nonneg c.quantum.le (norm_nonneg k))).1
      exact hk (ne_of_gt ((hSmall i).trans_lt ((lt_of_not_ge hkOut).trans_le hle)))
    exact (faceAmpOfBand (u i) (hu i) hf).property
  obtain ⟨g, hg, hgW, hSkew, hRows⟩ := faceProjectedQuadrature_green_rows hu hOrtho w hSupport
    N U hU C hC basis hs hTail
  let green : Bool → ℝ := fun _ => ((Real.sqrt 2)⁻¹ * ‖C‖) * ε
  have hGreen (j : Bool) : 0 ≤ green j :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)) (@ContinuousLinearMap.opNorm_nonneg ℝ ℝ N FaceOneBody _ _ _ _
        (faceWardClippedSubmoduleNormed N) faceWardClippedNormed (RingHom.id ℝ) C)) hε
  exact ⟨facePassiveUnusedMode_of_projected_quadratures F hu hOrtho J B w hw hB hR hL hSupport
    hSmall A white hKm hKb hK a ha g hg hgW green hGreen hRows E hE hVac A₀ hA₀ hD v hv
    Z hZ hEntries (fun j i f hf => hSkew j i f (hZ f hf) (hWriter f hf))⟩

end Projection

/-- Eventual clipping on each retained column gives a common clipping
height for the two marked faces and any fixed finite list of columns. -/
theorem faceWard_clipped_common_height {ι : Type*} [Finite ι]
    (P : Bool → ι → ℕ → Prop) (h : ∀ m i, ∀ᶠ n : ℕ in atTop, P m i n) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m i, P m i n := by
  exact eventually_atTop.mp (eventually_all.mpr fun m => eventually_all.mpr (h m))

open private faceAuxiliaryAmplifyUnitary from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveUnusedComparison

set_option maxHeartbeats 700000 in
/-- The clipped graphs for the two marked faces use one height on the two
vacua and all columns in a fixed finite list. The bounded products and the
conserved cut may be different on the two faces. -/
theorem faceWard_clipped_common_graphs
    {Y : Bool → Hilbert} {ι : Type*} [Finite ι]
    (U : ∀ m, ℝ → Unitary (Y m) (Y m)) (P : ∀ m, Op (Y m))
    (B : ∀ m, ℕ → Op (Y m)) (hB : ∀ m n, IsSelfAdjoint (B m n))
    (hP : ∀ m, P m * P m = P m)
    (hComm : ∀ m q (v : (Y m).E), P m (U m q v) = U m q (P m v))
    (h₀ : ∀ m (v : (Y m).E), U m 0 v = v)
    (hContinuous : ∀ m (v : (Y m).E), Continuous fun t => U m t v)
    (o : ∀ m, (Y m).E) (z : ∀ m, ι → (joint (Y m) ℕ).E)
    (ho : ∀ m, P m (o m) = o m) (hz : ∀ m i j, P m (z m i j) = z m i j)
    (hoNorm : ∀ m, ‖o m‖ ≤ 1) (hzNorm : ∀ m i, ‖z m i‖ ≤ 1)
    {η : Bool → ℝ} (hη : ∀ m, 0 ≤ η m)
    (G : ∀ m, FaceFixedCutSwapGenerator (U m) (P m) (B m) (η m))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m i,
      let t := Real.pi / 2
      FaceSwapGraphBound (G := Y m) (L := joint (Y m) ℕ)
        (U m t) (faceClippedUnitary (B m n) (hB m n) t)
        (faceAuxiliaryAmplifyUnitary (U m t))
        (faceClippedUnitary (H := joint (Y m) ℕ) (amplify ℕ (B m n))
          (faceClippedAmplify_selfAdjoint (Y := Y m) (B m n) (hB m n)) t)
        (o m) (z m i) (t * η m + δ) := by
  apply faceWard_clipped_common_height
  intro m i
  exact faceClippedSwap_eventually_graphBound (U m) (P m) (B m) (hB m) (hP m)
    (hComm m) (h₀ m) (hContinuous m) (o m) (z m i) (ho m) (hz m i) (hoNorm m) (hzNorm m i)
    (by positivity : 0 ≤ Real.pi / 2) (hη m) hδ (G m)

end QG.Scalar.Laboratory
