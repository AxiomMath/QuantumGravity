import QG.Scalar.Measurements.NullFaces.Operators.FaceOneBodyBand
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FaceCubicGreenRows
import QG.Scalar.Measurements.NullFaces.Operators.FaceOrdinaryProductIdentity

/-! Real orthogonal projection produces the replacing amplitudes, their
skew-complement condition, and the dyadic weighted residual rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal

abbrev FaceOneBody := ↥(faceOneBodyBand (Set.univ : Set Space3))

attribute [local instance] InnerProductSpace.complexToReal

@[reducible] local instance faceOneBodyRealNormed : NormedSpace ℝ FaceOneBody :=
  (InnerProductSpace.complexToReal (G := FaceOneBody)).toNormedSpace

@[reducible] local instance faceOneBodySubmoduleInner (N : Submodule ℝ FaceOneBody) : InnerProductSpace ℝ N :=
  Submodule.innerProductSpace N

@[reducible] local instance faceOneBodySubmoduleNormed (N : Submodule ℝ FaceOneBody) : NormedSpace ℝ N :=
  (faceOneBodySubmoduleInner N).toNormedSpace

@[reducible] local instance faceOneBodyOpNorm (N : Submodule ℝ FaceOneBody) : Norm (N →L[ℝ] FaceOneBody) :=
  @ContinuousLinearMap.hasOpNorm ℝ ℝ N FaceOneBody _ _ _ _
    (faceOneBodySubmoduleNormed N) faceOneBodyRealNormed (RingHom.id ℝ)

def faceOneBodyOfAmp (f : Amp) (hf : Amplitude f) : FaceOneBody :=
  faceAmpOfBand f hf (ae_of_all _ fun k hk => (hk (mem_univ k)).elim)

private theorem faceOneBodyOfAmp_rep (f : Amp) (hf : Amplitude f) :
    frameRep (faceOneBodyOfAmp f hf : RealFrameAmbient) =ᵐ[volume] f :=
  frameRep_ampLp hf

private theorem faceOneBodyOfAmp_inner (f g : Amp) (hf : Amplitude f) (hg : Amplitude g) :
    ⟪faceOneBodyOfAmp f hf,faceOneBodyOfAmp g hg⟫_ℂ = pairAmp f g :=
  ampLp_inner hf hg

private theorem faceOneBody_pair (x y : FaceOneBody) :
    ⟪x,y⟫_ℂ = pairAmp (frameRep x) (frameRep y) := by
  rw [← ampLp_inner (faceOneBodyBand_valid x) (faceOneBodyBand_valid y),
    ampLp_faceOneBodyBand_rep, ampLp_faceOneBodyBand_rep]
  rfl

private theorem faceOneBody_ae_amplitude {f g : Amp} (hf : Amplitude f) (he : f =ᵐ[volume] g) :
    Amplitude g := by
  refine ⟨fun i => (memLp_congr_ae (he.fun_comp fun a => a i)).mp (hf.1 i), ?_⟩
  filter_upwards [hf.2, he] with k hk h
  exact h ▸ hk

private theorem faceOneBody_weight_smul (e : Space3 → ℝ) (w : ℝ) {f : Amp}
    (hf : ∀ᵐ k ∂volume, e k ≠ w → f k = 0) :
    weightAmp (fun k => 1 + (Real.sqrt (e k))⁻¹) f =ᵐ[volume]
      ((1 + (Real.sqrt w)⁻¹ : ℝ) : ℂ) • f := by
  filter_upwards [hf] with k hk
  by_cases he : e k = w
  · simp [weightAmp, he]
  · simp [weightAmp, hk he]

private theorem faceOneBody_pair_weight_rep (e : Space3 → ℝ) (w : ℝ)
    {f : Amp} (hf : ∀ᵐ k ∂volume, e k ≠ w → f k = 0) {x y : FaceOneBody}
    (hy : frameRep y =ᵐ[volume] weightAmp (fun k => 1 + (Real.sqrt (e k))⁻¹) (frameRep x)) :
    pairAmp f (frameRep y) =
      ((1 + (Real.sqrt w)⁻¹ : ℝ) : ℂ) * pairAmp f (frameRep x) := by
  simp only [pairAmp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hf, hy] with k hk h
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases he : e k = w
  · simp only [weightAmp, he, Pi.smul_apply, smul_eq_mul]
    ring
  · simp [hk he]

private def faceOrdinarySwapPhase (j : Bool) : ℂ := if j then Complex.I else -1

private theorem faceOrdinarySwapDirection_phase (j : Bool) :
    faceOrdinarySwapDirection j = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * faceOrdinarySwapPhase j := by
  cases j <;> simp [faceOrdinarySwapDirection, faceOrdinarySwapPhase, div_eq_mul_inv, mul_comm]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- On the screened one-body carrier, orthogonally remove the real projection
onto the rotated local space. The Green bound is measured on the weighted
projection into the original unused complex space. -/
theorem faceProjectedQuadrature_green_rows {c : Constants} {R : ℝ}
    {ι : Type} {u : ι → Amp} {s : Finset ι}
    (hu : ∀ i, Amplitude (u i))
    (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)
    (w : s → ℝ)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, faceDyadicSymbol c.hbar R k ≠ w i → u i k = 0)
    (N : Submodule ℝ FaceOneBody) [CompleteSpace N]
    (U : Submodule ℂ FaceOneBody) [U.HasOrthogonalProjection]
    (hU : ∀ i : s, faceOneBodyOfAmp (u i) (hu i) ∈ U)
    (C : N →L[ℝ] FaceOneBody)
    (hC : ∀ v : N, frameRep (C v : FaceOneBody) =ᵐ[volume]
      weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹)
        (frameRep (v : FaceOneBody)))
    {κ : Type*} (b : HilbertBasis κ ℝ N) {ε : ℝ}
    (hs : Summable fun k => ‖U.starProjection (C (b k))‖ ^ 2)
    (hSmall : (∑' k, ‖U.starProjection (C (b k))‖ ^ 2) ≤ ε ^ 2) :
    ∃ g : Bool → s → Amp, (∀ j i, Amplitude (g j i)) ∧
      (∀ j i, Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹) (g j i))) ∧
      (∀ j i (f : Amp) (hf : Amplitude f), Complex.I • faceOneBodyOfAmp f hf ∈ N →
        pairAmp (g j i) f = pairAmp f (g j i)) ∧
      ∀ j, (∑ i, (1 + (Real.sqrt (w i))⁻¹)^2 *
        normAmp (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol c.hbar R k))⁻¹)
          (g j i - faceOrdinarySwapDirection j • u i))^2) ≤
        (((Real.sqrt 2)⁻¹ * ‖C‖) * ε)^2 := by
  let ω := faceDyadicSymbol c.hbar R
  let W (k : Space3) := 1 + (Real.sqrt (ω k))⁻¹
  let r : ℝ := (Real.sqrt 2)⁻¹
  let a (j : Bool) (i : s) := faceOrdinarySwapPhase j • u i
  have ha (j : Bool) (i : s) : Amplitude (a j i) := amplitude_smul _ (hu i)
  let x (j : Bool) (i : s) := faceOneBodyOfAmp (a j i) (ha j i)
  have hx (j : Bool) (i : s) : x j i = faceOrdinarySwapPhase j • faceOneBodyOfAmp (u i) (hu i) := by
    apply Subtype.ext
    exact ampLp_smul _ (hu i)
  have hxU (j : Bool) (i : s) : x j i ∈ U := by
    rw [hx]
    exact U.smul_mem _ (hU i)
  let q (j : Bool) (i : s) := N.orthogonalProjectionOnto (x j i)
  let qA (j : Bool) (i : s) : Amp := frameRep (q j i : FaceOneBody)
  let f (j : Bool) (i : s) : Amp := faceOrdinarySwapDirection j • u i
  let g (j : Bool) (i : s) : Amp := f j i - (r : ℂ) • qA j i
  have hf (j : Bool) (i : s) : Amplitude (f j i) := amplitude_smul _ (hu i)
  have hq (j : Bool) (i : s) : Amplitude (qA j i) := faceOneBodyBand_valid _
  have hg (j : Bool) (i : s) : Amplitude (g j i) := amplitude_sub (hf j i) (amplitude_smul _ (hq j i))
  have hLow (j : Bool) (i : s) : ∀ᵐ k ∂volume, ω k ≠ w i → f j i k = 0 := by
    filter_upwards [hSupport i] with k hk he
    change faceOrdinarySwapDirection j • u i k = 0
    rw [hk he, smul_zero]
  have haLow (j : Bool) (i : s) : ∀ᵐ k ∂volume, ω k ≠ w i → a j i k = 0 := by
    filter_upwards [hSupport i] with k hk he
    change faceOrdinarySwapPhase j • u i k = 0
    rw [hk he, smul_zero]
  have hfW (j : Bool) (i : s) : Amplitude (weightAmp W (f j i)) :=
    faceOneBody_ae_amplitude (amplitude_smul _ (hf j i)) (faceOneBody_weight_smul ω (w i) (hLow j i)).symm
  have hqW (j : Bool) (i : s) : Amplitude (weightAmp W (qA j i)) :=
    faceOneBody_ae_amplitude (faceOneBodyBand_valid (C (q j i))) (hC (q j i))
  have hSub (j : Bool) (i : s) :
      weightAmp W (g j i) = weightAmp W (f j i) - (r : ℂ) • weightAmp W (qA j i) := by
    funext k l
    change (W k : ℂ) * (f j i k l - (r : ℂ) * qA j i k l) = _
    change _ = (W k : ℂ) * f j i k l - (r : ℂ) * ((W k : ℂ) * qA j i k l)
    ring
  refine ⟨g, hg, fun j i => ?_, ?_, ?_⟩
  · rw [hSub]
    exact amplitude_sub (hfW j i) (amplitude_smul _ (hqW j i))
  · intro j i z hz hzN
    let Z := faceOneBodyOfAmp z hz
    have hp : faceOneBodyOfAmp (g j i) (hg j i) = r • (x j i - (q j i : FaceOneBody)) := by
      apply Subtype.ext
      change ampLp (f j i - (r : ℂ) • qA j i) = (r : ℂ) •
        (ampLp (a j i) - (q j i : FaceOneBody).val)
      rw [ampLp_sub (hf j i) (amplitude_smul _ (hq j i)), ampLp_smul _ (hq j i),
        ampLp_faceOneBodyBand_rep, smul_sub]
      congr 1
      have he : f j i = (r : ℂ) • a j i := by
        change faceOrdinarySwapDirection j • u i = (r : ℂ) • (faceOrdinarySwapPhase j • u i)
        rw [faceOrdinarySwapDirection_phase, smul_smul]
      rw [he, ampLp_smul _ (ha j i)]
    have hOrth := N.starProjection_inner_eq_zero (x j i) (Complex.I • Z) hzN
    have hOrth' : ⟪faceOneBodyOfAmp (g j i) (hg j i), Complex.I • Z⟫_ℝ = 0 := by
      calc
        _ = ⟪r • (x j i - (q j i : FaceOneBody)),Complex.I • Z⟫_ℝ :=
          congrArg (fun y : FaceOneBody => ⟪y,Complex.I • Z⟫_ℝ) hp
        _ = r * ⟪x j i - (q j i : FaceOneBody),Complex.I • Z⟫_ℝ :=
          real_inner_smul_left (x j i - (q j i : FaceOneBody)) (Complex.I • Z) r
        _ = 0 := mul_eq_zero_of_right _ hOrth
    have hPair : ⟪faceOneBodyOfAmp (g j i) (hg j i),Complex.I • Z⟫_ℂ =
        Complex.I * pairAmp (g j i) z :=
      (inner_smul_right (𝕜 := ℂ) _ Z _).trans
        (congrArg (Complex.I * ·) (faceOneBodyOfAmp_inner _ _ (hg j i) hz))
    have hIm : (pairAmp (g j i) z).im = 0 := by
      change (⟪faceOneBodyOfAmp (g j i) (hg j i), Complex.I • Z⟫_ℂ).re = 0 at hOrth'
      rw [hPair, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_eq_zero] at hOrth'
      exact hOrth'
    have hc := pair_conj (g j i) z
    apply Complex.ext
    · simpa only [Complex.conj_re] using congrArg Complex.re hc
    · simpa only [Complex.conj_im, hIm, neg_zero] using congrArg Complex.im hc
  · intro j
    let A : N →L[ℝ] FaceOneBody := (U.starProjection.restrictScalars ℝ).comp C
    have hOn : Orthonormal ℝ (x j) := orthonormal_iff_ite.mpr fun i k => by
      rw [real_inner_eq_re_inner ℂ, RCLike.re_to_complex, faceOneBodyOfAmp_inner,
        show a j i = faceOrdinarySwapPhase j • u i from rfl,
        show a j k = faceOrdinarySwapPhase j • u k from rfl, pair_smul_left, pair_smul_right, hOrtho]
      by_cases he : i = k
      · subst k
        have hp : conj (faceOrdinarySwapPhase j) * faceOrdinarySwapPhase j = 1 := by
          cases j <;> simp [faceOrdinarySwapPhase, ← pow_two, Complex.I_sq]
        simp only [ite_true, mul_one, hp, Complex.one_re]
      · have hv : (i : ι) ≠ (k : ι) := fun h => he (Subtype.ext h)
        simp [he, hv]
    have hT (i : s) (v : N) :
        ⟪x j i,A v⟫_ℝ = (1 + (Real.sqrt (w i))⁻¹) * ⟪q j i,v⟫_ℝ := by
      have hP : ⟪x j i,A v⟫_ℂ = ⟪x j i,C v⟫_ℂ :=
        U.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨x j i, hxU j i⟩ _
      have hQ : ⟪q j i,v⟫_ℝ = ⟪x j i,(v : FaceOneBody)⟫_ℝ :=
        N.inner_orthogonalProjectionOnto_eq_of_mem_right v (x j i)
      have hPair (y : FaceOneBody) : ⟪x j i,y⟫_ℂ = pairAmp (a j i) (frameRep y) := by
        rw [faceOneBody_pair]
        exact realFrame_pair_congr (faceOneBodyOfAmp_rep _ (ha j i)) EventuallyEq.rfl
      have hWeighted := faceOneBody_pair_weight_rep ω (w i) (f := a j i)
        (x := (v : FaceOneBody)) (y := C v) (haLow j i) (hC v)
      rw [hQ]
      change (⟪x j i,A v⟫_ℂ).re =
        (1 + (Real.sqrt (w i))⁻¹) * (⟪x j i,(v : FaceOneBody)⟫_ℂ).re
      rw [hP, hPair (C v), hPair (v : FaceOneBody), hWeighted]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hRows : (∑ i, (1 + (Real.sqrt (w i))⁻¹)^2 * ‖C (q j i)‖^2) ≤ (‖C‖ * ε)^2 := by
      exact @faceCubicGreen_rows FaceOneBody (↥N) FaceOneBody
        inferInstance InnerProductSpace.complexToReal inferInstance
        inferInstance (faceOneBodySubmoduleInner N) inferInstance
        inferInstance InnerProductSpace.complexToReal s κ inferInstance A C b (x j)
          hOn w (q j) ε hT hs hSmall
    have hNorm (i : s) : normAmp (weightAmp W (g j i - f j i)) = r * ‖C (q j i)‖ := by
      have he : g j i - f j i = -((r : ℂ) • qA j i) := by dsimp only [g]; abel
      rw [he]
      have hw : weightAmp W (-((r : ℂ) • qA j i)) = -((r : ℂ) • weightAmp W (qA j i)) := by
        funext k l
        change (W k : ℂ) * (-((r : ℂ) * qA j i k l)) = -((r : ℂ) * ((W k : ℂ) * qA j i k l))
        ring
      rw [hw, ← ampLp_norm (amplitude_neg (amplitude_smul _ (hqW j i))), ampLp_neg (amplitude_smul (r : ℂ) (hqW j i)),
        norm_neg, ampLp_smul _ (hqW j i), norm_smul]
      rw [← ampLp_congr (faceOneBodyBand_valid (C (q j i))) (hqW j i) (hC (q j i)),
        ampLp_faceOneBodyBand_rep, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rfl
    change (∑ i, (1 + (Real.sqrt (w i))⁻¹)^2 * normAmp (weightAmp W (g j i - f j i))^2) ≤ _
    simp_rw [hNorm, mul_pow]
    calc
      _ = r^2 * ∑ i, (1 + (Real.sqrt (w i))⁻¹)^2 * ‖C (q j i)‖^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ r^2 * (‖C‖ * ε)^2 := mul_le_mul_of_nonneg_left hRows (sq_nonneg _)
      _ = _ := by simp only [r, mul_pow]; ring

set_option maxHeartbeats 700000 in
/-- The localized amplitude estimate constructs the bounded realization of
the pointwise real weight on the physical one-body carrier. -/
theorem faceOneBody_realWeight_exists (N : Submodule ℝ FaceOneBody)
    (W : Space3 → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : N, Amplitude (weightAmp W (frameRep (v : FaceOneBody))) ∧
      normAmp (weightAmp W (frameRep (v : FaceOneBody))) ≤ K * ‖v‖) :
    ∃ C : N →L[ℝ] FaceOneBody, ‖C‖ ≤ K ∧
      ∀ v : N, frameRep (C v : FaceOneBody) =ᵐ[volume] weightAmp W (frameRep (v : FaceOneBody)) := by
  let f (v : N) := weightAmp W (frameRep (v : FaceOneBody))
  let C (v : N) := faceOneBodyOfAmp (f v) (h v).1
  have hAdd (v z : N) : C (v + z) = C v + C z := by
    apply Subtype.ext
    change ampLp (f (v + z)) = ampLp (f v) + ampLp (f z)
    rw [← ampLp_add (h v).1 (h z).1]
    apply ampLp_congr (h (v + z)).1 (amplitude_add (h v).1 (h z).1)
    filter_upwards [frameRep_add (v : FaceOneBody) (z : FaceOneBody)] with k hk
    change (W k : ℂ) • frameRep ((v : FaceOneBody).val + (z : FaceOneBody).val) k = _
    rw [hk]
    exact smul_add _ _ _
  have hScale (r : ℝ) (v : N) : C (r • v) = r • C v := by
    apply Subtype.ext
    change ampLp (f (r • v)) = (r : ℂ) • ampLp (f v)
    rw [← ampLp_smul _ (h v).1]
    apply ampLp_congr (h (r • v)).1 (amplitude_smul _ (h v).1)
    filter_upwards [frameRep_smul (r : ℂ) (v : FaceOneBody)] with k hk
    change (W k : ℂ) • frameRep ((r : ℂ) • (v : FaceOneBody).val) k = _
    rw [hk]
    change (W k : ℂ) • ((r : ℂ) • frameRep (v : FaceOneBody) k) =
      (r : ℂ) • ((W k : ℂ) • frameRep (v : FaceOneBody) k)
    exact smul_comm _ _ _
  let L : N →ₗ[ℝ] FaceOneBody := ⟨⟨C, hAdd⟩, hScale⟩
  have hBound (v : N) : ‖L v‖ ≤ K * ‖v‖ := by
    change ‖ampLp (f v)‖ ≤ K * ‖v‖
    rw [ampLp_norm (h v).1]
    exact (h v).2
  let M := @LinearMap.mkContinuous ℝ ℝ (↥N) FaceOneBody _ _ _ _ _ _ (RingHom.id ℝ) L K hBound
  refine ⟨M, ?_, ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound M hK (fun v => hBound v)
  · intro v
    change frameRep (C v : RealFrameAmbient) =ᵐ[volume] f v
    exact faceOneBodyOfAmp_rep (f v) (h v).1

end QG.Scalar.Laboratory
