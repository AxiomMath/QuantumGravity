import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateRetainedCollarPairs

/-! Compact Cauchy pairs and their exact mixed-Gram correction on the same
retained collar. The outer cutoff leaves a positive margin beyond the lift. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Boson.Labels QG.Canonical.InstalledSupply
open scoped Classical ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding (collarBump scaledCollarCutoff)
open QG.Scalar.Binding.PressureFillingCauchyInverse (cutSlice)
open QG.Scalar.Binding.PressureFillingOneParticle (physicalAmp_pair)
open QG.Scalar.Binding.PressureFillingGateCovariance (componentRealMate)
open QG.Scalar.Binding.PressureFillingRetainedRange (retained)
open QG.Scalar.Binding.PressureFillingSmoothCollarMomentum (gatedCollarMomentum)
open QG.Scalar.Binding.PressureFillingWeylHilbert (fillingOperators_exists)

/-- Norm error measured with the specified multiplier in the original
complex one-particle space, with validity of the weighted difference. -/
def oneDateCollarError (w : Space3 → ℝ) (f g : Amp) (e : ℝ) : Prop :=
  Amplitude (weightAmp w (f - g)) ∧ ‖ampLp (weightAmp w (f - g))‖ ≤ e

private theorem oneDate_canonicalPhase_mate {f : Amp} (hf : realMate f = f) :
    realMate ((-(Complex.I / 2)) • f) = -((-(Complex.I / 2)) • f) := by
  rw [mate_smul_apply, hf, ← neg_smul]
  congr 1
  rw [map_neg, map_div₀, Complex.conj_I, map_ofNat, neg_div, neg_neg]

private theorem oneDate_canonicalPhase_norm : ‖(-(Complex.I / 2))‖ = 1 / 2 := by
  rw [norm_neg, norm_div, Complex.norm_I]
  norm_num

private theorem oneDate_zeroWeight (f : Amp) :
    weightAmp (fun k => Real.sqrt (‖k‖ ^ (0 : ℕ))) f = f := by
  funext k i
  simp [weightAmp]

/-- On a single retained list, one cut label per quadrature works at all
ordinary and inverse-energy weights. The constants are fixed at each gate
and for each pair of spatial collars. -/
theorem oneDate_retainedCollar_compact_pairs {l u R ρ T : ℝ}
    (hl : 0 < l) (hu : 0 ≤ u) (hR : 0 < R) (hρ : 0 < ρ) (hT : R + ρ < T) :
    ∃ (Cm : ℕ → ℕ → ℝ) (Ci : ℕ → ℝ), (∀ m N, 0 ≤ Cm m N) ∧ (∀ N, 0 ≤ Ci N) ∧
    ∀ {b K r ℓ ℏ : ℝ} (G : OneDateMarkedCollarProjection b K l u r R)
      (_hK : 1 ≤ K) (_hℓ : 0 < ℓ) (_hℏ : 0 < ℏ)
      {ι : Type} [Fintype ι] (v : ι → retained G.basis G.keep)
      (_hO : Orthonormal ℂ v) (_hMate : ∀ i, componentRealMate (v i) = v i),
      let f := fun i => gatedCollarMomentum (l/2) (2*u) (l^2/2) K ℓ (G.lift (v i))
      ∃ z w : ι → Label,
        (∀ i, (z i).1 = 0 ∧ (w i).2 = 0) ∧
        (∀ i, pairSupport (Metric.closedBall 0 (ℓ*T)) (z i) ∧
          pairSupport (Metric.closedBall 0 (ℓ*T)) (w i)) ∧
        (∀ i, Amplitude (f i) ∧ ‖ampLp (f i)‖ = 1) ∧
        (∀ i m N, let B := Real.sqrt ((K / ℓ) ^ m) * (Cm m N * (K ^ N)⁻¹)
          let g := fun k : Space3 => Real.sqrt (‖k‖ ^ m)
          oneDateCollarError g (amplitude ℏ (z i)) ((-(Complex.I / 2)) • f i) B ∧
          oneDateCollarError g (amplitude ℏ (w i)) (f i) (2*B)) ∧
        (∀ i N, let B := Real.sqrt (ℓ / K) * (Ci N * (K ^ N)⁻¹)
          let g := fun k : Space3 => Real.sqrt (‖k‖⁻¹)
          oneDateCollarError g (amplitude ℏ (z i)) ((-(Complex.I / 2)) • f i) B ∧
          oneDateCollarError g (amplitude ℏ (w i)) (f i) (2*B)) ∧
        (∀ N, let E := Cm 0 N * (K ^ N)⁻¹
          ‖workingGram (fun i => amplitude ℏ (z i)) (fun i => amplitude ℏ (w i)) - 1‖ ≤
            (Fintype.card ι : ℝ)^2 * (2*E * (1 + 2*E) + 2*E)) := by
  have hα : 0 < l/2 := by positivity
  have hβ : 0 ≤ 2*u := by positivity
  have hd : 0 < l^2/2 := by positivity
  obtain ⟨Cm, Ci, hCm, hCi, hCut⟩ :=
    oneDate_compactCollar_simultaneous_errors hα hβ hd hρ (add_pos hR hρ) hT
  refine ⟨Cm, Ci, hCm, hCi, ?_⟩
  intro b K r ℓ ℏ G hK hℓ hℏ ι _ v hO hMate f
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨W⟩ := fillingOperators_exists (b := R) (δ := 1) (α := 1) (β := 2) (ε := 1)
    hR.le (by norm_num) (by norm_num) (by norm_num) hα hβ hd hK₀
  have hSupp (i : ι) (j : Component) : ∀ᵐ x ∂volume, ¬ ‖x‖ < R → G.lift (v i) j x = 0 := by
    simpa only [Metric.mem_ball, dist_zero_right] using G.lift_support (v i) j
  have hLift (i : ι) : ‖G.lift (v i)‖ ≤ 2 := by
    exact (G.lift.le_opNorm _).trans
      (by rw [hO.norm_eq_one i, mul_one]; exact G.lift_norm)
  let c := -(Complex.I / 2)
  choose q p Q P hOddRead hOddAmp hOddSupp hOddM hOddI using fun i =>
    hCut K ℓ hK hℓ W (G.lift (v i)) (hSupp i) ℏ hℏ c
  choose a s A S hEvenRead hEvenAmp hEvenSupp hEvenM hEvenI using fun i =>
    hCut K ℓ hK hℓ W (G.lift (v i)) (hSupp i) ℏ hℏ 1
  let χ := scaledCollarCutoff hℓ (collarBump (add_pos hR hρ) hT)
  let z : ι → Label := fun i => (cutSlice χ (q i) (Q i), cutSlice χ (p i) (P i))
  let w : ι → Label := fun i => (cutSlice χ (a i) (A i), cutSlice χ (s i) (S i))
  have hReality (i : ι) : realMate (f i) = f i :=
    oneDate_retainedCollar_momentum_mate G hK₀ hℓ hl hu (v i) (hMate i)
  have hSlot (i : ι) : (z i).1 = 0 ∧ (w i).2 = 0 := by
    obtain ⟨hq,hQ⟩ := oneDate_collarCauchy_odd (hOddRead i) (oneDate_canonicalPhase_mate (hReality i))
    have hRead : QG.Scalar.Binding.CollarCauchyRead ℏ (f i) (a i) (s i) (A i) (S i) := by
      simpa only [one_smul] using hEvenRead i
    obtain ⟨hs,hS⟩ := oneDate_collarCauchy_even hRead (hReality i)
    constructor
    · change cutSlice χ (q i) (Q i) = 0
      rw [hq,hQ,oneDate_cutSlice_zero]
    · change cutSlice χ (s i) (S i) = 0
      rw [hs,hS,oneDate_cutSlice_zero]
  have hfValid (i : ι) : Amplitude (f i) := by
    have h := amplitude_valid hℏ (QG.Scalar.Binding.PressureFillingCauchyInverse.sliceOfPotentials (a i) (A i),
      QG.Scalar.Binding.PressureFillingCauchyInverse.sliceOfPotentials (s i) (S i))
    rw [hEvenAmp i, one_smul] at h
    exact h
  have hfNorm (i : ι) : ‖ampLp (f i)‖ = 1 := by
    rw [ampLp_norm (hfValid i), normAmp,
      realFrame_pair_congr (oneDate_retainedCollar_momentum_ae G hK₀ hℓ hl hu (v i))
        (oneDate_retainedCollar_momentum_ae G hK₀ hℓ hl hu (v i)),
      physicalAmp_pair hℓ, inner_self_eq_norm_sq_to_K]
    have hn : ‖(v i : QG.Scalar.Binding.PressureFillingTensorRead.positionHilbert.E)‖ = 1 := hO.norm_eq_one i
    rw [hn]
    norm_num
  have hOddSize (i : ι) : ‖c‖ * ‖G.lift (v i)‖ ≤ 1 := by
    rw [show ‖c‖ = 1/2 from oneDate_canonicalPhase_norm]
    linarith [hLift i]
  have hEvenSize (i : ι) : ‖(1 : ℂ)‖ * ‖G.lift (v i)‖ ≤ 2 := by
    simpa using hLift i
  have hCompare (D F : ℝ) (hD : 0 ≤ D) (hF : 0 ≤ F) (i : ι) {wgt : Space3 → ℝ} :
      (∀ {x y : Amp}, oneDateCollarError wgt x y (D * (F * (‖c‖ * ‖G.lift (v i)‖))) →
        oneDateCollarError wgt x y (D * F)) ∧
      (∀ {x y : Amp}, oneDateCollarError wgt x y (D * (F * (‖(1 : ℂ)‖ * ‖G.lift (v i)‖))) →
        oneDateCollarError wgt x y (2 * (D * F))) := by
    constructor
    · intro x y h
      exact ⟨h.1, h.2.trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hOddSize i) hF) hD)⟩
    · intro x y h
      refine ⟨h.1,h.2.trans ?_⟩
      calc
        _ ≤ D * (F * 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hEvenSize i) hF) hD
        _ = _ := by ring
  have hMom (i : ι) (m N : ℕ) :
      let B := Real.sqrt ((K / ℓ) ^ m) * (Cm m N * (K ^ N)⁻¹)
      let g := fun k : Space3 => Real.sqrt (‖k‖ ^ m)
      oneDateCollarError g (amplitude ℏ (z i)) (c • f i) B ∧
        oneDateCollarError g (amplitude ℏ (w i)) (f i) (2*B) := by
    obtain ⟨hOdd,hEven⟩ := hCompare (Real.sqrt ((K/ℓ)^m)) (Cm m N * (K^N)⁻¹)
      (Real.sqrt_nonneg _) (mul_nonneg (hCm m N) (by positivity)) i (wgt := fun k => Real.sqrt (‖k‖ ^ m))
    exact ⟨hOdd (hOddM i m N), hEven (by simpa only [oneDateCollarError, one_smul] using hEvenM i m N)⟩
  refine ⟨z,w,hSlot,fun i => ⟨hOddSupp i,hEvenSupp i⟩,fun i => ⟨hfValid i,hfNorm i⟩,hMom,?_,?_⟩
  · intro i N
    obtain ⟨hOdd,hEven⟩ := hCompare (Real.sqrt (ℓ/K)) (Ci N * (K^N)⁻¹)
      (Real.sqrt_nonneg _) (mul_nonneg (hCi N) (by positivity)) i (wgt := fun k => Real.sqrt (‖k‖⁻¹))
    exact ⟨hOdd (hOddI i N), hEven (by simpa only [oneDateCollarError, one_smul] using hEvenI i N)⟩
  · intro N E
    have hE : 0 ≤ E := mul_nonneg (hCm 0 N) (by positivity)
    apply oneDate_compactGram_bound_of_pair_columns _ _ (fun i => c • f i) f
      (fun i => amplitude_valid hℏ _) (fun i => amplitude_valid hℏ _)
      (fun i => amplitude_smul _ (hfValid i)) hfValid
      (oneDate_retainedCollar_canonicalGram G hK₀ hℓ hl hu v hO)
      (fun i => by rw [ampLp_smul _ (hfValid i), norm_smul, hfNorm i, mul_one]; exact oneDate_canonicalPhase_norm.le)
      (fun i => (hfNorm i).le) hE (by positivity)
    · intro i
      have h := (hMom i 0 N).1.2
      rw [oneDate_zeroWeight] at h
      simpa only [pow_zero, Real.sqrt_one, one_mul] using h
    · intro i
      have h := (hMom i 0 N).2.2
      rw [oneDate_zeroWeight] at h
      simpa only [pow_zero, Real.sqrt_one, one_mul] using h

end QG.Scalar.Laboratory
