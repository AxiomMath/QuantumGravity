import QG.Scalar.Fields.Reconstruction.WaveGalerkin
import QG.Scalar.Fields.Reconstruction.WaveEnergyEstimate

/-! The radius-independent spatial energy estimate for the Fourier cuts. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Fields

open ScalarModel

private abbrev WaveRealL2 := Lp ℝ 2 (volume : Measure Space3)

private def waveRealPart : WaveFourierL2 →L[ℝ] WaveRealL2 :=
  Complex.reCLM.compLpL 2 volume

private def waveImagPart : WaveFourierL2 →L[ℝ] WaveRealL2 :=
  Complex.imCLM.compLpL 2 volume

private theorem wave_re_inner (u v : WaveFourierL2) :
    (⟪u,v⟫_ℂ).re =
      ⟪waveRealPart u,waveRealPart v⟫_ℝ + ⟪waveImagPart u,waveImagPart v⟫_ℝ := by
  have hr (q : WaveFourierL2) : ⇑(waveRealPart q) =ᵐ[volume] fun x => (q x).re :=
    Complex.reCLM.coeFn_compLpL q
  have hi (q : WaveFourierL2) : ⇑(waveImagPart q) =ᵐ[volume] fun x => (q x).im :=
    Complex.imCLM.coeFn_compLpL q
  simp only [L2.inner_def, Real.inner_apply]
  have he := Complex.reCLM.integral_comp_comm (L2.integrable_inner u v)
  change (∫ x, (⟪u x,v x⟫_ℂ).re) = (∫ x, ⟪u x,v x⟫_ℂ).re at he
  rw [← he]
  have hre : Integrable (fun x => waveRealPart u x * waveRealPart v x) :=
    (Lp.memLp (waveRealPart u)).integrable_mul (Lp.memLp (waveRealPart v))
  have him : Integrable (fun x => waveImagPart u x * waveImagPart v x) :=
    (Lp.memLp (waveImagPart u)).integrable_mul (Lp.memLp (waveImagPart v))
  rw [← integral_add hre him]
  apply integral_congr_ae
  filter_upwards [hr u, hr v, hi u, hi v] with x hu hv hU hV
  change (⟪u x,v x⟫_ℂ).re =
    waveRealPart u x * waveRealPart v x + waveImagPart u x * waveImagPart v x
  simp only [hu,hv,hU,hV,RCLike.inner_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private theorem wave_norm_sq (u : WaveFourierL2) :
    ‖u‖ ^ 2 = ‖waveRealPart u‖ ^ 2 + ‖waveImagPart u‖ ^ 2 := by
  have h := wave_re_inner u u
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  simpa [pow_two, Complex.mul_re] using h

private theorem wave_cut_core_ae {ι : Type*} [Fintype ι]
    (n : ℕ) (A : Axis → Space3 → Matrix ι ι ℝ) (a : Axis → ι → ι → WaveCoefficient)
    (ha : ∀ k i j, ⇑(a k i j) =ᵐ[volume] fun x => (A k x i j : ℂ))
    (u : ι → WaveFourierL2) (i : ι) :
    ⇑(waveCutCore n a 0 u i) =ᵐ[volume] fun x =>
      ∑ k, ∑ j, (A k x i j : ℂ) * fderiv ℝ (waveCutRepresentative n (u j)) x
        (axis k) := by
  classical
  simp only [waveCutCore_apply, Pi.zero_apply, map_zero, zero_apply,
    Finset.sum_const_zero, add_zero]
  have hinner (k : Axis) : ⇑(∑ j, waveCoefficientMul (a k i j)
      (spatialWaveCutDerivative n k (u j))) =ᵐ[volume]
      fun x => ∑ j, (A k x i j : ℂ) * fderiv ℝ (waveCutRepresentative n (u j)) x
        (axis k) := by
    have ht (j : ι) : ⇑(waveCoefficientMul (a k i j) (spatialWaveCutDerivative n k (u j)))
         =ᵐ[volume] fun x => (A k x i j : ℂ) *
          fderiv ℝ (waveCutRepresentative n (u j)) x (axis k) := by
      filter_upwards [waveCoefficientMul_ae (a k i j) (spatialWaveCutDerivative n k (u j)),
        ha k i j, waveCut_L2_derivative_ae n k (u j)] with x h₁ h₂ h₃
      rw [h₁,h₂,h₃]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j : ι => waveCoefficientMul (a k i j)
      (spatialWaveCutDerivative n k (u j))), ae_all_iff.2 ht] with x h₁ h₂
    rw [h₁]
    exact Finset.sum_congr rfl fun j _ => h₂ j
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k : Axis => ∑ j, waveCoefficientMul (a k i j)
    (spatialWaveCutDerivative n k (u j))), ae_all_iff.2 hinner] with x h₁ h₂
  rw [h₁]
  exact Finset.sum_congr rfl fun k _ => h₂ k

private theorem wave_real_principal_rate {ι : Type*} [Fintype ι]
    (n : ℕ) (A : Axis → Space3 → Matrix ι ι ℝ) (a : Axis → ι → ι → WaveCoefficient)
    (ha : ∀ k i j, ⇑(a k i j) =ᵐ[volume] fun x => (A k x i j : ℂ))
    (u F : ι → WaveFourierL2) (T : ℂ →L[ℝ] ℝ) {M N : ℝ}
    (hN : 0 ≤ N) (hfix : waveProject n u = u)
    (hA : ∀ k i j, ContDiff ℝ 1 (fun x => A k x i j))
    (hs : ∀ k x, (A k x).IsSymm)
    (hM : ∀ k i j x, ‖A k x i j‖ ≤ M)
    (hD : ∀ k i j x, ‖partialD (fun y => A k y i j) k x‖ ≤ N) :
    2 * (∑ i, ⟪T.compLpL 2 volume (u i),
       T.compLpL 2 volume (waveCutCore n a 0 u i + F i)⟫_ℝ) ≤
      (1 + 3 * (N * (Fintype.card ι : ℝ) ^ 2)) *
        (∑ i, ‖T.compLpL 2 volume (u i)‖ ^ 2) +
        ∑ i, ‖T.compLpL 2 volume (F i)‖ ^ 2 := by
  let Q := T.compLpL 2 (volume : Measure Space3)
  let w (i : ι) (x : Space3) := T (waveCutRepresentative n (u i) x)
  let v (i : ι) := Q (waveCutCore n a 0 u i + F i)
  let U (t : ℝ) (i : ι) := Q (u i) + t • v i
  have hrepr (i : ι) : ⇑(Q (u i)) =ᵐ[volume] w i := by
    have hi : spatialWaveCutoff n (u i) = u i := congrFun hfix i
    have hw := waveCutRepresentative_ae n (u i)
    rw [hi] at hw
    filter_upwards [T.coeFn_compLpL (u i), hw] with x hx hwx
    change _ = T (waveCutRepresentative n (u i) x)
    rw [hx,hwx]
  have hu (i : ι) : ContDiff ℝ 1 (w i) :=
    T.contDiff.comp ((waveCutRepresentative_smooth n (u i)).of_le (by simp))
  have hDpart (i : ι) (k : Axis) (x : Space3) :
      partialD (w i) k x = T (fderiv ℝ (waveCutRepresentative n (u i)) x
        (axis k)) := by
    have h := ((waveCutRepresentative_smooth n (u i)).differentiable (by simp) x).hasFDerivAt
    have hchain := (T.hasFDerivAt.comp x h).fderiv
    change fderiv ℝ (⇑T ∘ waveCutRepresentative n (u i)) x _ = _
    rw [hchain]
    rfl
  have hdu (i : ι) (k : Axis) : MemLp (partialD (w i) k) 2 volume := by
    apply (memLp_congr_ae (f := ⇑(Q (spatialWaveCutDerivative n k (u i)))) ?_).mp
      (Lp.memLp (Q (spatialWaveCutDerivative n k (u i))))
    filter_upwards [T.coeFn_compLpL (spatialWaveCutDerivative n k (u i)),
      waveCut_L2_derivative_ae n k (u i)] with x hx hx'
    rw [hDpart, hx, hx']
  have heq (i : ι) : ⇑(v i) =ᵐ[volume] fun x =>
      Q (F i) x + ∑ k, ∑ j, A k x i j * partialD (w j) k x := by
    filter_upwards [T.coeFn_compLpL (waveCutCore n a 0 u i + F i),
      Lp.coeFn_add (waveCutCore n a 0 u i) (F i), wave_cut_core_ae n A a ha u i,
      T.coeFn_compLpL (F i)] with x hv hadd hcore hf
    change Q (waveCutCore n a 0 u i + F i) x = _
    rw [hv, hadd]
    change T (waveCutCore n a 0 u i x + F i x) = _
    rw [hcore, hf, map_add, add_comm]
    simp only [hDpart, map_sum, ← Complex.real_smul, map_smul, smul_eq_mul]
  have hder (i : ι) : HasDerivAt (fun s => U s i) (v i) 0 := by
    simpa [U] using (hasDerivAt_id (0 : ℝ)).smul_const (v i) |>.const_add (Q (u i))
  have hzero (i : ι) : U 0 i = Q (u i) := by simp [U]
  have h₁ := symmetricWave_energy_derivative A w U v (fun i => Q (F i)) 0 M N hder
    (fun i => hzero i ▸ hrepr i) heq hs hA hu hdu hM hD
  have h₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hder i).norm_sq
  have hvalue := h₂.unique h₁
  simp only [hzero] at hvalue
  rw [← Finset.mul_sum] at hvalue
  rw [hvalue]
  exact symmetricWave_rate_upper A w (fun i => Q (u i)) (fun i => Q (F i))
    hN hA hD hrepr

/-- A compressed solution has a radius-independent energy bound.
The additional term is the unprojected inhomogeneity, which can include
the order-zero part and the commutators of differentiated equations. -/
theorem waveCut_energy_upper {ι : Type*} [Fintype ι]
    (n : ℕ) (A : Axis → Space3 → Matrix ι ι ℝ) (a : Axis → ι → ι → WaveCoefficient)
    (ha : ∀ k i j, ⇑(a k i j) =ᵐ[volume] fun x => (A k x i j : ℂ))
    (U : ℝ → ι → WaveFourierL2) (F : ι → WaveFourierL2) (t : ℝ) {M N : ℝ}
    (hN : 0 ≤ N) (hfix : waveProject n (U t) = U t)
    (hA : ∀ k i j, ContDiff ℝ 1 (fun x => A k x i j))
    (hs : ∀ k x, (A k x).IsSymm)
    (hM : ∀ k i j x, ‖A k x i j‖ ≤ M)
    (hD : ∀ k i j x, ‖partialD (fun y => A k y i j) k x‖ ≤ N)
    (hder : HasDerivAt U (waveProject n (waveCutCore n a 0 (U t) + F)) t) :
    ∃ r, HasDerivAt (fun s => ∑ i, ‖U s i‖ ^ 2) r t ∧
      r ≤ (1 + 3 * (N * (Fintype.card ι : ℝ) ^ 2)) * (∑ i, ‖U t i‖ ^ 2) +
        ∑ i, ‖F i‖ ^ 2 := by
  let v := waveCutCore n a 0 (U t) + F
  have hp (i : ι) : HasDerivAt (fun s => U s i) (spatialWaveCutoff n (v i)) t := by
    let P := (ContinuousLinearMap.proj i : (ι → WaveFourierL2) →L[ℂ] _).restrictScalars ℝ
    exact P.hasFDerivAt.comp_hasDerivAt t hder
  have hre := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (waveRealPart.hasFDerivAt.comp_hasDerivAt t (hp i)).norm_sq
  have him := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (waveImagPart.hasFDerivAt.comp_hasDerivAt t (hp i)).norm_sq
  have h := hre.add him
  have he : (fun s => ∑ i, ‖U s i‖ ^ 2) =
      fun s => (∑ i, ‖waveRealPart (U s i)‖ ^ 2) + ∑ i, ‖waveImagPart (U s i)‖ ^ 2 := by
    funext s
    simp only [wave_norm_sq, Finset.sum_add_distrib]
  rw [he]
  refine ⟨_, h, ?_⟩
  have hd (i : ι) :
      ⟪waveRealPart (U t i), waveRealPart (spatialWaveCutoff n (v i))⟫_ℝ +
      ⟪waveImagPart (U t i), waveImagPart (spatialWaveCutoff n (v i))⟫_ℝ =
      ⟪waveRealPart (U t i), waveRealPart (v i)⟫_ℝ +
      ⟪waveImagPart (U t i), waveImagPart (v i)⟫_ℝ := by
    have hf : spatialWaveCutoff n (U t i) = U t i := congrFun hfix i
    rw [← wave_re_inner, ← spatialWaveCutoff_inner, hf, wave_re_inner]
  have hr := wave_real_principal_rate n A a ha (U t) F Complex.reCLM hN hfix hA hs hM hD
  have hi := wave_real_principal_rate n A a ha (U t) F Complex.imCLM hN hfix hA hs hM hD
  change ((∑ i, 2 * ⟪waveRealPart (U t i), waveRealPart (spatialWaveCutoff n (v i))⟫_ℝ) +
      ∑ i, 2 * ⟪waveImagPart (U t i), waveImagPart (spatialWaveCutoff n (v i))⟫_ℝ) ≤ _
  simp only [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib, hd]
  simp only [Finset.sum_add_distrib, wave_norm_sq, mul_add, waveRealPart, waveImagPart, v, Pi.add_apply]
  linarith only [hr, hi]

end QG.Scalar.Fields
