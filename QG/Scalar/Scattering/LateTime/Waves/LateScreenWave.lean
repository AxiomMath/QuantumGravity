import QG.Scalar.Scattering.LateTime.Waves.LateWave
import QG.Scalar.Scattering.LateTime.Waves.LateHardSymmetrize
import QG.Scalar.Scattering.Shifts.HardShiftSymmetricPairing
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen
import QG.Boson.TensorTests

/-! Screened symmetric representatives of scalar Cartesian slot images. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests
open private late_shellPerm from QG.Scalar.Scattering.LateTime.Waves.LateHardSymmetrize
open private screenCoordinate_norm_le from QG.Scalar.Geometry.Radial.Mesh.RadialMeshWeightedScreen

private theorem lateScreenWave_average_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (g : Equiv.Perm (Fin n) → E) {B : ℝ} (hb : ∀ σ, ‖g σ‖ ≤ B) :
    ‖(n.factorial : ℂ)⁻¹ • ∑ σ, g σ‖ ≤ B := by
  rw [norm_smul]
  calc
    _ ≤ ‖(n.factorial : ℂ)⁻¹‖ * ∑ _ : Equiv.Perm (Fin n), B :=
      mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => hb σ)) (norm_nonneg _)
    _ = B := by
      rw [norm_inv, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]

private theorem lateScreenWave_amplitude (a : Component) :
    Amplitude ((Metric.closedBall (0 : Space3) 1).indicator (screenCoordinate a)) := by
  let Q := Metric.closedBall (0 : Space3) 1
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  refine ⟨fun b => ?_, Eventually.of_forall fun k => ?_⟩
  · have hLp : MemLp (Q.indicator fun _ => (1 : ℝ)) 2 volume :=
      memLp_indicator_const _ hQ.nullMeasurableSet _ (Or.inr measure_closedBall_lt_top.ne)
    have hMeas : Measurable (Q.indicator (fun k => screenCoordinate a k b)) :=
      (measurable_screenCoordinate a b).indicator hQ
    have hMem := hLp.of_le hMeas.aestronglyMeasurable (Eventually.of_forall fun k => by
      by_cases hk : k ∈ Q
      · simpa only [indicator_of_mem hk, norm_one] using screenCoordinate_norm_le k a b
      · simp only [indicator_of_notMem hk, norm_zero, le_refl])
    have he : (fun k => Q.indicator (screenCoordinate a) k b) =
        Q.indicator (fun k => screenCoordinate a k b) := by
      funext k
      by_cases hk : k ∈ Q
      · simp only [indicator_of_mem hk]
      · simp only [indicator_of_notMem hk, Pi.zero_apply]
    change MemLp (fun k => Q.indicator (screenCoordinate a) k b) 2 volume
    rw [he]
    exact hMem
  · by_cases hk : k ∈ Q
    · rw [indicator_of_mem hk]
      exact screenCoordinate_screen a k
    · rw [indicator_of_notMem hk]
      exact screen_zero k

/-- A smooth scalar test supported away from zero legs has a symmetric
screened representative with the same coordinate pairing. Its uniform first
jet costs one inverse power of the smallest allowed leg norm. -/
theorem late_screen_wave (c : Constants) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {E δ D : ℝ}, δ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ∀ (a : Spins n) (f : Shell n → ℂ), ContDiff ℝ 1 f →
        (∀ k, f k ≠ 0 → ‖k‖ ≤ 1 ∧ (freeTotal c.hbar k).1 ≤ E ∧ ∀ i, δ ≤ ‖k i‖) →
        (∀ k, ‖f k‖ ≤ D ∧ ‖fderiv ℝ f k‖ ≤ D) →
        ∃ U : Sector n, SymmetricSector U ∧ LateWaveJet c U E 0 (C * D / δ) ∧
          ∀ V, SymmetricSector V → sectorInner V U = ∫ k, conj (V k a) * f k := by
  obtain ⟨B, hB, hScreenDeriv⟩ := QG.Scalar.Geometry.radialMeshScreen_weighted_fderiv_bound
  let C : ℝ := 1 + (n : ℝ) * B
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  intro E δ D hδ hD a f hf hSupport hBounds
  let Z := C * D / δ
  have hDZ : D ≤ Z := by
    apply (le_div_iff₀ hδ.1).mpr
    exact (mul_le_of_le_one_right hD hδ.2).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hD)
  let g (i : Spins n) (j : Fin n) (k : Shell n) := screenCoordinate (a j) (k j) (i j)
  let p (i : Spins n) (k : Shell n) := ∏ j, g i j k
  let W : Sector n := fun k i => f k * p i k
  have hProd (i : Spins n) (k : Shell n) (s : Finset (Fin n)) :
      ‖∏ j ∈ s, g i j k‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun j _ => screenCoordinate_norm_le (k j) (a j) (i j))
  have hWSize (k : Shell n) (i : Spins n) : ‖W k i‖ ≤ Z := by
    change ‖f k * p i k‖ ≤ Z
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hProd i k Finset.univ)).trans
      ((hBounds k).1.trans hDZ)
  have hWSmoothJet (k : Shell n) (i : Spins n) :
      ContDiffAt ℝ 1 (fun q => W q i) k ∧ ‖fderiv ℝ (fun q => W q i) k‖ ≤ Z := by
    by_cases hk : ∀ j, δ ≤ ‖k j‖
    · have hk₀ (j : Fin n) : k j ≠ 0 := norm_pos_iff.mp (hδ.1.trans_le (hk j))
      let proj (j : Fin n) : Shell n →L[ℝ] Space3 := ContinuousLinearMap.proj j
      have hSmooth (j : Fin n) : ContDiffAt ℝ 1 (g i j) k :=
        ((contDiffAt_screenCoordinate (a j) (i j) (hk₀ j)).of_le (by simp)).comp k
          (proj j).contDiff.contDiffAt
      have hpSmooth : ContDiffAt ℝ 1 (p i) k :=
        contDiffAt_prod fun j _ => hSmooth j
      refine ⟨hf.contDiffAt.mul hpSmooth, ?_⟩
      have hGrad (j : Fin n) : ‖fderiv ℝ (g i j) k‖ ≤ B / δ := by
        let F := fun q => screenCoordinate (a j) q (i j)
        have hF : DifferentiableAt ℝ F (k j) :=
          (contDiffAt_screenCoordinate (a j) (i j) (hk₀ j)).differentiableAt (by simp)
        have he := (hF.hasFDerivAt.comp k (proj j).hasFDerivAt).fderiv
        change fderiv ℝ (g i j) k = (fderiv ℝ F (k j)).comp (proj j) at he
        have hProj : ‖proj j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
          change ‖q j‖ ≤ 1 * ‖q‖
          simpa only [one_mul] using norm_le_pi_norm q j
        rw [he]
        refine ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hProj)).trans ?_
        apply (le_div_iff₀ hδ.1).mpr
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (hk j) (norm_nonneg _)).trans
          (hScreenDeriv (a j) (i j) (k j) (hk₀ j))
      have hpGrad : ‖fderiv ℝ (p i) k‖ ≤ (n : ℝ) * (B / δ) := by
        unfold p
        rw [fderiv_finsetProd (fun j _ => (hSmooth j).differentiableAt (by norm_num))]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _j : Fin n, B / δ := Finset.sum_le_sum fun j _ => by
            rw [norm_smul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (hProd i k (Finset.univ.erase j))).trans
              (hGrad j)
          _ = _ := by simp [nsmul_eq_mul]
      have hDδ : D ≤ D / δ := (le_div_iff₀ hδ.1).mpr (mul_le_of_le_one_right hD hδ.2)
      change ‖fderiv ℝ (fun q => f q * p i q) k‖ ≤ Z
      rw [fderiv_fun_mul (hf.differentiable (by norm_num) k)
        (hpSmooth.differentiableAt (by norm_num))]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      calc
        _ ≤ D * ((n : ℝ) * (B / δ)) + D :=
          add_le_add (mul_le_mul (hBounds k).1 hpGrad (norm_nonneg _) hD)
            ((mul_le_of_le_one_left (norm_nonneg _) (hProd i k Finset.univ)).trans (hBounds k).2)
        _ ≤ D * ((n : ℝ) * (B / δ)) + D / δ := add_le_add le_rfl hDδ
        _ = Z := by dsimp only [Z, C]; ring
    · obtain ⟨j, hj⟩ := not_forall.mp hk
      have hSmall : ‖k j‖ < δ := lt_of_not_ge hj
      have hZero : (fun q => W q i) =ᶠ[𝓝 k] fun _ => 0 := by
        filter_upwards [(continuous_apply j).norm.continuousAt.eventually_lt
          continuousAt_const hSmall] with q hq
        have hq0 : f q = 0 := by
          by_contra hne
          exact (not_lt_of_ge ((hSupport q hne).2.2 j)) hq
        simp only [W, hq0, zero_mul]
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hZero, ?_⟩
      rw [hZero.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hD.trans hDZ
  have hWSmooth (i : Spins n) : ContDiff ℝ 1 (fun k => W k i) :=
    contDiff_iff_contDiffAt.mpr fun k => (hWSmoothJet k i).1
  have hWMem (i : Spins n) : MemLp (fun k => W k i) 2 volume := by
    apply (hWSmooth i).continuous.memLp_of_hasCompactSupport
    refine (isCompact_closedBall (0 : Shell n) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (fun k hk => ?_) Metric.isClosed_closedBall)
    have hne : f k ≠ 0 := left_ne_zero_of_mul hk
    simpa only [Metric.mem_closedBall, dist_zero_right] using (hSupport k hne).1
  let χ (j : Fin n) : Amp := (Metric.closedBall (0 : Space3) 1).indicator (screenCoordinate (a j))
  have hWFactor (k : Shell n) (i : Spins n) : W k i = f k * productSector χ k i := by
    by_cases hk : f k = 0
    · simp only [W, hk, zero_mul]
    · have hχ (j : Fin n) : χ j (k j) = screenCoordinate (a j) (k j) :=
        indicator_of_mem (by
          simpa only [Metric.mem_closedBall, dist_zero_right] using
            (norm_le_pi_norm k j).trans (hSupport k hk).1) _
      simp only [W, p, g, productSector, hχ]
  have hWOrd : Ordered W := by
    refine ⟨hWMem, ?_⟩
    filter_upwards [product_screen (f := χ) (fun j => lateScreenWave_amplitude (a j))]
      with k hk i j
    have h := screen_smul (f k) (hk i j)
    change Screen (k j) (fun b => f k * productSector χ k (Function.update i j b)) at h
    simpa only [hWFactor] using h
  let U := symmetrize W
  let u (i : Spins n) (σ : Equiv.Perm (Fin n)) := (fun k => W k (i ∘ σ)) ∘ late_shellPerm σ
  have hAvg (i : Spins n) :
      (fun k => U k i) = (n.factorial : ℂ)⁻¹ • fun k => ∑ σ, u i σ k := by
    funext k
    exact div_eq_inv_mul _ _
  have hUSummand (i : Spins n) (σ : Equiv.Perm (Fin n)) : ContDiff ℝ 1 (u i σ) :=
    (hWSmooth (i ∘ σ)).comp (late_shellPerm σ).contDiff
  have hUSum (i : Spins n) : ContDiff ℝ 1 (fun k => ∑ σ, u i σ k) :=
    ContDiff.sum fun σ _ => hUSummand i σ
  refine ⟨U, ordered_symmetrize hWOrd, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hAvg i]
    exact (hUSum i).const_smul (n.factorial : ℂ)⁻¹
  · intro k hk
    obtain ⟨i, hi⟩ : ∃ i, U k i ≠ 0 := by
      by_contra! hn
      exact hk (funext hn)
    obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), W (k ∘ σ) (i ∘ σ) ≠ 0 := by
      by_contra! hn
      exact hi (by simp only [U, symmetrize, hn, Finset.sum_const_zero, zero_div])
    have h := hSupport _ (left_ne_zero_of_mul hσ)
    refine ⟨?_, ?_, fun _ _ _ => Real.sqrt_nonneg _⟩
    · rw [← (late_shellPerm σ).norm_map k]
      exact h.1
    · have he : (freeTotal c.hbar (k ∘ σ)).1 = (freeTotal c.hbar k).1 := by
        simp only [freeTotal_time, Function.comp_apply]
        exact Equiv.sum_comp σ (fun j => c.hbar * ‖k j‖)
      exact he ▸ h.2.1
  · intro k i
    rw [show U k i = ((fun k => U k i) k) from rfl, hAvg i]
    exact lateScreenWave_average_bound (fun σ => u i σ k)
      (fun σ => hWSize (k ∘ σ) (i ∘ σ))
  · intro k i
    rw [hAvg i, fderiv_const_smul ((hUSum i).differentiable (by norm_num) k),
      fderiv_fun_sum (fun σ _ => (hUSummand i σ).differentiable (by norm_num) k)]
    apply lateScreenWave_average_bound
    intro σ
    have hNorm : ‖fderiv ℝ (u i σ) k‖ = ‖fderiv ℝ (fun q => W q (i ∘ σ)) (k ∘ σ)‖ := by
      change ‖fderiv ℝ ((fun q => W q (i ∘ σ)) ∘ late_shellPerm σ) k‖ =
        ‖fderiv ℝ (fun q => W q (i ∘ σ)) (late_shellPerm σ k)‖
      simpa only [norm_iteratedFDeriv_one] using
        (late_shellPerm σ).norm_iteratedFDeriv_comp_right (fun q => W q (i ∘ σ)) k 1
    exact hNorm.le.trans (hWSmoothJet (k ∘ σ) (i ∘ σ)).2
  · intro V hV
    change sectorInner V (symmetrize W) = _
    rw [sectorInner_symmetrize_right hV hWMem, sectorInner]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.2 fun j : Fin n =>
      Measure.ae_eval_ne (fun _ => volume) j (0 : Space3), hV.2.2] with k hk hScreen
    have hCoordinate := congrArg (starRingEnd ℂ) (sum_coordinate_products k a (V k) hk hScreen)
    simp only [map_sum, map_mul, map_prod, starRingEnd_apply, star_star] at hCoordinate
    calc
      _ = (∑ i, p i k * conj (V k i)) * f k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [W]; ring
      _ = _ := by rw [show (∑ i, p i k * conj (V k i)) = conj (V k a) from hCoordinate]

end QG.Scalar.Scattering
