import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickPositionPolynomial

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff InnerProductSpace
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 900000

private abbrev wickSwap : Plane ≃ₗᵢ[ℝ] Plane := LinearIsometryEquiv.prodComm ℝ Space3 Space3

private theorem wick_position_swap (M : Plane → ℂ) (g : Space3 → ℂ) (s : ℝ) :
    whiteWickPlanePosition (whiteWickSumInput s (M ∘ wickSwap) g) =
      whiteWickPlanePosition (whiteWickSumInput s M g) ∘ wickSwap := by
  ext x
  simp only [whiteWickPlanePosition, Function.comp_apply]
  congr 1
  rw [← integral_prod_swap (μ := (volume : Measure Space3)) (ν := volume)
    (fun q : Plane => cis (⟪q.1,(wickSwap x).1⟫_ℝ + ⟪q.2,(wickSwap x).2⟫_ℝ) *
      whiteWickSumInput s M g q)]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  change cis (⟪q.1,x.1⟫_ℝ + ⟪q.2,x.2⟫_ℝ) *
      (M q.swap * ∫ z, cis (-⟪q.1+q.2,s • z⟫_ℝ) * g z) =
    cis (⟪q.2,x.2⟫_ℝ + ⟪q.1,x.1⟫_ℝ) *
      (M q.swap * ∫ z, cis (-⟪q.2+q.1,s • z⟫_ℝ) * g z)
  rw [add_comm ⟪q.2,x.2⟫_ℝ, add_comm q.2 q.1]

private theorem wick_position_opNorm_le {j : ℕ} (f : Plane [×j]→L[ℝ] ℂ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ v, (∀ i, ‖v i‖ ≤ 1) → ‖f v‖ ≤ B) : ‖f‖ ≤ B := by
  refine f.opNorm_le_bound hB fun v => ?_
  by_cases hz : ∃ i, v i = 0
  · obtain ⟨i, hi⟩ := hz
    have he : f v = 0 := f.toMultilinearMap.map_coord_zero i hi
    rw [he, norm_zero]
    positivity
  · push Not at hz
    let w := fun i => ‖v i‖⁻¹ • v i
    have hw (i : Fin j) : ‖w i‖ ≤ 1 := by
      rw [show ‖w i‖ = ‖‖v i‖⁻¹‖ * ‖v i‖ by exact norm_smul _ _,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz i))]
    have hv : (fun i => ‖v i‖ • w i) = v := by
      funext i
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hz i)), one_smul]
    have he := f.toMultilinearMap.map_smul_univ (fun i => ‖v i‖) w
    rw [hv] at he
    change f v = _ at he
    rw [he, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => norm_nonneg (v i)), mul_comm]
    exact mul_le_mul_of_nonneg_right (h w hw) (Finset.prod_nonneg fun i _ => norm_nonneg (v i))

/-- One exterior envelope on full two-position Cartesian derivatives. -/
private theorem wick_position_exterior_first {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ)
    (j n m : ℕ) {A : ℕ → ℝ} (hA : ∀ k, 0 ≤ A k) :
    ∃ C ≥ 0, ∀ {ℓ P V : ℝ} (hℓ : 0 < ℓ) (hP : 1 ≤ P) (hPℓ : P ≤ ℓ) (hV : 0 ≤ V)
      (M : Plane → ℂ) (hM : ContDiff ℝ ∞ M) (hSupp : tsupport M ⊆ Metric.closedBall 0 2)
      (hJets : ∀ k q, ‖iteratedFDeriv ℝ k M q‖ ≤ A k * V * P^k)
      {g : Space3 → ℂ} (hg : Integrable g) (_hgR : ∀ᵐ z ∂volume, R < ‖z‖ → g z = 0)
      (x : Plane) (_hx : ℓ*(R+ρ) ≤ ‖x.1‖),
        ‖iteratedFDeriv ℝ j (whiteWickPlanePosition (whiteWickSumInput (-ℓ) M g)) x‖ ≤
          C * (V * (P/ℓ)^n * (∫ z, ‖g z‖)) *
            (‖x.1‖/ℓ)^(-(n : ℝ)) * (max 1 (‖x.2‖/ℓ))^(-(m : ℝ)) := by
  obtain ⟨D, hD, hPoly⟩ := whiteWickPositionPolynomial_integral_le j hA
  let T := ∑ l ∈ Finset.range (m+1), D (n+l)
  let C := (2*Real.pi)^(-3 : ℝ) * T * ((ρ/(R+ρ))^n)⁻¹ * (1+R)^m
  have hRρ : 0 < R+ρ := by linarith
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => hD _
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun {ℓ P V} hℓ hP hPℓ hV M hM hSupp hJets {g} hg hgR x hx => ?_⟩
  have hMc : HasCompactSupport M := (isCompact_closedBall (0 : Plane) 2).of_isClosed_subset
    (isClosed_tsupport M) hSupp
  have hRat : 0 ≤ P/ℓ := div_nonneg (zero_le_one.trans hP) hℓ.le
  have hRat₁ : P/ℓ ≤ 1 := (div_le_one hℓ).mpr hPℓ
  have hx₁ : 0 < ‖x.1‖ / ℓ := div_pos ((mul_pos hℓ hRρ).trans_le hx) hℓ
  have hx₂ : 0 < max 1 (‖x.2‖ / ℓ) := zero_lt_one.trans_le (le_max_left _ _)
  have hInt : 0 ≤ ∫ z, ‖g z‖ := integral_nonneg fun _ => norm_nonneg _
  refine wick_position_opNorm_le _ (by positivity) fun v hv => ?_
  let Mv := fun q => whiteWickPositionPolynomial v q * M q
  obtain ⟨hMv, hMvI, hVJets⟩ := hPoly M hM hSupp hP hV hJets v hv
  let B := T * V * (P/ℓ)^n
  have hB : 0 ≤ B := by positivity
  have hL1 (l : ℕ) (hl : l ≤ m) :
      (∫ q : Plane, ‖iteratedFDeriv ℝ (n+l) Mv q‖ ∂whiteWickPlaneVolume) ≤ B * ℓ^(n+l) := by
    have hDT : D (n+l) ≤ T := Finset.single_le_sum (fun p _ => hD (n+p))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    have hPow : (P/ℓ)^(n+l) ≤ (P/ℓ)^n := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hRat _) (pow_le_one₀ hRat hRat₁)
    refine (hVJets (n+l)).2.trans ?_
    calc
      D (n+l) * V * P^(n+l) = D (n+l) * V * (P/ℓ)^(n+l) * ℓ^(n+l) := by
        rw [mul_assoc (D (n+l) * V), ← mul_pow, div_mul_cancel₀ _ hℓ.ne']
      _ ≤ _ := by dsimp [B]; gcongr
  rw [whiteWickPlanePosition_sumInput_fderiv hM.continuous hMc (-ℓ) hg,
    norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  refine (whiteWickPlanePosition_sumInput_tail Mv hMv hMvI hg hℓ hR hρ hB hgR n m
    (fun k _ => (hVJets k).1) hL1 x hx).trans_eq ?_
  rw [Real.rpow_neg hx₁.le, Real.rpow_natCast, Real.rpow_neg hx₂.le, Real.rpow_natCast,
    mul_pow, div_pow]
  dsimp [B, C]
  field_simp [ne_of_gt hρ, ne_of_gt hRρ, ne_of_gt hx₁, ne_of_gt hx₂,
    show 1+R ≠ 0 by linarith]
  have h₁ : (R+ρ)⁻¹ ^ n * (R+ρ)^n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hRρ.ne', one_pow]
  have h₂ : (1+R)⁻¹ ^ m * (1+R)^m = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (show 1+R ≠ 0 by linarith), one_pow]
  linear_combination
    (T*V*ρ^n*(∫ z, ‖g z‖)*max 1 (‖x.2‖/ℓ)^m) * h₁ -
    (T*V*ρ^n*(∫ z, ‖g z‖)*max 1 (‖x.2‖/ℓ)^m) * h₂

/-- Both exterior envelopes for the same differentiated physical potential.
Exchanging coordinates preserves the joint derivative norms and the signed
sum phase of the input lift. -/
theorem whiteWickPlanePosition_sumInput_exterior_fderiv {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 < ρ)
    (j n m : ℕ) {A : ℕ → ℝ} (hA : ∀ k, 0 ≤ A k) :
    ∃ C ≥ 0, ∀ {ℓ P V : ℝ} (hℓ : 0 < ℓ) (hP : 1 ≤ P) (hPℓ : P ≤ ℓ) (hV : 0 ≤ V)
      (M : Plane → ℂ), ContDiff ℝ ∞ M → tsupport M ⊆ Metric.closedBall 0 2 →
      (∀ k q, ‖iteratedFDeriv ℝ k M q‖ ≤ A k * V * P^k) →
      ∀ {g : Space3 → ℂ}, Integrable g → (∀ᵐ z ∂volume, R < ‖z‖ → g z = 0) →
        let U := whiteWickPlanePosition (whiteWickSumInput (-ℓ) M g)
        let B := C * (V * (P/ℓ)^n * (∫ z, ‖g z‖))
        (∀ x : Plane, ℓ*(R+ρ) ≤ ‖x.1‖ →
          ‖iteratedFDeriv ℝ j U x‖ ≤ B * (‖x.1‖/ℓ)^(-(n : ℝ)) * (max 1 (‖x.2‖/ℓ))^(-(m : ℝ))) ∧
        (∀ x : Plane, ℓ*(R+ρ) ≤ ‖x.2‖ →
          ‖iteratedFDeriv ℝ j U x‖ ≤ B * (‖x.2‖/ℓ)^(-(n : ℝ)) * (max 1 (‖x.1‖/ℓ))^(-(m : ℝ))) := by
  obtain ⟨C, hC, hFirst⟩ := wick_position_exterior_first hR hρ j n m hA
  refine ⟨C, hC, fun {ℓ P V} hℓ hP hPℓ hV M hM hSupp hJets {g} hg hgR => ⟨?_, ?_⟩⟩
  · exact hFirst hℓ hP hPℓ hV M hM hSupp hJets hg hgR
  · intro x hx
    have hSwapM : ContDiff ℝ ∞ (M ∘ wickSwap) := hM.comp wickSwap.toContinuousLinearEquiv.contDiff
    have hSwapSupp : tsupport (M ∘ wickSwap) ⊆ Metric.closedBall 0 2 := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro q hq
      have h := mem_closedBall_zero_iff.mp (hSupp
        (subset_closure (show wickSwap q ∈ Function.support M from hq)))
      exact mem_closedBall_zero_iff.mpr ((wickSwap.norm_map q) ▸ h)
    have hSwapJets (k : ℕ) (q : Plane) : ‖iteratedFDeriv ℝ k (M ∘ wickSwap) q‖ ≤ A k * V * P^k := by
      rw [wickSwap.norm_iteratedFDeriv_comp_right]
      exact hJets k (wickSwap q)
    have h := hFirst hℓ hP hPℓ hV (M ∘ wickSwap) hSwapM hSwapSupp hSwapJets hg hgR
      (wickSwap x) hx
    rw [wick_position_swap, wickSwap.norm_iteratedFDeriv_comp_right] at h
    exact h

end QG.Scalar.Laboratory
