import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapNative
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapRectangular
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeAssembly

/-! The literal cutoff in the normalized cosine coefficient and the
two ordered spectral averages. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A component of the off-plane symbol in a unit cube chart. The real
factor (P) may carry a summand of the frame transformation and smooth
patch localization. The phase (i) is part of the splitting symbol. -/
def relativeEntry_wickShell_unitGapSymbol {d : ℕ} (R : WickShellRamp) (ρ : ℝ → ℝ) (h ℓ : ℝ)
    (χ : (Fin d → ℝ) → WickShellMomenta E) (P : (Fin d → ℝ) → ℝ) (V : (Fin d → ℝ) → ℂ) :
    (Fin d → ℝ) → ℂ :=
  fun y => relativeEntry_wickShellGapCutoff R ρ h ℓ 1 (χ y) •
    (P y • (Complex.I * V y))

set_option maxHeartbeats 600000 in
/-- A normalized component coefficient with separate fixed-order
derivative inputs for the chart, the frame and patch factor, and the
splitting contraction. The cutoff derivative bounds are supplied by its
literal unit-shell formula. -/
theorem relativeEntry_wickShell_unitGapCoeff_bound {d : ℕ}
    (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h ℓ : ℝ}, 0 < h → 1 ≤ ℓ →
      ∀ {χ : (Fin d → ℝ) → WickShellMomenta E} {P : (Fin d → ℝ) → ℝ}
        {V : (Fin d → ℝ) → ℂ},
      ContDiff ℝ ∞ χ → ContDiff ℝ ∞ P → ContDiff ℝ ∞ V →
      (∀ i, 1 ≤ i → i ≤ 2*d → ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
        ‖iteratedFDeriv ℝ i χ x‖ ≤ D^i) →
      ∀ {A B : ℝ} {a b : ℕ}, 0 ≤ A → 0 ≤ B →
      (∀ i ≤ 2*d, ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
        ‖iteratedFDeriv ℝ i P x‖ ≤ A*ℓ^a) →
      (∀ i ≤ 2*d, ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
        ‖iteratedFDeriv ℝ i V x‖ ≤ B*ℓ^b) →
      ∀ (w : Fin d → ℝ), (∀ j, 0 < w j) → ∀ n : Fin d → ℕ,
      ‖relativeEntry_wickShell_normalizedCoeff w
        (relativeEntry_wickShell_unitGapSymbol R ρ h ℓ χ P V) n‖ ≤
        C * A * B * ℓ^(5*(2*d)+1+a+b) *
          (∏ j, Real.sqrt (w j)) * ∏ j, relativeEntry_wickShellCosineWeight (n j) := by
  let N := 2*d
  obtain ⟨K,hK,hCutoff⟩ := relativeEntry_wickShell_unitCutoffJet_bound (E := E) R hρ hρ₀ hρ₁ N
  let C := (24 : ℝ)^d * ((N.factorial : ℝ) * K * D^N) * ((2 : ℝ)^N)^2
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro h ℓ hh hℓ χ P V hχ hP hV hChart A B a b hA hB hAP hBV w hw n
  have hℓ₀ : 0 ≤ ℓ := by linarith
  let k : WickShellMomenta E → ℝ := relativeEntry_wickShellGapCutoff R ρ h ℓ 1
  let z := fun y => Complex.I * V y
  have hk : ContDiff ℝ ∞ k := relativeEntry_wickShell_cutoff_smooth R hρ hρ₀ hh (by linarith)
  have hz : ContDiff ℝ ∞ z := contDiff_const.mul hV
  have hf : ContDiff ℝ ∞ (relativeEntry_wickShell_unitGapSymbol R ρ h ℓ χ P V) :=
    (hk.comp hχ).smul (hP.smul hz)
  let Q := (N.factorial : ℝ) * K * D^N * ℓ^(5*N+1)
  let M := Q * ((A*ℓ^a)*(B*ℓ^b)*2^N) * 2^N
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hDeriv (i : ℕ) (hi : i ≤ N) (x : Fin d → ℝ) (hx : ∀ j, x j ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ i (relativeEntry_wickShell_unitGapSymbol R ρ h ℓ χ P V) x‖ ≤ M := by
    have hKComp (j : ℕ) (hj : j ≤ N) : ‖iteratedFDeriv ℝ j (k ∘ χ) x‖ ≤ Q := by
      have h := relativeEntry_wickShell_comp_bound (hχ.of_le (by simp)).contDiffAt
        (hk.of_le (by simp)).contDiffAt
        (m := j) (fun r hr => hCutoff hh hℓ r (hr.trans hj) (χ x))
        (fun r hr hrj => hChart r hr (hrj.trans hj) x hx)
      refine h.trans ?_
      calc
        _ ≤ (N.factorial : ℝ) * (K * ℓ^(5*N+1)) * D^N := by gcongr
        _ = _ := by unfold Q; ring
    have hZBound (j : ℕ) (hj : j ≤ N) : ‖iteratedFDeriv ℝ j z x‖ ≤ B*ℓ^b := by
      have hEq : z = (fun y => Complex.I • V y) := rfl
      rw [hEq, iteratedFDeriv_const_smul_apply' ((hV.of_le (by simp)).contDiffAt),
        norm_smul, Complex.norm_I, one_mul]
      exact hBV j hj x hx
    have hPZ := relativeEntry_wickShell_smul_uniform hP.contDiffAt hz.contDiffAt
      (by positivity) (by positivity) (fun j hj => hAP j hj x hx) hZBound
    exact relativeEntry_wickShell_smul_uniform (hk.comp hχ).contDiffAt (hP.smul hz).contDiffAt
      hQ (by positivity) hKComp hPZ i hi
  refine (relativeEntry_wickShell_normalizedCoeff_bound w hw _ n).trans ?_
  refine (mul_le_mul_of_nonneg_right (relativeEntry_wickShell_smoothCubeDecay hf hM hDeriv n)
    (by positivity)).trans_eq ?_
  dsimp only [C, M, Q, N]
  rw [show 5*(2*d)+1+a+b = (5*(2*d)+1)+a+b by omega, pow_add, pow_add]
  ring

/-- The signed coefficient and its adjoint remain in the same row before
both ordered spectral averages. This bound includes the physical shell
factor, the two outer mode suprema, and the middle occupation cap. -/
theorem relativeEntry_wickShell_signedOrdered_norm {d : ℕ} {H : Hilbert}
    (E Sq : Spectrum H) (wE wSq : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    {m cap : ℕ} (B : (Fin d → ℕ) → Op H) (Mf Mh : ℝ)
    (hB : ∀ n, ‖B n‖ ≤ relativeEntry_wickShellSeriesCost m cap Mf Mh)
    (σ : ℝ) (c : (Fin d → ℕ) → ℂ) {M : ℝ} (_hM : 0 ≤ M)
    (hc : ∀ n, ‖c n‖ ≤ M * ∏ j, relativeEntry_wickShellCosineWeight (n j)) :
    let row (n : Fin d → ℕ) :=
      (((σ : ℂ) * c n) • B n) + (((σ : ℂ) * c n) • B n).adjoint
    let T := ∑' n, row n
    let average := fun T : Op H => relativeEntry_countOrderedAverages E Sq wE wSq T hψ
    HasSum (fun n => average (row n)) (average T) ∧
    ‖average T‖ ≤ (∫ t, ‖ψ t‖)^2 *
      (2 * |σ| * M * (Real.sqrt ((cap : ℝ)+1) * ((m : ℝ)+2) *
        ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mh|))) *
          (∑' n : Fin d → ℕ, ∏ j, relativeEntry_wickShellCosineWeight (n j)) := by
  intro row T average
  let Q := Real.sqrt ((cap : ℝ)+1) * ((m : ℝ)+2) * ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mh|)
  let p := fun n : Fin d → ℕ => ∏ j, relativeEntry_wickShellCosineWeight (n j)
  let z := fun n => (σ : ℂ) * c n
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hp := relativeEntry_wickShellCosineProduct_summable d
  have hz (n : Fin d → ℕ) : ‖z n‖ ≤ |σ| * M * p n := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc n) (abs_nonneg σ)
  have hMajor (n : Fin d → ℕ) :
      ‖z n‖ * relativeEntry_wickShellSeriesCost m cap Mf Mh ≤ (|σ| * M*Q) * p n := by
    calc
      _ ≤ (|σ| * M*p n)*Q := mul_le_mul (hz n) (relativeEntry_wickShellSeriesCost_le m cap Mf Mh)
        (relativeEntry_wickShellSeriesCost_nonneg m cap Mf Mh)
        ((norm_nonneg _).trans (hz n))
      _ = _ := by ring
  have hSum := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg (z n)) (relativeEntry_wickShellSeriesCost_nonneg m cap Mf Mh))
    hMajor (hp.mul_left (|σ| * M*Q))
  have hOrd := relativeEntry_wickShellSeries_ordered E Sq wE wSq hψ B z
    (fun _ => relativeEntry_wickShellSeriesCost m cap Mf Mh) hB hSum
  refine ⟨hOrd.2, (relativeEntry_countOrderedAverages_norm E Sq wE wSq T hψ).trans ?_⟩
  have hRow (n : Fin d → ℕ) : ‖row n‖ ≤ (2 * |σ| * M*Q) * p n := by
    refine (norm_add_le _ _).trans ?_
    change ‖z n • B n‖ + ‖(z n • B n).adjoint‖ ≤ _
    rw [ContinuousLinearMap.adjoint.norm_map, ← two_mul, norm_smul]
    have h := (mul_le_mul_of_nonneg_left (hB n) (norm_nonneg (z n))).trans (hMajor n)
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hRowSum := Summable.of_nonneg_of_le (fun n => norm_nonneg (row n))
    hRow (hp.mul_left (2 * |σ| * M*Q))
  calc
    _ ≤ (∫ t, ‖ψ t‖)^2 * ((2 * |σ| * M*Q) * ∑' n, p n) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (norm_tsum_le_tsum_norm hRowSum).trans
        ((hRowSum.tsum_le_tsum hRow (hp.mul_left (2 * |σ| * M*Q))).trans_eq tsum_mul_left)
    _ = _ := by ring


/-- In the normalization the shell scale is (1/r). A bound on the middle column cap then
gives the slow stage decay independently of the outer occupations. -/
theorem relativeEntry_wickShell_capScale {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ)
    (cap : ℕ) (hcap : (cap : ℝ) + 1 ≤ (r * δ)^2) :
    |r⁻¹| * Real.sqrt ((cap : ℝ)+1) ≤ δ := by
  rw [abs_of_pos (inv_pos.mpr hr)]
  have h := Real.sqrt_le_sqrt hcap
  rw [Real.sqrt_sq (mul_nonneg hr.le hδ)] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul])

set_option maxHeartbeats 850000 in
/-- The literal unit-shell component supplies a uniform bound on the
ordered physical spectral average of the normalized translated contacts.
The cap parameter can be bounded by a multiple of (r^2 j^{-1/8}) using
`hcap` with the corresponding multiple of (j^{-1/16}). -/
theorem relativeEntry_wickShell_unitGapOrdered {d : ℕ} {H : Hilbert}
    (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h ℓ : ℝ}, 0 < h → 1 ≤ ℓ →
      ∀ {χ : (Fin d → ℝ) → WickShellMomenta E} {P : (Fin d → ℝ) → ℝ}
        {V : (Fin d → ℝ) → ℂ},
      ContDiff ℝ ∞ χ → ContDiff ℝ ∞ P → ContDiff ℝ ∞ V →
      (∀ i, 1 ≤ i → i ≤ 2*d → ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
        ‖iteratedFDeriv ℝ i χ x‖ ≤ D^i) →
      ∀ {A B : ℝ} {a b : ℕ}, 0 ≤ A → 0 ≤ B →
      (∀ i ≤ 2*d, ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
        ‖iteratedFDeriv ℝ i P x‖ ≤ A*ℓ^a) →
      (∀ i ≤ 2*d, ∀ x, (∀ j, x j ∈ Icc (0 : ℝ) 1) →
        ‖iteratedFDeriv ℝ i V x‖ ≤ B*ℓ^b) →
      ∀ (w : Fin d → ℝ), (∀ j, 0 < w j) →
      ∀ (E₀ Sq : Spectrum H) (wE wSq : ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
        {r δ : ℝ}, 0 < r → 0 ≤ δ → ∀ {m cap : ℕ}, (cap : ℝ)+1 ≤ (r*δ)^2 →
      ∀ (L : (Fin d → ℕ) → Op H) (Mf Mh : ℝ),
      (∀ n, ‖L n‖ ≤ relativeEntry_wickShellSeriesCost m cap Mf Mh) →
      let c := relativeEntry_wickShell_normalizedCoeff w
        (relativeEntry_wickShell_unitGapSymbol R ρ h ℓ χ P V)
      let row (n : Fin d → ℕ) :=
        ((((r⁻¹ : ℝ) : ℂ) * c n) • L n) + ((((r⁻¹ : ℝ) : ℂ) * c n) • L n).adjoint
      let average := fun T : Op H => relativeEntry_countOrderedAverages E₀ Sq wE wSq T hψ
      HasSum (fun n => average (row n)) (average (∑' n, row n)) ∧
      ‖average (∑' n, row n)‖ ≤ (∫ t, ‖ψ t‖)^2 *
        (C * A * B * ℓ^(5*(2*d)+1+a+b) * (∏ j, Real.sqrt (w j))) *
        (δ * ((m : ℝ)+2) * ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mh|)) := by
  obtain ⟨C,hC,hCoeff⟩ := relativeEntry_wickShell_unitGapCoeff_bound (E := E) (d := d) R hρ hρ₀ hρ₁ hD
  let W := ∑' n : Fin d → ℕ, ∏ j, relativeEntry_wickShellCosineWeight (n j)
  have hW : 0 ≤ W := tsum_nonneg fun n => Finset.prod_nonneg fun j _ => by
    unfold relativeEntry_wickShellCosineWeight
    positivity
  refine ⟨2*C*W, by positivity, ?_⟩
  intro h ℓ hh hℓ χ P V hχ hP hV hChart A B a b hA hB hAP hBV w hw E₀ Sq wE wSq ψ hψ
    r δ hr hδ m cap hcap L Mf Mh hL c row average
  let M := C * A * B * ℓ^(5*(2*d)+1+a+b) * (∏ j, Real.sqrt (w j))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hc (n : Fin d → ℕ) : ‖c n‖ ≤ M * ∏ j, relativeEntry_wickShellCosineWeight (n j) :=
    hCoeff hh hℓ hχ hP hV hChart hA hB hAP hBV w hw n
  obtain ⟨hSum,hNorm⟩ := relativeEntry_wickShell_signedOrdered_norm E₀ Sq wE wSq hψ L Mf Mh hL
    r⁻¹ c hM hc
  refine ⟨hSum,hNorm.trans ?_⟩
  have hScale := relativeEntry_wickShell_capScale hr hδ cap hcap
  calc
    _ = (∫ t, ‖ψ t‖)^2 * (2 * (|r⁻¹| * Real.sqrt ((cap : ℝ)+1)) * M *
      (((m : ℝ)+2) * ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mh|))) * W := by dsimp only [W]; ring
    _ ≤ (∫ t, ‖ψ t‖)^2 * (2 * δ * M *
      (((m : ℝ)+2) * ((Fintype.card (Spins 1) : ℝ) * |Mf| * |Mh|))) * W := by gcongr
    _ = _ := by unfold M; ring

end QG.Scalar.Fields
