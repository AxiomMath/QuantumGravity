import QG.Scalar.Scattering.Transport.FieldContactLimit
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowOperator

/-! Scalar contact defect limits for one physical shell on an energy window. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Classical ContDiff ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition QG.Spectral

private def fieldContactWindow_weight (n : Fin 9 → ℕ) : ℝ :=
  ∏ j, relativeEntry_wickShellCosineWeight (n j)

private theorem fieldContactWindow_weight_nonneg (n : Fin 9 → ℕ) :
    0 ≤ fieldContactWindow_weight n :=
  Finset.prod_nonneg fun _ _ => by unfold relativeEntry_wickShellCosineWeight; positivity

private def fieldContactWindow_labels {N : ℕ} {I : Finset (WickVertexShellCell N)}
    (τ : WickVertexShellIndex I) (n : Fin 9 → ℕ) : Fin 3 → WickVertexCubeLabel N :=
  wickVertexCubeCoefficientLabels (fun j => (τ.1 j).val.1) (fun j => (τ.1 j).val.2) τ.2.1 n

set_option maxHeartbeats 600000 in
private theorem fieldContactWindow_row_bound {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) {D : ℝ} (hD : 0 ≤ D)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (τ : WickVertexShellIndex I) :
    let Q := (S.fock c.hbar).energy.P (Iic D)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n x y,
      ‖((Real.sqrt s : ℂ) * wickVertexDyadic_shellCoefficient C c R ρ s ℓ τ n) *
         (∑' m, wickVertexCubeTranslatedForm C (fieldContactWindow_labels τ n) S c.hbar
           m cap F (Q x) (Q y))‖ ≤ K * fieldContactWindow_weight n * (‖x‖ * ‖y‖) := by
  intro Q
  obtain ⟨A, hA, hCoeff⟩ := wickVertexDyadic_uniformCoeff C c R hρ hρ₀ hρ₁
  let d (j : Fin 3) := (τ.1 j).val.1
  let i (j : Fin 3) := (τ.1 j).val.2
  let w := wickVertexCubeWidths (fun j => (2 : ℝ)^d j * (1 / (N : ℝ)))
  let G := wickVertexPlateauPhysicalSymbol c (τ.2.2 0) (τ.2.2 1) (τ.2.2 2)
    R ρ ℓ s d i (wickVertexShellFrameMultiplier C i τ.2.1 τ.2.2)
  let l := fieldContactWindow_labels τ
  let e := c.hbar / (24*s*ℓ)
  let ann := {k : Space3 | ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)}
  let L (j : Fin 3) := (Real.sqrt 2 / Real.sqrt ((2 : ℝ)^d j * (1 / (N : ℝ))))^3
  have hh := c.quantum
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hN : (0 : ℝ) < N := by exact_mod_cast C.positive
  have he : 0 < e := by dsimp only [e]; positivity
  have ha : MeasurableSet ann := measurableSet_Icc.preimage continuous_norm.measurable
  have hAnn (k : Space3) (hk : k ∈ ann) : e ≤ c.hbar * ‖k‖ := by
    change ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s) at hk
    dsimp only [e]
    rw [div_eq_mul_inv, ← one_div]
    exact mul_le_mul_of_nonneg_left hk.1 hh.le
  have hCube (j : Fin 3) : wickVertexHalfOpenCube ((2 : ℝ)^d j * (1 / (N : ℝ))) (i j).val ⊆ ann := by
    obtain ⟨k, hk, hk'⟩ := hI (τ.1 j).val (τ.1 j).property
    exact wickVertexPlateauPhysical_enlargedBand C.positive hℓ₀ hs _ _ hk hk'
  have hSup (n : Fin 9 → ℕ) (j : Fin 3) :
      ∀ a, ∀ᵐ k ∂volume, ‖C.mode (l n j) k a‖ ≤ L j :=
    fun a => ae_of_all _ fun k => wickVertexDyadic_modeSup C (l n j) k a
  have hSupp (n : Fin 9 → ℕ) (j : Fin 3) (k : Space3) (hk : k ∉ ann) (a : Component) :
      C.mode (l n j) k a = 0 := by
    rw [wickVertexCubeMode_zero_off C (l n j) (fun h => hk (hCube j h)), Pi.zero_apply]
  let P := (Real.sqrt ((cap : ℝ)+1) * (Fintype.card (Spins 1) : ℝ) *
    |L 0| * |L 2| * (D/e))
  have hForm (n : Fin 9 → ℕ) (x y : H.E) :
      ‖∑' m, wickVertexCubeTranslatedForm C (l n) S c.hbar m cap F (Q x) (Q y)‖ ≤
        P * ‖Q x‖ * ‖Q y‖ :=
    (wickVertexDyadic_energyForm_allSectors S hh he hD ha hAnn (wickVertexCubeColumns C (l n) S)
      cap (wickVertexCubeSlot (l n) 1) F hF (C.amplitude (l n 0)) (C.amplitude (l n 2))
      (hSup n 0) (hSup n 2) (hSupp n 0) (hSupp n 2) x y).2
  have hw (j : Fin 9) : 0 < w j := by unfold w wickVertexCubeWidths; positivity
  let B := (A * ℓ^111) / (Real.sqrt s)^9
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC (n : Fin 9 → ℕ) :
      ‖wickVertexDyadic_shellCoefficient C c R ρ s ℓ τ n‖ ≤ B * fieldContactWindow_weight n := by
    have h := hCoeff hs hℓ I hI τ n
    change ‖relativeEntry_wickShell_normalizedCoeff (fun j => s*w j) G n‖ ≤ _ at h
    rw [wickVertexShellCoeff_scale hs w hw G n, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h
    change ‖relativeEntry_wickShell_normalizedCoeff w G n‖ ≤ B * fieldContactWindow_weight n
    rw [show B * fieldContactWindow_weight n =
      ((A * ℓ^111) * fieldContactWindow_weight n) / (Real.sqrt s)^9 by dsimp only [B]; ring,
      le_div_iff₀ (by positivity), mul_comm]
    exact h
  have hQ (x : H.E) : ‖Q x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using Q.le_of_opNorm_le
      (wickVertexDyadic_proj_norm (S.fock c.hbar).energy measurableSet_Iic) x
  let K := Real.sqrt s * B * P
  have hK : 0 ≤ K := by dsimp only [K, P]; positivity
  refine ⟨K, hK, fun n x y => ?_⟩
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (Real.sqrt s * (B * fieldContactWindow_weight n)) * (P * ‖Q x‖ * ‖Q y‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hC n) (Real.sqrt_nonneg _)) (hForm n x y)
        (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hB (fieldContactWindow_weight_nonneg n)))
    _ = K * fieldContactWindow_weight n * (‖Q x‖ * ‖Q y‖) := by dsimp only [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (hQ x) (hQ y) (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg hK (fieldContactWindow_weight_nonneg n))

private theorem fieldContactWindow_series_tendsto {ι : Type*} [Fintype ι]
    (f g h : ι → ℝ → (Fin 9 → ℕ) → ℂ)
    (hDom : ∀ τ, ∃ K : ℝ, ∀ t n, ‖f τ t n‖ ≤ K * fieldContactWindow_weight n ∧
      ‖g τ t n‖ ≤ K * fieldContactWindow_weight n ∧ ‖h τ t n‖ ≤ K * fieldContactWindow_weight n)
    (hLimit : ∀ τ n, Tendsto (fun t => f τ t n - g τ t n - h τ t n)
      (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun t => (∑ τ, ∑' n, f τ t n) - (∑ τ, ∑' n, g τ t n) - (∑ τ, ∑' n, h τ t n))
      (cocompact ℝ) (𝓝 0) := by
  have hW : Summable fieldContactWindow_weight := relativeEntry_wickShellCosineProduct_summable 9
  have hEach (τ : ι) : Tendsto (fun t => (∑' n, f τ t n) - (∑' n, g τ t n) - (∑' n, h τ t n))
      (cocompact ℝ) (𝓝 0) := by
    obtain ⟨K, hK⟩ := hDom τ
    have hMajor (t : ℝ) (n : Fin 9 → ℕ) :
        ‖f τ t n - g τ t n - h τ t n‖ ≤ (K+K+K) * fieldContactWindow_weight n := by
      obtain ⟨hf, hg, hh⟩ := hK t n
      calc
        _ ≤ ‖f τ t n - g τ t n‖ + ‖h τ t n‖ := norm_sub_le _ _
        _ ≤ (‖f τ t n‖ + ‖g τ t n‖) + ‖h τ t n‖ := add_le_add_left (norm_sub_le _ _) _
        _ ≤ _ := by simpa only [add_mul] using add_le_add (add_le_add hf hg) hh
    have hT : Tendsto (fun t => ∑' n, (f τ t n - g τ t n - h τ t n)) (cocompact ℝ) (𝓝 0) := by
      simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
        (hW.mul_left (K+K+K)) (hLimit τ) (Eventually.of_forall hMajor)
    refine hT.congr fun t => ?_
    have hf := (hW.mul_left K).of_norm_bounded (fun n => (hK t n).1)
    have hg := (hW.mul_left K).of_norm_bounded (fun n => (hK t n).2.1)
    have hh := (hW.mul_left K).of_norm_bounded (fun n => (hK t n).2.2)
    rw [(hf.sub hg).tsum_sub hh, hf.tsum_sub hg]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.univ : Finset ι) (fun τ _ => hEach τ)

set_option maxHeartbeats 800000 in
/-- Both contact defects of one clipped physical shell vanish at the two
time ends when the dispersing inputs and all tested attachments lie in the window. -/
theorem fieldContactWindow_tendsto {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) {D : ℝ} (hD : 0 ≤ D)
    (cap : ℕ) (F : ℕ → ℝ) (hF : ∀ a, |F a| ≤ 1) (hCap : ∀ a, cap < a → F a = 0)
    (U : Op H) (hU : ∀ x y, ⟪x, U y⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D x y)
    {ru rv Rcount : ℕ} (hCount : ru+rv+2 ≤ Rcount)
    {u v z : ℝ → H.E} (hu : FieldDispersed S c.hbar ru u) (hv : FieldDispersed S c.hbar rv v)
    (hz : ∃ B : ℝ, ∀ t, ‖z t‖ ≤ B)
    (hClip : let Q := (S.fock c.hbar).energy.P (Iic D)
      let J := fieldAttach S Rcount
      ∀ t, Q (u t) = u t ∧ Q (v t) = v t ∧ Q (J (v t) (u t)) = J (v t) (u t) ∧
        Q (z t) = z t ∧ Q ((J (v t)).adjoint (z t)) = (J (v t)).adjoint (z t) ∧
        Q ((J (u t)).adjoint (z t)) = (J (u t)).adjoint (z t)) :
    let J := fieldAttach S Rcount
    let d (x y : H.E) := ⟪x, U y⟫_ℂ
    let dAdj (x y : H.E) := star (d y x)
    Tendsto (fun t => d (z t) (J (v t) (u t)) - d ((J (v t)).adjoint (z t)) (u t) -
      d ((J (u t)).adjoint (z t)) (v t)) (cocompact ℝ) (𝓝 0) ∧
    Tendsto (fun t => dAdj (z t) (J (v t) (u t)) - dAdj ((J (v t)).adjoint (z t)) (u t) -
      dAdj ((J (u t)).adjoint (z t)) (v t)) (cocompact ℝ) (𝓝 0) := by
  intro J d dAdj
  let Q := (S.fock c.hbar).energy.P (Iic D)
  let κ (τ : WickVertexShellIndex I) (n : Fin 9 → ℕ) :=
    (Real.sqrt s : ℂ) * wickVertexDyadic_shellCoefficient C c R ρ s ℓ τ n
  let p (τ : WickVertexShellIndex I) (n : Fin 9 → ℕ) (x y : H.E) :=
    ∑' m, wickVertexCubeTranslatedForm C (fieldContactWindow_labels τ n) S c.hbar m cap F x y
  let row (τ : WickVertexShellIndex I) (n : Fin 9 → ℕ) (x y : H.E) := κ τ n * p τ n (Q x) (Q y)
  let rowAdj (τ : WickVertexShellIndex I) (n : Fin 9 → ℕ) (x y : H.E) := conj (row τ n y x)
  have hPair (x y : H.E) : d x y = ∑ τ, ∑' n, row τ n x y := by
    change ⟪x, U y⟫_ℂ = _
    rw [hU]
    simp only [wickVertexDyadic_windowForm, wickVertexDyadic_shellContact, tsum_mul_left]
    rfl
  have hPairAdj (x y : H.E) : dAdj x y = ∑ τ, ∑' n, rowAdj τ n x y := by
    change conj (d y x) = _
    simp only [hPair, map_sum, Complex.conj_tsum, rowAdj]
  have hDom (τ : WickVertexShellIndex I) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n x y,
      ‖row τ n x y‖ ≤ K * fieldContactWindow_weight n * (‖x‖ * ‖y‖) ∧
      ‖rowAdj τ n x y‖ ≤ K * fieldContactWindow_weight n * (‖x‖ * ‖y‖) := by
    obtain ⟨K, hK, hB⟩ := fieldContactWindow_row_bound C c R hρ hρ₀ hρ₁ hs hℓ I hI S hD cap F hF τ
    refine ⟨K, hK, fun n x y => ⟨hB n x y, ?_⟩⟩
    simpa only [rowAdj, Complex.norm_conj, mul_comm ‖y‖ ‖x‖] using hB n y x
  obtain ⟨Bu, hBu⟩ := hu.2.1
  obtain ⟨Bv, hBv⟩ := hv.2.1
  obtain ⟨Bz, hBz⟩ := hz
  have hBu₀ := (norm_nonneg _).trans (hBu 0)
  have hBv₀ := (norm_nonneg _).trans (hBv 0)
  have hBz₀ := (norm_nonneg _).trans (hBz 0)
  let L := ‖fieldJoin S Rcount Rcount‖
  let P := L * (Bu * Bv * Bz)
  have hJ (w : H.E) : ‖J w‖ ≤ L * ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound (J w)
      (mul_nonneg (norm_nonneg (fieldJoin S Rcount Rcount)) (norm_nonneg w)) ?_
    intro x
    simpa only [mul_assoc] using fieldAttach_bound S Rcount w x
  have hA (w x : H.E) : ‖(J w).adjoint x‖ ≤ L * (‖w‖ * ‖x‖) := by
    refine ((J w).adjoint.le_opNorm x).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hJ w) (norm_nonneg _)
  have hProd (t : ℝ) :
      ‖z t‖ * ‖J (v t) (u t)‖ ≤ P ∧ ‖(J (v t)).adjoint (z t)‖ * ‖u t‖ ≤ P ∧
        ‖(J (u t)).adjoint (z t)‖ * ‖v t‖ ≤ P := by
    have hUpper : L * (‖u t‖ * ‖v t‖ * ‖z t‖) ≤ P := by
      dsimp only [P]
      gcongr <;> first | exact hBu t | exact hBv t | exact hBz t
    exact ⟨(mul_le_mul_of_nonneg_left (fieldAttach_bound S Rcount (v t) (u t)) (norm_nonneg _)).trans
        ((by dsimp only [L]; ring : _ = L * (‖u t‖ * ‖v t‖ * ‖z t‖)).le.trans hUpper),
      (mul_le_mul_of_nonneg_right (hA (v t) (z t)) (norm_nonneg _)).trans
        ((by ring : _ = L * (‖u t‖ * ‖v t‖ * ‖z t‖)).le.trans hUpper),
      (mul_le_mul_of_nonneg_right (hA (u t) (z t)) (norm_nonneg _)).trans
        ((by ring : _ = L * (‖u t‖ * ‖v t‖ * ‖z t‖)).le.trans hUpper)⟩
  have hPoint (τ : WickVertexShellIndex I) (n : Fin 9 → ℕ) :
      Tendsto (fun t => row τ n (z t) (J (v t) (u t)) -
        row τ n ((J (v t)).adjoint (z t)) (u t) - row τ n ((J (u t)).adjoint (z t)) (v t))
        (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => rowAdj τ n (z t) (J (v t) (u t)) -
        rowAdj τ n ((J (v t)).adjoint (z t)) (u t) - rowAdj τ n ((J (u t)).adjoint (z t)) (v t))
        (cocompact ℝ) (𝓝 0) := by
    have h := fieldContactLimit_tendsto S C (fieldContactWindow_labels τ n) c.quantum.ne'
      cap F hCap hCount hu hv ⟨Bz, hBz⟩
    constructor
    · refine (show Tendsto (fun t => κ τ n * (p τ n (z t) (J (v t) (u t)) -
        p τ n ((J (v t)).adjoint (z t)) (u t) - p τ n ((J (u t)).adjoint (z t)) (v t)))
          (cocompact ℝ) (𝓝 0) by simpa only [mul_zero] using h.1.const_mul (κ τ n)).congr ?_
      intro t
      obtain ⟨hQu, hQv, hQJ, hQz, hQAv, hQAu⟩ := hClip t
      simp only [row, Q, J, hQu, hQv, hQJ, hQz, hQAv, hQAu, mul_sub]
    · refine (show Tendsto (fun t => conj (κ τ n) * (star (p τ n (J (v t) (u t)) (z t)) -
        star (p τ n (u t) ((J (v t)).adjoint (z t))) - star (p τ n (v t) ((J (u t)).adjoint (z t)))))
          (cocompact ℝ) (𝓝 0) by simpa only [mul_zero] using h.2.const_mul (conj (κ τ n))).congr ?_
      intro t
      obtain ⟨hQu, hQv, hQJ, hQz, hQAv, hQAu⟩ := hClip t
      simp only [rowAdj, row, Q, J, hQu, hQv, hQJ, hQz, hQAv, hQAu, Complex.star_def, map_mul, mul_sub]
  have hFinal (q : H.E → H.E → ℂ)
      (w : WickVertexShellIndex I → (Fin 9 → ℕ) → H.E → H.E → ℂ)
      (hq : ∀ x y, q x y = ∑ τ, ∑' n, w τ n x y)
      (hw : ∀ τ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n x y,
        ‖w τ n x y‖ ≤ K * fieldContactWindow_weight n * (‖x‖ * ‖y‖))
      (hW : ∀ τ n, Tendsto (fun t => w τ n (z t) (J (v t) (u t)) -
        w τ n ((J (v t)).adjoint (z t)) (u t) - w τ n ((J (u t)).adjoint (z t)) (v t))
        (cocompact ℝ) (𝓝 0)) :
      Tendsto (fun t => q (z t) (J (v t) (u t)) - q ((J (v t)).adjoint (z t)) (u t) -
        q ((J (u t)).adjoint (z t)) (v t)) (cocompact ℝ) (𝓝 0) := by
    simp only [hq]
    refine fieldContactWindow_series_tendsto
      (fun τ t n => w τ n (z t) (J (v t) (u t)))
      (fun τ t n => w τ n ((J (v t)).adjoint (z t)) (u t))
      (fun τ t n => w τ n ((J (u t)).adjoint (z t)) (v t)) (fun τ => ?_) hW
    obtain ⟨K, hK, hprice⟩ := hw τ
    refine ⟨K*P, fun t n => ?_⟩
    obtain ⟨hf, hg, hh⟩ := hProd t
    have hScale {x y : H.E} (hxy : ‖x‖ * ‖y‖ ≤ P) :
        ‖w τ n x y‖ ≤ (K*P) * fieldContactWindow_weight n :=
      (hprice n x y).trans ((mul_le_mul_of_nonneg_left hxy
        (mul_nonneg hK (fieldContactWindow_weight_nonneg n))).trans_eq (by ring))
    exact ⟨hScale hf, hScale hg, hScale hh⟩
  exact ⟨hFinal d row hPair (fun τ => by
    obtain ⟨K, hK, h⟩ := hDom τ
    exact ⟨K, hK, fun n x y => (h n x y).1⟩) (fun τ n => (hPoint τ n).1),
    hFinal dAdj rowAdj hPairAdj (fun τ => by
      obtain ⟨K, hK, h⟩ := hDom τ
      exact ⟨K, hK, fun n x y => (h n x y).2⟩) (fun τ n => (hPoint τ n).2)⟩

end QG.Scalar.Scattering
