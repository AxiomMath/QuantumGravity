import QG.Scalar.Measurements.Stations.Pulses.StationPulseUniform
import QG.Scalar.Measurements.Stations.Pulses.StationPulseParts
import QG.Scalar.Measurements.Stations.Pulses.StationPulseIntegral

/-! Vector and bare-space compression bounds for the pulled moving cut. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.Shares QG.Witness
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem stationAppliedCompression {K : ℝ} (hK : 1 ≤ K) :
    ∃ C ≥ (1:ℝ), ∀ {H : Hilbert} (F R U : Unitary H H) (B : Op H)
      (A : Set H.E) (f a : ℂ) {σ ε t : ℝ},
    (∀ v, F (F v) = v) → ‖f‖ = 1 →
    (∀ v, R v = conj f • stationPulsePlus F v + stationPulseMinus F v) →
    B.adjoint = B → ‖B‖ ≤ 1 → (∀ u ∈ A, ‖u‖ ≤ 1) →
    |t| ≤ σ → 0 ≤ ε → ε ≤ 1 →
    (∀ v ∈ A, ∃ x : H.E, σ*‖x‖ ≤ K*ε ∧
      (∀ u ∈ A, ⟪u,x⟫_ℂ = 0 ∧ ⟪F u,x⟫_ℂ = 0) ∧
      ∀ i : Bool,
        let u := if i then F v else v
        let w := if i then -F x else x
        let j := conj f • (a • stationPulsePlus F w) -
          conj a • stationPulseMinus F w
        ‖B u - F u - (2*Complex.I*(t:ℂ)) • F w‖ ≤ 5*K*ε^2 ∧
        ‖U u - R u‖ ≤ 80000*K*ε ∧ ‖U u - (R u + j)‖ ≤ 80000*K*ε^2) →
    ∀ v ∈ A, ‖U.symm (B (U v)) - F v‖ ≤ C*ε ∧
      ∀ u ∈ A, ‖⟪U u,B (U v)⟫_ℂ - ⟪u,F v⟫_ℂ‖ ≤ C*ε^2 := by
  let M := 80000*K
  let C := M^2 + 28*K*M + 2*M + 14*K
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hM : 0 ≤ M := mul_nonneg (by norm_num) hK₀
  have hC : 2*M + 14*K ≤ C := by
    dsimp only [C]
    linarith only [sq_nonneg M, mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (28:ℝ)) hK₀) hM]
  refine ⟨C, ?_, ?_⟩
  · linarith only [hC, hM, hK]
  intro H F R U B A f a σ ε t hF hf hR hBself hB hUnit ht hε hSmall hTests
  choose x hxSize hxOrth hxTest using hTests
  let d (v : H.E) := U v - R v
  let e (v : H.E) := B (R v) - R (F v)
  let l := 2*Complex.I*(t:ℂ)
  let j (w : H.E) := conj f • (a • stationPulsePlus F w) - conj a • stationPulseMinus F w
  let c₀ := (conj f + 1) * (2:ℂ)⁻¹
  let c₁ := (conj f - 1) * (2:ℂ)⁻¹
  have hc₀ : ‖c₀‖ ≤ 1 := by
    rw [show c₀ = (conj f + 1) * (2:ℂ)⁻¹ from rfl, norm_mul, norm_inv, Complex.norm_ofNat]
    calc
      _ ≤ (‖conj f‖ + ‖(1:ℂ)‖) * (2:ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ = 1 := by rw [Complex.norm_conj, hf, norm_one]; norm_num
  have hc₁ : ‖c₁‖ ≤ 1 := by
    rw [show c₁ = (conj f - 1) * (2:ℂ)⁻¹ from rfl, norm_mul, norm_inv, Complex.norm_ofNat]
    calc
      _ ≤ (‖conj f‖ + ‖(1:ℂ)‖) * (2:ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by norm_num)
      _ = 1 := by rw [Complex.norm_conj, hf, norm_one]; norm_num
  have hCombo (p q : H.E) : ‖c₀ • p + c₁ • q‖ ≤ ‖p‖ + ‖q‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc₀)
      (mul_le_of_le_one_left (norm_nonneg _) hc₁)
  have hForm (v : H.E) : R v = c₀ • v + c₁ • F v := by
    rw [hR]
    simp only [stationPulsePlus, stationPulseMinus, c₀, c₁]
    module
  have hCommute (v : H.E) : F (R v) = R (F v) := by
    rw [hForm v, hForm (F v), map_add, map_smul, map_smul]
  have hError (v : H.E) :
      e v = c₀ • (B v - F v) + c₁ • (B (F v) - F (F v)) := by
    rw [show e v = B (R v) - F (R v) from congrArg (B (R v) - ·) (hCommute v).symm,
      hForm v]
    simp only [map_add, map_smul, smul_sub]
    abel
  have hContract (v : H.E) : ‖B v‖ ≤ ‖v‖ :=
    (B.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hB)
  have hSlope {z : H.E} (hz : σ*‖z‖ ≤ K*ε) : ‖l • F z‖ ≤ 2*K*ε := by
    simp only [l, norm_smul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, F.norm_map]
    have h := (mul_le_mul_of_nonneg_right ht (norm_nonneg z)).trans hz
    linarith only [h]
  have hCut {v w : H.E} (hw : σ*‖w‖ ≤ K*ε)
      (h : ‖B v - F v - l • F w‖ ≤ 5*K*ε^2) : ‖B v - F v‖ ≤ 7*K*ε := by
    calc
      _ ≤ ‖B v - F v - l • F w‖ + ‖l • F w‖ := by
        simpa only [sub_add_cancel] using norm_add_le (B v - F v - l • F w) (l • F w)
      _ ≤ 5*K*ε^2 + 2*K*ε := add_le_add h (hSlope hw)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (sq_le hε hSmall)
          (mul_nonneg (by norm_num : 0 ≤ (5:ℝ)) hK₀)
        linarith only [h]
  have hAt (v : H.E) (hv : v ∈ A) :
      ‖B v - F v - l • F (x v hv)‖ ≤ 5*K*ε^2 ∧
      ‖B (F v) - F (F v) - l • F (-F (x v hv))‖ ≤ 5*K*ε^2 ∧
      ‖d v‖ ≤ M*ε ∧ ‖d (F v)‖ ≤ M*ε ∧
      ‖d v - j (x v hv)‖ ≤ M*ε^2 := by
    have h₀ := hxTest v hv false
    have h₁ := hxTest v hv true
    have hRemainder : ‖d v - j (x v hv)‖ ≤ M*ε^2 := by
      change ‖(U v - R v) - j (x v hv)‖ ≤ M*ε^2
      rw [sub_sub]
      exact h₀.2.2
    exact ⟨h₀.1, h₁.1, h₀.2.1, h₁.2.1, hRemainder⟩
  have hErrorNorm (v : H.E) (hv : v ∈ A) : ‖e v‖ ≤ 14*K*ε := by
    obtain ⟨h₀, h₁, _, _, _⟩ := hAt v hv
    have hw : σ*‖-F (x v hv)‖ ≤ K*ε := by
      rw [norm_neg, F.norm_map]
      exact hxSize v hv
    rw [hError]
    calc
      _ ≤ ‖B v - F v‖ + ‖B (F v) - F (F v)‖ := hCombo _ _
      _ ≤ 7*K*ε + 7*K*ε := add_le_add (hCut (hxSize v hv) h₀) (hCut hw h₁)
      _ = _ := by ring
  have hOrthF {z : H.E} (hz : ∀ u ∈ A, ⟪u,z⟫_ℂ = 0 ∧ ⟪F u,z⟫_ℂ = 0) :
      ∀ u ∈ A, ⟪u,F z⟫_ℂ = 0 ∧ ⟪F u,F z⟫_ℂ = 0 := by
    intro u hu
    constructor
    · calc
        ⟪u,F z⟫_ℂ = ⟪F (F u),F z⟫_ℂ := by rw [hF]
        _ = ⟪F u,z⟫_ℂ := F.inner_map_map _ _
        _ = 0 := (hz u hu).2
    · rw [F.inner_map_map]
      exact (hz u hu).1
  have hOrthR {z : H.E} (hz : ∀ u ∈ A, ⟪u,z⟫_ℂ = 0 ∧ ⟪F u,z⟫_ℂ = 0)
      (u : H.E) (hu : u ∈ A) : ⟪R u,z⟫_ℂ = 0 ∧ ⟪R (F u),z⟫_ℂ = 0 := by
    obtain ⟨h₀, h₁⟩ := hz u hu
    constructor <;> simp only [hForm, hF, inner_add_left, inner_smul_left, h₀, h₁, mul_zero, add_zero]
  have hZeroth (u v : H.E) (hu : u ∈ A) (hv : v ∈ A) :
      ‖⟪R u,e v⟫_ℂ‖ ≤ 10*K*ε^2 := by
    obtain ⟨h₀, h₁, _, _, _⟩ := hAt v hv
    let r₀ := B v - F v - l • F (x v hv)
    let r₁ := B (F v) - F (F v) - l • F (-F (x v hv))
    have hx := (hOrthR (hxOrth v hv) u hu).1
    have hFx := (hOrthR (hOrthF (hxOrth v hv)) u hu).1
    have hPair : ⟪R u,e v⟫_ℂ = ⟪R u,c₀ • r₀ + c₁ • r₁⟫_ℂ := by
      rw [hError]
      simp only [r₀, r₁, map_neg, hF, inner_add_right, inner_smul_right, inner_sub_right,
        inner_neg_right, hx, hFx, neg_zero, mul_zero, sub_zero]
    rw [hPair]
    have hRu : ‖R u‖ ≤ 1 := (R.norm_map u).trans_le (hUnit u hu)
    calc
      _ ≤ ‖R u‖ * ‖c₀ • r₀ + c₁ • r₁‖ := norm_inner_le_norm _ _
      _ ≤ ‖c₀ • r₀ + c₁ • r₁‖ := mul_le_of_le_one_left (norm_nonneg _) hRu
      _ ≤ ‖r₀‖ + ‖r₁‖ := hCombo _ _
      _ ≤ 5*K*ε^2 + 5*K*ε^2 := add_le_add h₀ h₁
      _ = _ := by ring
  have hLinear (u v : H.E) (hu : u ∈ A) (hv : v ∈ A) :
      ‖⟪R (F u), d v⟫_ℂ‖ ≤ M*ε^2 := by
    have hx := (hOrthR (hxOrth v hv) u hu).2
    have hFx := (hOrthR (hOrthF (hxOrth v hv)) u hu).2
    have hPair : ⟪R (F u), j (x v hv)⟫_ℂ = 0 := by
      simp only [j, stationPulsePlus, stationPulseMinus, inner_sub_right, inner_add_right,
        inner_smul_right, hx, hFx, add_zero, sub_zero, mul_zero]
    have hRu : ‖R (F u)‖ ≤ 1 := by rw [R.norm_map, F.norm_map]; exact hUnit u hu
    calc
      _ = ‖⟪R (F u), d v - j (x v hv)⟫_ℂ‖ := by
        have hSub : ⟪R (F u), d v - j (x v hv)⟫_ℂ = ⟪R (F u), d v⟫_ℂ := by
          simp only [inner_sub_right, hPair, sub_zero]
        rw [hSub]
      _ ≤ ‖R (F u)‖ * ‖d v - j (x v hv)‖ := norm_inner_le_norm _ _
      _ ≤ ‖d v - j (x v hv)‖ := mul_le_of_le_one_left (norm_nonneg _) hRu
      _ ≤ _ := (hAt v hv).2.2.2.2
  have hMixed (u v : H.E) (hu : u ∈ A) (hv : v ∈ A) :
      ‖⟪B (R u),d v⟫_ℂ‖ ≤ (M + 14*K*M)*ε^2 := by
    have hSplit : B (R u) = R (F u) + e u := by dsimp only [e]; abel
    rw [hSplit, inner_add_left]
    calc
      _ ≤ ‖⟪R (F u),d v⟫_ℂ‖ + ‖⟪e u,d v⟫_ℂ‖ := norm_add_le _ _
      _ ≤ M*ε^2 + ‖e u‖ * ‖d v‖ :=
        add_le_add (hLinear u v hu hv) (norm_inner_le_norm _ _)
      _ ≤ M*ε^2 + (14*K*ε)*(M*ε) := add_le_add le_rfl
        (mul_le_mul (hErrorNorm u hu) (hAt v hv).2.2.1 (norm_nonneg _) (by positivity))
      _ = _ := by ring
  intro v hv
  refine ⟨?_, ?_⟩
  · rw [← U.norm_map (U.symm (B (U v)) - F v), map_sub, U.apply_symm_apply]
    have hSplit : B (U v) - U (F v) = B (d v) + e v - d (F v) := by
      simp only [d, e, map_sub]
      abel
    rw [hSplit]
    calc
      _ ≤ ‖B (d v) + e v‖ + ‖d (F v)‖ := norm_sub_le _ _
      _ ≤ ‖B (d v)‖ + ‖e v‖ + ‖d (F v)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ M*ε + 14*K*ε + M*ε := add_le_add
        (add_le_add ((hContract _).trans (hAt v hv).2.2.1) (hErrorNorm v hv))
        (hAt v hv).2.2.2.1
      _ = (2*M + 14*K)*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hε
  · intro u hu
    have hU (z : H.E) : U z = R z + d z := by dsimp only [d]; abel
    have hBv : B (R v) = R (F v) + e v := by dsimp only [e]; abel
    have hExpand : ⟪U u,B (U v)⟫_ℂ - ⟪u,F v⟫_ℂ =
        ⟪R u,e v⟫_ℂ + ⟪B (R u),d v⟫_ℂ + ⟪d u,B (R v)⟫_ℂ +
          ⟪d u,B (d v)⟫_ℂ := by
      have hAdj : ⟪R u,B (d v)⟫_ℂ = ⟪B (R u),d v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hBself]
      rw [hU u, hU v, map_add, inner_add_left, inner_add_right, inner_add_right,
        hAdj, hBv, inner_add_right, R.inner_map_map]
      rw [← hBv]
      abel
    have hLast : ‖⟪d u,B (d v)⟫_ℂ‖ ≤ M^2*ε^2 := by
      calc
        _ ≤ ‖d u‖ * ‖B (d v)‖ := norm_inner_le_norm _ _
        _ ≤ (M*ε)*(M*ε) := mul_le_mul (hAt u hu).2.2.1
          ((hContract _).trans (hAt v hv).2.2.1) (norm_nonneg _) (mul_nonneg hM hε)
        _ = _ := by ring
    have hMixed' : ‖⟪d u,B (R v)⟫_ℂ‖ ≤ (M + 14*K*M)*ε^2 := by
      rw [norm_inner_symm (𝕜 := ℂ) (d u) (B (R v))]
      exact hMixed v u hv hu
    rw [hExpand]
    calc
      _ ≤ ‖⟪R u,e v⟫_ℂ‖ + ‖⟪B (R u),d v⟫_ℂ‖ + ‖⟪d u,B (R v)⟫_ℂ‖ +
          ‖⟪d u,B (d v)⟫_ℂ‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ 10*K*ε^2 + (M + 14*K*M)*ε^2 + (M + 14*K*M)*ε^2 + M^2*ε^2 :=
        add_le_add (add_le_add (add_le_add (hZeroth u v hu hv) (hMixed u v hu hv)) hMixed') hLast
      _ ≤ C*ε^2 := by
        dsimp only [C]
        nlinarith only [mul_nonneg hK₀ (sq_nonneg ε)]

end QG.Scalar.Measurements.Stations
