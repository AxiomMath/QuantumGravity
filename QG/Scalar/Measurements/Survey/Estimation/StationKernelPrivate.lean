import QG.Scalar.Measurements.Survey.Estimation.StationKernelErasure

/-! The finite amplified replacement estimate under the outer code. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows QG.Recognition

set_option autoImplicit false

private theorem stationKernelPrivate_form {ι α β : Type}
    [Fintype ι] [Fintype α] [Fintype β] (e : α ≃ β)
    (T : ι → ι → Op (Register α)) (w : ι → (Register α).E) {C : ℝ}
    (hT : StationFormBound (fun i j a b =>
      ⟪ket (e.symm a), T i j (ket (e.symm b))⟫_ℂ) C) :
    ‖∑ i, ∑ j, ⟪w i, T i j (w j)⟫_ℂ‖ ≤ C * ∑ i, ‖w i‖^2 := by
  let coeff (i : ι) (a : β) := w i (e.symm a)
  have hBasis (i : ι) : (∑ a : β, coeff i a • ket (e.symm a)) = w i := by
    exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans (register_sum_kets (w i))
  have hEntry (i j : ι) :
      ⟪w i, T i j (w j)⟫_ℂ = ∑ a, ∑ b, conj (coeff i a) *
        ⟪ket (e.symm a), T i j (ket (e.symm b))⟫_ℂ * coeff j b := by
    conv_lhs => rw [← hBasis i, ← hBasis j]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hNorm (i : ι) : (∑ a : β, ‖coeff i a‖^2) = ‖w i‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  have hBound := hT coeff coeff
  simp_rw [hNorm] at hBound
  rw [mul_assoc, Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖w i‖)] at hBound
  simpa only [hEntry] using hBound

/-- Fixed-input replacement changes any normalized finite amplified readout by at most twice the tail bound. -/
theorem stationKernelPrivate {N : ℕ} {k : Scale N} {C₅ : Encoder} (E : Code k C₅)
    {β : Type} [Fintype β] (g h : Fin k.s → StationBandBits k → StationBandBits k → β → β → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hOne : δ ≤ 1)
    (hh : ∀ j, StationKernelBound (h j) 1)
    (hd : ∀ j, StationKernelBound (fun a b y z => g j a b y z - h j a b y z) δ)
    (hRep : ∀ j y z, ∃ c : ℂ, ∀ a b, h j a b y z = if a = b then c else 0)
    (A : (Fin k.s → β) → (Fin k.s → β) → Op (Logical k))
    (hA : ∀ y z, ∀ i j : k.Places → Shares.String k.s, ⟪ket i, A y z (ket j)⟫_ℂ =
      ∏ l, g l (stationBandBits k i l) (stationBandBits k j l) (y l) (z l))
    {n : ℕ} (X : Fin n → Fin n → (Fin k.s → β) → (Fin k.s → β) → ℂ)
    (hX : StationFormBound X 1)
    (v : Fin n → k.Message.E) (hv : ∑ i, ‖v i‖^2 = 1)
    (u : k.Message.E) (hu : ‖u‖ = 1) :
    let B := fun i j => isometry (tensorRegisterIso E.outer) (∑ y, ∑ z, X i j y z • A y z)
    ‖(∑ i, ∑ j, ⟪v i,B i j (v j)⟫_ℂ) -
      (∑ i, ∑ j, ⟪v i, (⟪u,B i j u⟫_ℂ • (1 : Op k.Message)) (v j)⟫_ℂ)‖ ≤
      2*(2^k.s * δ^(k.s/80+1)) := by
  let e := stationBandBits k
  let ε := (2 : ℝ)^k.s * δ^(k.s/80+1)
  let V : Iso k.Message (Logical k) := tensorRegisterIso E.outer
  let compress := sandwich V.toContinuousLinearMap
  obtain ⟨R, hR, hCompressed⟩ := stationKernelErasure E g h hδ hOne hh hd hRep
  let T (i j : Fin n) : Op (Logical k) := ∑ y, ∑ z, X i j y z • R y z
  let tail (i j : Fin n) := compress (T i j)
  let B (i j : Fin n) := compress (∑ y, ∑ z, X i j y z • A y z)
  let read (w : Fin n → k.Message.E) (M : Fin n → Fin n → Op k.Message) :=
    ∑ i, ∑ j, ⟪w i, M i j (w j)⟫_ℂ
  let replace (M : Fin n → Fin n → Op k.Message) (i j : Fin n) :=
    ⟪u, M i j u⟫_ℂ • (1 : Op k.Message)
  have hEntry (i j : Fin n) (a b : Fin k.s → StationBandBits k) :
      ⟪ket (e.symm a), T i j (ket (e.symm b))⟫_ℂ =
        ∑ y, ∑ z, X i j y z * ⟪ket (e.symm a), R y z (ket (e.symm b))⟫_ℂ := by
    simp only [T, sum_apply, smul_apply, inner_sum, inner_smul_right]
  have hForm : StationFormBound (fun i j a b =>
      ⟪ket (e.symm a), T i j (ket (e.symm b))⟫_ℂ) ε := by
    simpa only [hEntry, mul_one] using @hR (Fin n) _ X 1 zero_le_one hX
  have hTail (w : Fin n → k.Message.E) : ‖read w tail‖ ≤ ε * ∑ i, ‖w i‖^2 := by
    have hRead (i j : Fin n) : ⟪w i, tail i j (w j)⟫_ℂ = ⟪V (w i), T i j (V (w j))⟫_ℂ :=
      sandwichEntry V.toContinuousLinearMap (T i j) (w i) (w j)
    simpa only [read, hRead, LinearIsometry.norm_map] using
      stationKernelPrivate_form e T (fun i => V (w i)) hForm
  choose c hc using fun y z => hCompressed y z (A y z) (hA y z)
  have hScalar (y z : Fin k.s → β) :
      compress (A y z) = compress (R y z) + c y z • (1 : Op k.Message) := by
    have h := hc y z
    change compress (A y z - R y z) = _ at h
    rw [map_sub] at h
    exact sub_eq_iff_eq_add'.mp h
  let scalar (i j : Fin n) := ∑ y, ∑ z, X i j y z * c y z
  have hB (i j : Fin n) : B i j = tail i j + scalar i j • (1 : Op k.Message) := by
    simp only [B, tail, T, scalar, map_sum, map_smul, hScalar, smul_add, smul_smul,
      Finset.sum_add_distrib, Finset.sum_smul]
  have hUnit : ⟪u, u⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hu]
  have hCancel (i j : Fin n) :
      ⟪v i, B i j (v j)⟫_ℂ - ⟪v i, replace B i j (v j)⟫_ℂ =
        ⟪v i, tail i j (v j)⟫_ℂ - ⟪v i, replace tail i j (v j)⟫_ℂ := by
    simp only [replace, hB, add_apply, smul_apply, one_apply_eq_self, inner_add_right,
      inner_smul_right, hUnit, mul_one]
    ring
  have hDifference : read v B - read v (replace B) = read v tail - read v (replace tail) := by
    simp only [read, ← Finset.sum_sub_distrib, hCancel]
  let w (a : k.Data) (i : Fin n) := (v i) a • u
  have hMass : (∑ a : k.Data, ∑ i, ‖w a i‖^2) = 1 := by
    calc
      _ = ∑ a : k.Data, ∑ i, ‖(v i) a‖^2 := by simp only [w, norm_smul, hu, mul_one]
      _ = ∑ i, ∑ a : k.Data, ‖(v i) a‖^2 := Finset.sum_comm
      _ = 1 := by simpa only [EuclideanSpace.norm_sq_eq] using hv
  have hPair (i j : Fin n) :
      ⟪v i, replace tail i j (v j)⟫_ℂ = ∑ a : k.Data, ⟪w a i, tail i j (w a j)⟫_ℂ := by
    simp only [replace, smul_apply, one_apply_eq_self, inner_smul_right]
    rw [EuclideanSpace.inner_eq_star_dotProduct (v i) (v j), dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [w, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, Pi.star_apply]
    ring
  have hReplace : read v (replace tail) = ∑ a : k.Data, read (w a) tail := by
    simp only [read, hPair]
    calc
      (∑ i, ∑ j, ∑ a : k.Data, ⟪w a i, tail i j (w a j)⟫_ℂ) =
          ∑ i, ∑ a : k.Data, ∑ j, ⟪w a i, tail i j (w a j)⟫_ℂ :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hReplaceBound : ‖read v (replace tail)‖ ≤ ε := by
    rw [hReplace]
    calc
      _ ≤ ∑ a : k.Data, ‖read (w a) tail‖ := norm_sum_le _ _
      _ ≤ ∑ a : k.Data, ε * ∑ i, ‖w a i‖^2 := Finset.sum_le_sum fun a _ => hTail (w a)
      _ = ε := by rw [← Finset.mul_sum, hMass, mul_one]
  change ‖read v B - read v (replace B)‖ ≤ 2 * ε
  rw [hDifference]
  calc
    _ ≤ ‖read v tail‖ + ‖read v (replace tail)‖ := norm_sub_le _ _
    _ ≤ ε + ε := add_le_add (by simpa only [hv, mul_one] using hTail v) hReplaceBound
    _ = _ := (two_mul ε).symm

end QG.Scalar.Measurements.Stations
