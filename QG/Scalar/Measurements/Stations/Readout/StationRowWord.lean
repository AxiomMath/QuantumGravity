import QG.Scalar.Measurements.Stations.Readout.StationRowList
import QG.Scalar.Measurements.Stations.Readout.StationRowTotalStep

/-! The chronological product on the joint station coordinates. -/

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private pulseSharpMul from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private stationRowRestrict_eq_mul stationRowRestriction_stockSharp
  from QG.Scalar.Measurements.Stations.Readout.StationRowRestriction
open private rowTotalStep_sharpOne
  from QG.Scalar.Measurements.Stations.Readout.StationRowTotalStep

set_option autoImplicit false

variable {α β γ κ Row : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]

private theorem rowWord_restrict_gram (H : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (e : κ → β) (he : Function.Injective e) (hH : symplecticAdjoint H * H = 1) :
    symplecticAdjoint (stationRowRestrict H e) * stationRowRestrict H e = 1 := by
  let E := stationStockAxes e
  rw [stationRowRestrict_eq_mul, pulseSharpMul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (symplecticAdjoint H), hH, Matrix.one_mul, stationRowRestriction_stockSharp]
  let f (j : AxisIndex κ) : AxisIndex β := (e j.1,j.2)
  have hf : Function.Injective f := by
    intro j k hjk
    exact Prod.ext (he (congrArg Prod.fst hjk))
      (congrArg (fun p : AxisIndex β => p.2) hjk)
  change Eᵀ * E = 1
  ext j k
  rw [Matrix.mul_apply]
  change (∑ i : AxisIndex β, (if i = f j then (1:ℝ) else 0) *
    (if i = f k then 1 else 0)) = _
  simp [Matrix.one_apply, hf.eq_iff, (eq_comm : k = j ↔ j = k)]

private def rowWord_step (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
    (H : Matrix (AxisIndex α) (AxisIndex β) ℝ) (ports : Row → Finset β)
    (R : Matrix (AxisIndex γ) (AxisIndex γ) ℝ) (i : Row) :=
  let e := fun j : ↥(ports i) => j.val
  let D := X * stationRowRestrict H e - stationRowRestrict Z e
  R * (1 - D * symplecticAdjoint D)

private theorem rowWord_total (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
    (H : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hX : symplecticAdjoint X * X = 1) (hZ : symplecticAdjoint Z * Z = 1)
    (hXZ : symplecticAdjoint X * Z = 0)
    (ports : Row → Finset β) (l : List Row) (r : β → ℕ)
    (hr : ∀ (n : Fin l.length) j, j ∈ ports (l.get n) ↔ r j = n.val)
    (P : ℕ → Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (hp : ∀ n ≤ l.length, P n = (l.take n).foldl (fun R i =>
      let e := fun j : ↥(ports i) => j.val
      let D := stationRowRestrict H e
      R + (stationRowRestrict Z e - R*D)*symplecticAdjoint D) X) :
    stationRowTotal X Z (P l.length) (stationRowPorts H r P) r l.length =
      l.foldl (rowWord_step X Z H ports) 1 := by
  have hPrefix (n : ℕ) (hn : n ≤ l.length) :
      stationRowTotal X Z (P n) (stationRowPorts H r P) r n =
        (l.take n).foldl (rowWord_step X Z H ports) 1 := by
    induction n with
    | zero =>
      have hp0 : P 0 = X := hp 0 (Nat.zero_le _)
      simp [hp0, stationRowTotal]
    | succ n ih =>
      have hlt : n < l.length := Nat.lt_of_succ_le hn
      let i := l[n]
      let e := fun j : ↥(ports i) => j.val
      have he : Function.Injective e := Subtype.val_injective
      have hDate (j : β) : j ∈ Set.range e ↔ r j = n := by
        have hSupport : j ∈ Set.range e ↔ j ∈ ports i :=
          ⟨fun ⟨p, hp⟩ => hp ▸ p.property, fun hj => ⟨⟨j, hj⟩, rfl⟩⟩
        exact hSupport.trans (hr ⟨n,hlt⟩ j)
      have hStep : P (n+1) = P n + (stationRowRestrict Z e - P n * stationRowRestrict H e) *
          symplecticAdjoint (stationRowRestrict H e) := by
        rw [hp (n+1) hn, hp n hlt.le]
        simp only [List.take_succ_eq_append_getElem hlt, List.foldl_append,
          List.foldl_cons, List.foldl_nil, e, i]
      rw [stationRowTotal_step X Z H r P n hX hZ hXZ e he hDate hStep, ih hlt.le]
      simp only [List.take_succ_eq_append_getElem hlt, List.foldl_append,
        List.foldl_cons, List.foldl_nil, rowWord_step, e, i]
  simpa only [List.take_of_length_le le_rfl] using hPrefix l.length le_rfl

private theorem rowWord_fold_canonical (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
    (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
    (H : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hX : symplecticAdjoint X * X = 1) (hZ : symplecticAdjoint Z * Z = 1)
    (hXZ : symplecticAdjoint X * Z = 0) (ports : Row → Finset β) (l : List Row)
    (hH : ∀ i ∈ l, let B := stationRowRestrict H (fun j : ↥(ports i) => j.val)
      symplecticAdjoint B * B = 1)
    (R : Matrix (AxisIndex γ) (AxisIndex γ) ℝ)
    (hR : symplecticAdjoint R * R = 1) :
    let V := l.foldl (rowWord_step X Z H ports) R
    symplecticAdjoint V * V = 1 := by
  induction l generalizing R with
  | nil => exact hR
  | cons i l ih =>
    let e := fun j : ↥(ports i) => j.val
    have he : Function.Injective e := Subtype.val_injective
    have hZe := rowWord_restrict_gram Z e he hZ
    have hXZe : symplecticAdjoint X * stationRowRestrict Z e = 0 := by
      rw [stationRowRestrict_eq_mul, ← Matrix.mul_assoc, hXZ, Matrix.zero_mul]
    let D := X * stationRowRestrict H e - stationRowRestrict Z e
    let W := (1 - D * symplecticAdjoint D)
    have hSwap : symplecticAdjoint W = W ∧ W * W = 1 := by
      refine stationRowSwap_symplectic X (stationRowRestrict Z e) (stationRowRestrict H e)
        hX hZe hXZe ?_
      have h := hH i (List.mem_cons_self ..)
      dsimp only at h
      convert h using 1
      ext a b
      simp [Matrix.one_apply]
    have hRW : symplecticAdjoint (R * W) * (R * W) = 1 := by
      rw [pulseSharpMul, Matrix.mul_assoc, ← Matrix.mul_assoc (symplecticAdjoint R),
        hR, Matrix.one_mul, hSwap.1, hSwap.2]
    exact ih (fun j hj => hH j (List.mem_cons_of_mem i hj)) _ hRW

/-- Norm stability and the exact symplectic identities for the literal row word. -/
theorem stationRowWord {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {α β γ Row : Type} [Fintype α] [Fintype β] [Fintype γ]
      (X : Matrix (AxisIndex γ) (AxisIndex α) ℝ)
      (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
      (A G : Matrix (AxisIndex α) (AxisIndex β) ℝ),
    symplecticAdjoint X * X = 1 → symplecticAdjoint Z * Z = 1 →
    symplecticAdjoint X * Z = 0 → symplecticAdjoint A * A = 1 →
    ‖X‖ ≤ M → ‖Z‖ ≤ M → ‖A‖ ≤ M → ‖G‖ ≤ M →
    ∀ (ports : Row → Finset β) (l : List Row) (k : ℕ),
    l.Pairwise (fun i j => Disjoint (ports i) (ports j)) → l.length+1 ≤ 2^k →
    (∀ i ∈ l, let H := stationRowRestrict G (fun j : ↥(ports i) => j.val)
       symplecticAdjoint H * H = 1) →
    ∀ {δ ν : ℝ}, ‖G-A‖ ≤ δ → δ ≤ ν → (k:ℝ)*(2*M*δ) ≤ ν → ν ≤ 1/2 →
    let word := fun (H : Matrix (AxisIndex α) (AxisIndex β) ℝ) =>
      l.foldl (fun R i =>
        let e := fun j : ↥(ports i) => j.val
        let D := X * stationRowRestrict H e - stationRowRestrict Z e
        R * (1 - D * symplecticAdjoint D)) 1
    let V := word G
    let W := word A
    symplecticAdjoint V * V = 1 ∧ symplecticAdjoint W * W = 1 ∧
      ‖V‖ ≤ C ∧ ‖W‖ ≤ C ∧ ‖V-W‖ ≤ C*ν ∧
      stationHilbertSchmidt (V-W) ≤ C*stationHilbertSchmidt (G-A) := by
  obtain ⟨C, hC, hTotal⟩ := stationRowTotal_bound hM
  refine ⟨C, hC, ?_⟩
  intro α β γ Row _ _ _ X Z A G hX hZ hXZ hA hx hz ha hg ports l k hd hLen hG δ ν hδ hδν hk hν word V W
  obtain ⟨r, hr, hDate, _, hList⟩ := stationRowListPath ports l hd
  obtain ⟨P, hPathP, hp⟩ := hList G Z X
  obtain ⟨F, hPathF, hf⟩ := hList A Z X
  have hp0 : P 0 = X := hp 0 (Nat.zero_le _)
  have hf0 : F 0 = X := hf 0 (Nat.zero_le _)
  have hV : stationRowTotal X Z (P l.length) (stationRowPorts G r P) r l.length = V :=
    rowWord_total X Z G hX hZ hXZ ports l r hDate P hp
  have hW : stationRowTotal X Z (F l.length) (stationRowPorts A r F) r l.length = W :=
    rowWord_total X Z A hX hZ hXZ ports l r hDate F hf
  let Q := X + (Z-X*A) *
    Matrix.diagonal (fun i : AxisIndex β => if r i.1 < l.length then (1:ℝ) else 0) *
    symplecticAdjoint A
  let W₀ := stationRowTotal X Z Q (X*A) r l.length
  have hW₀ : W = W₀ := by
    obtain ⟨_, _, hOp, _⟩ :=
      hTotal A A Z hA ha ha hz r (l.length+1) k hr hLen
        (δ := 0) (ν := 0) (by simp) le_rfl (by simp) (by norm_num)
        F (by rwa [hf0]) hPathF l.length (Nat.le_succ _)
    have hZero : ‖W-W₀‖ ≤ 0 := by
      simpa only [hf0, hW, Q, W₀, mul_zero] using hOp
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hZero (norm_nonneg _)))
  have hId : symplecticAdjoint (1 : Matrix (AxisIndex γ) (AxisIndex γ) ℝ) * 1 = 1 := by
    rw [rowTotalStep_sharpOne, one_mul]
  have hCanonA (i : Row) (_ : i ∈ l) :
      let B := stationRowRestrict A (fun j : ↥(ports i) => j.val)
      symplecticAdjoint B * B = 1 := by
    dsimp only
    convert rowWord_restrict_gram A (fun j : ↥(ports i) => j.val)
      Subtype.val_injective hA using 1
    ext a b
    simp [Matrix.one_apply]
  refine ⟨rowWord_fold_canonical X Z G hX hZ hXZ ports l hG 1 hId,
    rowWord_fold_canonical X Z A hX hZ hXZ ports l hCanonA 1 hId, ?_⟩
  have hBounds := hTotal A G Z hA ha hg hz r (l.length+1) k hr hLen hδ hδν hk hν
    P (by rwa [hp0]) hPathP l.length (Nat.le_succ _)
  simpa only [hp0, hV, Q, W₀, ← hW₀] using hBounds

end QG.Scalar.Measurements.Stations
