import QG.Scalar.Measurements.Stations.Writing.StationCountWaited
import QG.Scalar.Measurements.Stations.Readout.StationRowIdealPorts

/-! Joint field and weak count coordinates of a literal waited word. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags QG.Boson MeasureTheory
open scoped Classical Matrix

namespace QG.Scalar.Measurements.Stations

open private pulseSharpMul pulseSharpSub pulseSharpSharp
  from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint
open private stationRowRestrict_eq_mul stationRowRestriction_stockSharp
  from QG.Scalar.Measurements.Stations.Readout.StationRowRestriction
open private rowWord_restrict_gram from QG.Scalar.Measurements.Stations.Readout.StationRowWord
open private rowTotalStep_sharpZero from QG.Scalar.Measurements.Stations.Readout.StationRowTotalStep

set_option autoImplicit false

variable {α β ι Row : Type} [Fintype α] [Fintype β] [Fintype ι]

private def waitedWord_swap (X : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (Z₀ : Matrix (AxisIndex α) (AxisIndex ι) ℝ)
    (G : Matrix (AxisIndex β) (AxisIndex ι) ℝ) (I : Finset ι) :=
  let e := fun i : ↥I => i.val
  let D := X * stationRowRestrict G e - stationRowRestrict Z₀ e
  1 - D * symplecticAdjoint D

private theorem waitedWord_restrict_disjoint (Z₀ : Matrix (AxisIndex α) (AxisIndex ι) ℝ)
    (hZ : symplecticAdjoint Z₀ * Z₀ = 1) {I I' : Finset ι} (apart : Disjoint I I') :
    symplecticAdjoint (stationRowRestrict Z₀ (fun i : ↥I => i.val)) *
      stationRowRestrict Z₀ (fun i : ↥I' => i.val) = 0 := by
  let E := stationStockAxes (fun i : ↥I => i.val)
  let E' := stationStockAxes (fun i : ↥I' => i.val)
  simp only [stationRowRestrict_eq_mul, pulseSharpMul, Matrix.mul_assoc]
  change symplecticAdjoint E * (symplecticAdjoint Z₀ * (Z₀ * E')) = 0
  rw [← Matrix.mul_assoc (symplecticAdjoint Z₀), hZ, Matrix.one_mul,
    stationRowRestriction_stockSharp]
  ext i j
  rw [Matrix.mul_apply]
  change (∑ a : AxisIndex ι,
      (if a = (i.1.val,i.2) then (1:ℝ) else 0) *
      (if a = (j.1.val,j.2) then 1 else 0)) = 0
  have hne : j.1.val ≠ i.1.val := by
    intro h
    apply (Finset.disjoint_left.mp apart i.1.property)
    rw [← h]
    exact j.1.property
  simp [hne]

private theorem waitedWord_swap_axes (X : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (Z₀ : Matrix (AxisIndex α) (AxisIndex ι) ℝ)
    (G : Matrix (AxisIndex β) (AxisIndex ι) ℝ)
    (hX : symplecticAdjoint X * X = 1) (hZ : symplecticAdjoint Z₀ * Z₀ = 1)
    (hXZ : symplecticAdjoint X * Z₀ = 0) (I : Finset ι) :
    let e := fun j : ↥I => j.val
    let A := stationRowRestrict G e
    let U := stationRowRestrict Z₀ e
    let W := waitedWord_swap X Z₀ G I
    W * X = X + (U - X*A) * symplecticAdjoint A ∧
      W * U = X*A ∧
      ∀ I' : Finset ι, Disjoint I I' →
        W * stationRowRestrict Z₀ (fun j : ↥I' => j.val) =
          stationRowRestrict Z₀ (fun j : ↥I' => j.val) := by
  intro e A U W
  let D := X*A-U
  have hWU : W = 1 - D * symplecticAdjoint D := rfl
  have hOrth {J : Finset ι} :
      symplecticAdjoint X * stationRowRestrict Z₀ (fun j : ↥J => j.val) = 0 := by
    rw [stationRowRestrict_eq_mul, ← Matrix.mul_assoc, hXZ, Matrix.zero_mul]
  have hXU : symplecticAdjoint X * U = 0 := hOrth
  have hUX : symplecticAdjoint U * X = 0 := by
    simpa only [pulseSharpMul, pulseSharpSharp, rowTotalStep_sharpZero] using
      congrArg symplecticAdjoint hXU
  have hU := rowWord_restrict_gram Z₀ e Subtype.val_injective hZ
  have hD : symplecticAdjoint D =
      symplecticAdjoint A * symplecticAdjoint X - symplecticAdjoint U := by
    simp only [D, pulseSharpSub, pulseSharpMul]
  have hDX : symplecticAdjoint D * X = symplecticAdjoint A := by
    rw [hD, Matrix.sub_mul, Matrix.mul_assoc, hX, Matrix.mul_one, hUX, sub_zero]
  have hDU : symplecticAdjoint D * U = -1 := by
    rw [hD, Matrix.sub_mul, Matrix.mul_assoc, hXU, Matrix.mul_zero, hU, zero_sub]
    ext a b
    simp [Matrix.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hWU, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hDX]
    simp only [D, Matrix.sub_mul]
    abel
  · rw [hWU, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hDU, Matrix.mul_neg,
      Matrix.mul_one, sub_neg_eq_add]
    dsimp only [D]
    abel
  · intro I' apart
    let U' := stationRowRestrict Z₀ (fun j : ↥I' => j.val)
    have hUU' : symplecticAdjoint U * U' = 0 := waitedWord_restrict_disjoint Z₀ hZ apart
    have hDU' : symplecticAdjoint D * U' = 0 := by
      rw [hD, Matrix.sub_mul, Matrix.mul_assoc, show symplecticAdjoint X * U' = 0 from hOrth,
        Matrix.mul_zero, hUU', sub_zero]
    change W * U' = U'
    rw [hWU, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hDU', Matrix.mul_zero, sub_zero]

private theorem waitedWord_fold_mul (X : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (Z₀ : Matrix (AxisIndex α) (AxisIndex ι) ℝ)
    (G : Matrix (AxisIndex β) (AxisIndex ι) ℝ) (ports : Row → Finset ι)
    (l : List Row) (P : Matrix (AxisIndex α) (AxisIndex α) ℝ) :
    l.foldl (fun Q i => Q * waitedWord_swap X Z₀ G (ports i)) P =
      P * stationRowExchangeWord X Z₀ G ports l := by
  induction l generalizing P with
  | nil => simp [stationRowExchangeWord]
  | cons i l ih =>
    let W := waitedWord_swap X Z₀ G (ports i)
    change l.foldl (fun Q j => Q * waitedWord_swap X Z₀ G (ports j)) (P*W) =
      P * l.foldl (fun Q j => Q * waitedWord_swap X Z₀ G (ports j)) (1*W)
    rw [one_mul, ih (P*W), ih W, Matrix.mul_assoc]

private theorem waitedWord_tail_fix (X : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (Z₀ : Matrix (AxisIndex α) (AxisIndex ι) ℝ)
    (G : Matrix (AxisIndex β) (AxisIndex ι) ℝ)
    (hX : symplecticAdjoint X * X = 1) (hZ : symplecticAdjoint Z₀ * Z₀ = 1)
    (hXZ : symplecticAdjoint X * Z₀ = 0) (ports : Row → Finset ι)
    (I : Finset ι) (l : List Row) (apart : ∀ i ∈ l, Disjoint (ports i) I) :
    stationRowExchangeWord X Z₀ G ports l * stationRowRestrict Z₀ (fun j : ↥I => j.val) =
      stationRowRestrict Z₀ (fun j : ↥I => j.val) := by
  let B := stationRowRestrict Z₀ (fun j : ↥I => j.val)
  induction l with
  | nil => simp [stationRowExchangeWord]
  | cons i l ih =>
    let W := waitedWord_swap X Z₀ G (ports i)
    change l.foldl (fun Q j => Q * waitedWord_swap X Z₀ G (ports j)) (1*W) * B = B
    rw [one_mul, waitedWord_fold_mul, Matrix.mul_assoc,
      ih (fun j hj => apart j (List.mem_cons_of_mem _ hj))]
    exact (waitedWord_swap_axes X Z₀ G hX hZ hXZ (ports i)).2.2 I
      (apart i (List.mem_cons_self ..))

/-- The assembled waited word carries the field and tested outgoing ports in
the same joint matrix coordinates. -/
theorem stationWaitedWord {c : Constants} {x : Realized c} {w : Field x}
    {α β ι Key Row : Type} [Fintype α] [Fintype β] [Fintype ι] {lab : Apparatus x}
    {R : Columns lab.equipment (StationNumberLabel ι Key)}
    {L : ℝ} {K H D Y Z : Hilbert}
    (J : Split lab.H K Y) (Q : Split x.H H Y) (B : Split lab.equipment D Y)
    (hQ : ∀ X, Q.left.pull X = J.left.pull (lab.split.left.pull X))
    (hB : ∀ X, B.left.pull X = J.left.pull (lab.split.right.pull X))
    (sectors : Sectors x.H) (hs : x.F = sectors.fock c.hbar)
    (f : AxisIndex β → Amp) (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (wait : StationPulseWait lab R L) (ports : Row → Finset ι)
    (X : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (Z₀ : Matrix (AxisIndex α) (AxisIndex ι) ℝ)
    (G : Matrix (AxisIndex β) (AxisIndex ι) ℝ)
    (hX : symplecticAdjoint X * X = 1) (hZ : symplecticAdjoint Z₀ * Z₀ = 1)
    (hXZ : symplecticAdjoint X * Z₀ = 0)
    (F : Row → Unitary Y Y) (l : List Row) (hd : l.Pairwise (fun i j => Disjoint (ports i) (ports j)))
    (hStep : ∀ j ∈ l, ∃ (T : OscFrame w ι) (g : ℝ → AxisIndex ↥(ports j) → Amp)
        (U : Return lab T (ports j) g) (key : Key) (W : Unitary lab.H lab.H)
        (O : Op lab.H) (cap : ℕ) (a t : ℝ),
      StationPulseRow (lab := lab) T R (ports j) key W O cap ∧
      Shift (fun i => g 0 (i,false)) (fun i => g 0 (i,true)) ∧
      (∀ k, g 0 k =ᵐ[volume] ∑ i, G i (k.1.val,k.2) • f i) ∧ F j = stationWaitedExchange J U W L a t)
    {E : Submodule ℂ Z.E} {S : AxisIndex α → Module.End ℂ Z.E}
    (V : Unitary Z Y) (P : Matrix (AxisIndex α) (AxisIndex α) ℝ)
    (hF : StationFieldAxes (x := x) Q f E S V (P*X))
    (hP : ∀ j ∈ l, StationPortAxes R B (ports j) E S V
      (P * stationRowRestrict Z₀ (fun i : ↥(ports j) => i.val))) :
    let V' := l.foldl (fun v j => v.trans (F j)) V
    let P' := P * stationRowExchangeWord X Z₀ G ports l
    StationFieldAxes (x := x) Q f E S V' (P'*X) ∧
    ∀ j ∈ l, StationCountAxes R B (ports j) E S V'
      (P' * stationRowRestrict Z₀ (fun i : ↥(ports j) => i.val)) := by
  let Ready (j : Row) : Prop :=
    ∃ (T : OscFrame w ι) (g : ℝ → AxisIndex ↥(ports j) → Amp)
        (U : Return lab T (ports j) g) (key : Key) (W : Unitary lab.H lab.H)
        (O : Op lab.H) (cap : ℕ) (a t : ℝ),
      StationPulseRow (lab := lab) T R (ports j) key W O cap ∧
      Shift (fun i => g 0 (i,false)) (fun i => g 0 (i,true)) ∧
      (∀ k, g 0 k =ᵐ[volume] ∑ i, G i (k.1.val,k.2) • f i) ∧ F j = stationWaitedExchange J U W L a t
  have hReady : ∀ j ∈ l, Ready j := hStep
  clear hStep
  have hCountTail (I : Finset ι) (l₀ : List Row)
      (hr : ∀ j ∈ l₀, Ready j) (ha : ∀ j ∈ l₀, Disjoint (ports j) I)
      (U₀ : Unitary Z Y) (C : Matrix (AxisIndex α) (AxisIndex ↥I) ℝ)
      (hC : StationCountAxes R B I E S U₀ C) :
      StationCountAxes R B I E S (l₀.foldl (fun v j => v.trans (F j)) U₀) C := by
    induction l₀ generalizing U₀ with
    | nil => exact hC
    | cons j l₀ ih =>
      obtain ⟨T,g,U,key,W,O,cap,a,t,row,_,_,hEq⟩ := hr j (List.mem_cons_self ..)
      have hC' : StationCountAxes R B I E S (U₀.trans (F j)) C := by
        rw [hEq]
        exact hC.waited row wait U J hB (ha j (List.mem_cons_self ..)) a t
      exact ih (fun i hi => hr i (List.mem_cons_of_mem _ hi))
        (fun i hi => ha i (List.mem_cons_of_mem _ hi)) _ hC'
  induction l generalizing V P with
  | nil => simpa [stationRowExchangeWord] using hF
  | cons i l ih =>
    obtain ⟨hDisj,hTail⟩ := List.pairwise_cons.mp hd
    obtain ⟨T,g,U,key,W,O,cap,a,t,row,hg,hMatch,hEq⟩ := hReady i (List.mem_cons_self ..)
    let e := fun j : ↥(ports i) => j.val
    let A := stationRowRestrict G e
    let Zᵢ := stationRowRestrict Z₀ e
    let Rᵢ := waitedWord_swap X Z₀ G (ports i)
    let P₁ := P * Rᵢ
    let V₁ := V.trans (F i)
    obtain ⟨hSwapX,hSwapZ,hSwapLater⟩ := waitedWord_swap_axes X Z₀ G hX hZ hXZ (ports i)
    have hXCoord : P₁ * X =
        P * X + (P * Zᵢ - (P * X) * A) * symplecticAdjoint A := by
      change (P * Rᵢ) * X = _
      rw [Matrix.mul_assoc P Rᵢ X, hSwapX]
      simp only [A, Zᵢ, e, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hZCoord : P₁ * Zᵢ = (P*X)*A := by
      change (P * Rᵢ) * Zᵢ = _
      rw [Matrix.mul_assoc P Rᵢ, hSwapZ, Matrix.mul_assoc P X A]
    have hMatch' : ∀ k, g 0 k =ᵐ[volume] ∑ j, A j k • f j := hMatch
    obtain ⟨hField,_,hCount⟩ := hF.waited sectors hs hf row wait J hQ hB U hg A hMatch'
      (hP i (List.mem_cons_self ..)) a t
    have hF₁ : StationFieldAxes (x := x) Q f E S V₁ (P₁*X) := by
      simpa only [V₁, hEq, hXCoord, Zᵢ] using hField
    have hC₁ : StationCountAxes R B (ports i) E S V₁ (P₁*Zᵢ) := by
      simpa only [V₁, hEq, hZCoord] using hCount
    have hP₁ (j : Row) (hj : j ∈ l) :
        StationPortAxes R B (ports j) E S V₁
          (P₁ * stationRowRestrict Z₀ (fun k : ↥(ports j) => k.val)) := by
      have hCoord : P₁ * stationRowRestrict Z₀ (fun k : ↥(ports j) => k.val) =
          P * stationRowRestrict Z₀ (fun k : ↥(ports j) => k.val) := by
        change (P*Rᵢ) * stationRowRestrict Z₀ (fun k : ↥(ports j) => k.val) = _
        rw [Matrix.mul_assoc, hSwapLater (ports j) (hDisj j hj)]
      rw [hCoord, show V₁ = V.trans (F i) from rfl, hEq]
      exact (hP j (List.mem_cons_of_mem _ hj)).waited row wait U J hB (hDisj j hj) a t
    have hReadyTail (j : Row) (hj : j ∈ l) : Ready j := hReady j (List.mem_cons_of_mem _ hj)
    obtain ⟨hField',hCount'⟩ := ih hTail V₁ P₁ hF₁ hP₁ hReadyTail
    have hFinal : P * stationRowExchangeWord X Z₀ G ports (i::l) =
        P₁ * stationRowExchangeWord X Z₀ G ports l := by
      change P * l.foldl (fun Q j => Q * waitedWord_swap X Z₀ G (ports j)) (1*Rᵢ) = _
      rw [one_mul, waitedWord_fold_mul, ← Matrix.mul_assoc]
    dsimp only [List.foldl_cons]
    rw [hFinal]
    refine ⟨hField', ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with hji | hj
    · subst j
      have hApart (j : Row) (hj : j ∈ l) : Disjoint (ports j) (ports i) := (hDisj j hj).symm
      have hFix := waitedWord_tail_fix X Z₀ G hX hZ hXZ ports (ports i) l hApart
      rw [Matrix.mul_assoc, hFix]
      exact hCountTail (ports i) l hReadyTail hApart V₁ (P₁*Zᵢ) hC₁
    · exact hCount' j hj

end QG.Scalar.Measurements.Stations
