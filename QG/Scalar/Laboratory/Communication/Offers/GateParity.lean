import QG.Scalar.Laboratory.Communication.Offers.StageParity

/-! Scalar occupation parity of the exact transfer, detection, and copy gates. -/

noncomputable section

open Filter
open scoped Classical InnerProductSpace ComplexConjugate Topology
open QG.ScalarModel QG.ScalarModel.Lab QG.Boson QG.Recognition
open QG.Scalar.Laboratory QG.Canonical.CellPatterns

namespace QG.Scalar.Measurements.Laboratory.GateParity

section Occupation

variable {ι : Type} [Fintype ι]

/-- Count the scalar occupations, indexed by the false entries of the physical
tensor/scalar address table. -/
def scalarOccupation (tensor : ι → Bool) (a : ι → ℕ) : ℕ :=
  ∑ i, if tensor i then 0 else a i

private theorem occupation_congr {tensor : ι → Bool} {a d : ι → ℕ}
    (h : ∀ i, tensor i = false → a i = d i) :
    scalarOccupation tensor a = scalarOccupation tensor d := by
  apply Finset.sum_congr rfl
  intro i _
  cases hi : tensor i
  · exact h i hi
  · rfl

private theorem exchangeBit_occupation {tensor : ι → Bool} {l r : ι}
    (h : tensor l = tensor r) (a : ι → ℕ) :
    scalarOccupation tensor (exchangeBit a l r) = scalarOccupation tensor a := by
  let σ := Equiv.swap l r
  have hSwap : exchangeBit a l r = a ∘ σ := by
    funext i
    simp only [exchangeBit, Function.comp_apply, σ, Equiv.swap_apply_def]
    split_ifs <;> rfl
  have hTensor (i : ι) : tensor i = tensor (σ i) := by
    simp only [σ, Equiv.swap_apply_def]
    split_ifs with hl hr
    · rwa [hl]
    · rwa [hr, eq_comm]
    · rfl
  rw [hSwap]
  unfold scalarOccupation
  calc
    _ = ∑ i, (fun j => if tensor j then 0 else a j) (σ i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply]
      rw [hTensor i]
    _ = _ := Equiv.sum_comp σ (fun j => if tensor j then 0 else a j)

private theorem exchangeOne_occupation {tensor : ι → Bool} {I J : OnePair ι}
    (h : ∀ b, tensor (I b) = tensor (J b)) (a : ι → ℕ) :
    scalarOccupation tensor (exchangeOne I J a) = scalarOccupation tensor a := by
  unfold exchangeOne
  split_ifs
  · rw [exchangeBit_occupation (h true), exchangeBit_occupation (h false)]
  · rfl

private theorem propagate_occupation {tensor : ι → Bool} {I J : Row ι}
    (h : ∀ j, tensor (J j) = true) (a : ι → ℕ) :
    scalarOccupation tensor (QG.Canonical.Timing.propagate I J a) = scalarOccupation tensor a := by
  apply occupation_congr
  intro i hi
  exact QG.Canonical.Timing.propagate_spectator I (fun ⟨j, hj⟩ => by rw [← hj, h] at hi; contradiction)

open private toggle_spectator pointerWord_spectator pointerCoefficient pointerWord pointer_sum
  from QG.Scalar.Laboratory.Controls.LabPointer

private theorem toggle_occupation {tensor : ι → Bool} {J : Row ι}
    (h : ∀ j, tensor (J j) = true) (k : Fin 4) (a : ι → ℕ) :
    scalarOccupation tensor (toggle J k a) = scalarOccupation tensor a := by
  apply occupation_congr
  intro i hi
  exact toggle_spectator (fun ⟨j, hj⟩ => by rw [← hj, h] at hi; contradiction) k a

private theorem decoderVector_occupation {b : Fin 3} {k l : Fin 4}
    (h : decoderVector b k l ≠ 0) :
    digit k false + digit k true = digit l false + digit l true := by
  fin_cases k <;> fin_cases l <;> simp_all [decoderVector, digit]

private theorem setLetter_occupation {tensor : ι → Bool} {I : OnePair ι}
    (hDistinct : I false ≠ I true)
    (hSame : tensor (I false) = tensor (I true))
    (a : ι → ℕ) (r : Fin 4)
    (hr : digit r false + digit r true = a (I false) + a (I true)) :
    scalarOccupation tensor (setLetter I a r) = scalarOccupation tensor a := by
  let f (a : ι → ℕ) (i : ι) := if tensor i then 0 else a i
  let J := Finset.univ.erase (I false)
  have hTrue : I true ∈ J := Finset.mem_erase.mpr ⟨Ne.symm hDistinct, Finset.mem_univ _⟩
  change ∑ i, f (setLetter I a r) i = ∑ i, f a i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (I false)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (I false))]
  change (∑ i ∈ J, f (setLetter I a r) i) + _ = (∑ i ∈ J, f a i) + _
  rw [← Finset.sum_erase_add _ _ hTrue, ← Finset.sum_erase_add _ _ hTrue]
  have hOut : (∑ i ∈ J.erase (I true), f (setLetter I a r) i) =
      ∑ i ∈ J.erase (I true), f a i := by
    apply Finset.sum_congr rfl
    intro i hi
    have h1 := (Finset.mem_erase.mp hi).1
    have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [f, setLetter, h1, h0]
  rw [hOut]
  by_cases ht : tensor (I true) = true
  · simp [f, ht, hSame]
  · have ht' : tensor (I true) = false := by cases h : tensor (I true) <;> simp_all
    simp [f, ht', hSame, setLetter, Ne.symm hDistinct]
    omega

private theorem pointerWord_occupation {tensor : ι → Bool} {I : OnePair ι} {J : Row ι}
    (hDistinct : I false ≠ I true) (hSame : tensor (I false) = tensor (I true))
    (hWriter : ∀ j, tensor (J j) = true) (b : Fin 3) (a : ι → ℕ) (q : Fin 4 × Fin 4)
    (hq : pointerCoefficient b I a q ≠ 0) :
    scalarOccupation tensor (pointerWord I J q a) = scalarOccupation tensor a := by
  unfold pointerWord
  rw [toggle_occupation hWriter]
  by_cases ha : code I a
  · rw [ite_eq_left ha]
    have hPr : decoderVector b q.1 q.2 ≠ 0 := fun he => hq (by simp [pointerCoefficient, ha, he])
    have hPl : decoderVector b q.1 (occupationLetter I a ha) ≠ 0 :=
      fun he => hq (by simp [pointerCoefficient, ha, he])
    have hDigit : digit (occupationLetter I a ha) false + digit (occupationLetter I a ha) true =
        a (I false) + a (I true) := by
      obtain ⟨h₀, h₁⟩ := ha
      simp [occupationLetter, digit]
      omega
    exact setLetter_occupation hDistinct hSame a q.2
      ((decoderVector_occupation hPr).symm.trans ((decoderVector_occupation hPl).trans hDigit))
  · rw [ite_eq_right ha]

/-- Transfer exchanges like kinds, copy changes only tensor writer modes,
and a detection reads a pair of a single kind and writes into tensor modes. -/
def compatible (tensor : ι → Bool) : Step ι → Prop
  | .transfer I J => ∀ t b, tensor (I t b) = tensor (J t b)
  | .copy J => ∀ s t j, tensor (J s t j) = true
  | .detect _ I J =>
      (∀ t, tensor (I t false) = tensor (I t true)) ∧ ∀ t j, tensor (J false t j) = true

variable {c : Constants} {x : Realized c} {w : Field x} {A : OscFrame w ι}

/-- On the same ordinary columns, the exact three assigned gate actions
commute with the scalar occupation sign and arbitrary residual parity. -/
theorem gate_commute_of_occupation (D : Ordinary A) (tensor : ι → Bool)
    (V : Unitary x.H x.H) (R : Op D.rem)
    (hV : ∀ a v, V (D.V a v) = (-1 : ℂ) ^ scalarOccupation tensor a • D.V a (R v))
    {g : Step ι} (hg : labStepSeparated g) (hCompat : compatible tensor g)
    (U : Unitary x.H x.H) (hU : QG.Canonical.Timing.does D U g) :
    Commute (unitaryOp V) (unitaryOp U) := by
  have hTotal (U' : Unitary x.H x.H)
      (hU' : ∀ a v, V (U' (D.V a v)) = U' (V (D.V a v))) :
      Commute (unitaryOp V) (unitaryOp U') := by
    apply onTotal (labColumnTotal D.toColumns)
    rintro ⟨a, v⟩
    exact hU' a v
  cases g with
  | transfer I J =>
    apply hTotal
    intro a v
    change ∀ a v, U (D.V a v) =
      D.V (exchangeOne (I true) (J true) (exchangeOne (I false) (J false) a)) v at hU
    rw [hU, hV, hV, map_smul, hU, exchangeOne_occupation (hCompat true),
      exchangeOne_occupation (hCompat false)]
  | copy J =>
    apply hTotal
    intro a v
    change ∀ a v, U (D.V a v) = D.V
      (QG.Canonical.Timing.propagate (J false true) (J true true)
        (QG.Canonical.Timing.propagate (J false false) (J true false) a)) v at hU
    rw [hU, hV, hV, map_smul, hU, propagate_occupation (hCompat true true),
      propagate_occupation (hCompat true false)]
  | detect b I J =>
    obtain ⟨U', rfl, hU'⟩ := hU
    have each (t : Bool) : Commute (unitaryOp V) (unitaryOp (U' t)) := by
      apply hTotal
      intro a v
      rw [hU', hV, map_smul, hU', pointer_sum, pointer_sum, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [map_smul, hV]
      by_cases hP : pointerCoefficient (b t) (I t) a q = 0
      · rw [hP, zero_smul, zero_smul, smul_zero]
      · have hDistinct : I t false ≠ I t true := fun h => by cases hg.1 t h
        rw [pointerWord_occupation hDistinct (hCompat.1 t) (hCompat.2 t) _ _ _ hP]
        rw [smul_comm]
    change Commute (unitaryOp V) (unitaryOp (U' true) * unitaryOp (U' false))
    exact (each true).mul_right (each false)

end Occupation

section ColumnSign

open private QG.Scalar.Laboratory.labQuadratureQ QG.Scalar.Laboratory.labQuadratureP
  QG.Scalar.Laboratory.labQuadrature_raise QG.Scalar.Laboratory.labQuadrature_annihilate
  QG.Scalar.Laboratory.labGraph_unique QG.Scalar.Laboratory.labNumber_pred
  from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator
open private graph_inner from QG.Boson.Propagation
open private dialColumns_range_of_orthogonal from QG.Scalar.Laboratory.Dials.DialPacketAllocation
private theorem graph_smul_pair {H : Hilbert} {A : PartialOp H} {v w : H.E}
    (h : Graph A v w) (a : ℂ) : Graph A (a • v) (a • w) := by
  obtain ⟨hv, rfl⟩ := h
  exact ⟨A.domain.smul_mem a hv, A.map_smul a ⟨v, hv⟩⟩

variable {ι : Type} [Fintype ι] {c : Constants} {x : Realized c} {w : Field x}
  {A : OscFrame w ι}

private def modeSign (tensor : ι → Bool) (i : ι) : ℂ := if tensor i then 1 else -1

omit [Fintype ι] in
private theorem modeSign_sq (tensor : ι → Bool) (i : ι) :
    modeSign tensor i * modeSign tensor i = 1 := by
  cases h : tensor i <;> simp [modeSign, h]

private theorem occupation_raise (tensor : ι → Bool) (a : ι → ℕ) (i : ι) :
    (-1 : ℂ) ^ scalarOccupation tensor (changeNumber a i (a i + 1)) =
      modeSign tensor i * (-1 : ℂ) ^ scalarOccupation tensor a := by
  unfold scalarOccupation
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hRest :
      (∑ j ∈ Finset.univ.erase i, if tensor j then 0 else changeNumber a i (a i + 1) j) =
        ∑ j ∈ Finset.univ.erase i, if tensor j then 0 else a j :=
    Finset.sum_congr rfl fun j hj => by simp [changeNumber, Finset.ne_of_mem_erase hj]
  rw [hRest]
  cases h : tensor i
  · simp only [h, Bool.false_eq_true, ite_false, changeNumber, Function.update_self, modeSign]
    rw [← Nat.add_assoc, pow_succ, mul_comm]
  · simp [h, modeSign]

private theorem column_zero_sign (D : Ordinary A) (U : Unitary x.H x.H)
    (tensor : ι → Bool)
    (hq : ∀ i {v z}, Graph (w.freeΦ (A.q i)).operator v z →
      Graph (w.freeΦ (A.q i)).operator (U v) (modeSign tensor i • U z))
    (hp : ∀ i {v z}, Graph (w.freeΦ (A.p i)).operator v z →
      Graph (w.freeΦ (A.p i)).operator (U v) (modeSign tensor i • U z))
    (v : D.rem.E) : U (D.V 0 v) ∈ Set.range (D.V 0) := by
  apply dialColumns_range_of_orthogonal D.toColumns
  intro a ha u
  have hPos : ∃ i, 0 < a i := by
    by_contra! h
    exact ha (funext fun i => Nat.eq_zero_of_le_zero (h i))
  obtain ⟨i, hi⟩ := hPos
  let b := changeNumber a i (a i - 1)
  let up := Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) u
  let down := Real.sqrt (b i : ℝ) • D.V (changeNumber b i (b i - 1)) u
  let up₀ := D.V (changeNumber 0 i 1) v
  have hqA : Graph (w.freeΦ (A.q i)).operator (D.V b u) (QG.Scalar.Laboratory.labQuadratureQ up down) :=
    (D.ladder i b u).1
  have hpA : Graph (w.freeΦ (A.p i)).operator (D.V b u) (QG.Scalar.Laboratory.labQuadratureP up down) :=
    (D.ladder i b u).2
  have hq₀ : Graph (w.freeΦ (A.q i)).operator (U (D.V 0 v))
      (modeSign tensor i • U (QG.Scalar.Laboratory.labQuadratureQ up₀ 0)) := by
    apply hq i
    simpa only [up₀, QG.Scalar.Laboratory.labQuadratureQ, Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul, Real.sqrt_zero, zero_smul]
      using (D.ladder i 0 v).1
  have hp₀ : Graph (w.freeΦ (A.p i)).operator (U (D.V 0 v))
      (modeSign tensor i • U (QG.Scalar.Laboratory.labQuadratureP up₀ 0)) := by
    apply hp i
    simpa only [up₀, QG.Scalar.Laboratory.labQuadratureP, Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul, Real.sqrt_zero, zero_smul]
      using (D.ladder i 0 v).2
  have hZero : modeSign tensor i • U (QG.Scalar.Laboratory.labQuadratureQ up₀ 0) +
      Complex.I • (modeSign tensor i • U (QG.Scalar.Laboratory.labQuadratureP up₀ 0)) = 0 := by
    rw [smul_comm Complex.I, ← smul_add, ← map_smul, ← map_add,
      QG.Scalar.Laboratory.labQuadrature_annihilate, map_zero, smul_zero]
  have hMatch : ⟪QG.Scalar.Laboratory.labQuadratureQ up down - Complex.I • QG.Scalar.Laboratory.labQuadratureP up down,
      U (D.V 0 v)⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_I, neg_mul, sub_neg_eq_add,
      graph_inner _ hqA hq₀, graph_inner _ hpA hp₀, ← inner_smul_right, ← inner_add_right,
      hZero, inner_zero_right]
  rw [QG.Scalar.Laboratory.labQuadrature_raise, inner_smul_left, mul_eq_zero] at hMatch
  have hUp := hMatch.resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr
    (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity))))
  change ⟪Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) u, U (D.V 0 v)⟫_ℂ = 0 at hUp
  rw [QG.Scalar.Laboratory.labNumber_pred hi, ← Complex.coe_smul, inner_smul_left,
    Complex.conj_ofReal, mul_eq_zero] at hUp
  exact hUp.resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

/-- The sign on both maximal quadrature graphs determines the sign of every
occupation column, with one common action on the residual factor. -/
theorem occupation_sign_from_graphs (D : Ordinary A) (U : Unitary x.H x.H)
    (tensor : ι → Bool)
    (hq : ∀ i {v z}, Graph (w.freeΦ (A.q i)).operator v z →
      Graph (w.freeΦ (A.q i)).operator (U v) (modeSign tensor i • U z))
    (hp : ∀ i {v z}, Graph (w.freeΦ (A.p i)).operator v z →
      Graph (w.freeΦ (A.p i)).operator (U v) (modeSign tensor i • U z)) :
    ∃ R : Op D.rem, ∀ a v, U (D.V a v) =
      (-1 : ℂ) ^ scalarOccupation tensor a • D.V a (R v) := by
  let W := (D.V 0).toContinuousLinearMap
  let R : Op D.rem := W.adjoint.comp ((unitaryOp U).comp W)
  refine ⟨R, fun a v => ?_⟩
  let d (a : ι → ℕ) := ∑ i, a i
  induction h : d a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : a = 0
    · subst a
      obtain ⟨u, hu⟩ := column_zero_sign D U tensor hq hp v
      change D.V 0 u = U (D.V 0 v) at hu
      have hZero : scalarOccupation tensor 0 = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        cases tensor i <;> rfl
      rw [hZero, pow_zero, one_smul]
      change U (D.V 0 v) = D.V 0 (W.adjoint (U (D.V 0 v)))
      rw [← hu, Recognition.adjointIso]
    have hPos : ∃ i, 0 < a i := by
      by_contra! h
      exact ha (funext fun i => Nat.eq_zero_of_le_zero (h i))
    obtain ⟨i, hi⟩ := hPos
    let b := changeNumber a i (a i - 1)
    have hd : d b < n := by
      rw [← h]
      unfold d
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have he : (∑ j ∈ Finset.univ.erase i, b j) = ∑ j ∈ Finset.univ.erase i, a j :=
        Finset.sum_congr rfl fun j hj => by simp [b, changeNumber, Finset.ne_of_mem_erase hj]
      rw [he]
      simp [b, changeNumber, Nat.sub_lt hi Nat.one_pos]
    let up (z : D.rem.E) := Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) z
    let down (z : D.rem.E) := Real.sqrt (b i : ℝ) • D.V (changeNumber b i (b i - 1)) z
    let e := (-1 : ℂ) ^ scalarOccupation tensor b
    let k := modeSign tensor i
    have hqM : Graph (w.freeΦ (A.q i)).operator (e • D.V b (R v))
        (k • U (QG.Scalar.Laboratory.labQuadratureQ (up v) (down v))) := by
      rw [← ih (d b) hd b rfl]
      exact hq i (D.ladder i b v).1
    have hpM : Graph (w.freeΦ (A.p i)).operator (e • D.V b (R v))
        (k • U (QG.Scalar.Laboratory.labQuadratureP (up v) (down v))) := by
      rw [← ih (d b) hd b rfl]
      exact hp i (D.ladder i b v).2
    have hqEq := QG.Scalar.Laboratory.labGraph_unique hqM (graph_smul_pair (D.ladder i b (R v)).1 e)
    have hpEq := QG.Scalar.Laboratory.labGraph_unique hpM (graph_smul_pair (D.ladder i b (R v)).2 e)
    have hStep := congrArg₂ (fun z z' : x.H.E => z - Complex.I • z') hqEq hpEq
    change k • U (QG.Scalar.Laboratory.labQuadratureQ (up v) (down v)) -
        Complex.I • (k • U (QG.Scalar.Laboratory.labQuadratureP (up v) (down v))) =
      e • QG.Scalar.Laboratory.labQuadratureQ (up (R v)) (down (R v)) -
        Complex.I • (e • QG.Scalar.Laboratory.labQuadratureP (up (R v)) (down (R v))) at hStep
    rw [smul_comm Complex.I k, smul_comm Complex.I e, ← smul_sub, ← smul_sub,
      ← map_smul, ← map_sub, QG.Scalar.Laboratory.labQuadrature_raise,
      QG.Scalar.Laboratory.labQuadrature_raise, map_smul] at hStep
    let d₀ : ℂ := 2 / Real.sqrt 2
    have hCoef : d₀ ≠ 0 := div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity))
    have hUp : k • U (up v) = e • up (R v) := by
      rw [smul_comm k d₀, smul_comm e d₀] at hStep
      exact smul_right_injective x.H.E hCoef hStep
    have hA : changeNumber b i (b i + 1) = a := QG.Scalar.Laboratory.labNumber_pred hi
    have hWeight : (-1 : ℂ) ^ scalarOccupation tensor a = k * e := by
      rw [← occupation_raise tensor b i, hA]
    change k • U (Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) v) =
      e • (Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) (R v)) at hUp
    rw [hA, ← Complex.coe_smul, ← Complex.coe_smul, map_smul,
      smul_comm k, smul_comm e] at hUp
    have hV := smul_right_injective x.H.E (Complex.ofReal_ne_zero.mpr
      (show Real.sqrt ((b i : ℝ) + 1) ≠ 0 by positivity)) hUp
    calc
      _ = k • (k • U (D.V a v)) := by rw [smul_smul, modeSign_sq, one_smul]
      _ = k • (e • D.V a (R v)) := congrArg (k • ·) hV
      _ = _ := by rw [hWeight, smul_smul]

end ColumnSign

section Stage

open QG.Canonical.Timing (actions includeBlank Check)
variable {n : ℕ}

/-- Rail kind is the scalar/tensor address bit. Writers and pilot rows are
tensor modes. -/
def tensorAddress (i : StageIndex n) : Bool :=
  match (stageIndex n).symm i with
  | .inl (_, t, _) => t
  | .inr _ => true

@[simp] private theorem tensor_rail (r : StageRail n) (t b : Bool) :
    tensorAddress (StageLayout.rail r t b) = t := by
  simp [tensorAddress, StageLayout.rail]

@[simp] private theorem tensor_writer (sender s t : Bool) (j : Fin 4) :
    tensorAddress (StageLayout.writers (n := n) sender s t j) = true := by
  simp [tensorAddress, StageLayout.writers]

private theorem relay_compatible (i : Fin n) :
    compatible tensorAddress (.transfer ((StageLayout.wiring n).chain i.val)
      ((StageLayout.wiring n).chain (i.val + 1))) := by
  intro t b
  simp [StageLayout.wiring, StageLayout.station, StageLayout.relay]

private theorem program_compatible (s : Program) {a : Step (StageIndex n)}
    (ha : a ∈ program (StageLayout.wiring n) s n) : compatible tensorAddress a := by
  unfold program at ha
  simp only [List.mem_append] at ha
  rcases ha with (ha | ha) | ha
  · cases hs : s.trial <;> simp only [hs] at ha
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact relay_compatible i
    · simp at ha
    · simp at ha
    · obtain rfl := List.mem_singleton.mp ha
      intro t b
      simp [StageLayout.wiring, StageLayout.origin, StageLayout.stage, StageLayout.side, StageLayout.relay, hs]
  · split_ifs at ha
    · obtain rfl := List.mem_singleton.mp ha
      intro t b
      simp [StageLayout.wiring, StageLayout.stage, StageLayout.relay, StageLayout.port]
    · simp at ha
  · by_cases hw : s.writer = true <;> by_cases hc : s.coherent = true <;> simp [hw, hc] at ha
    · rcases ha with rfl | rfl <;> simp [compatible, StageLayout.wiring, StageLayout.port]
    · rcases ha with rfl | rfl <;> simp [compatible, StageLayout.wiring, StageLayout.port]

/-- Keep the scalar/tensor law also for either locally staged blank landing. -/
theorem main_compatible (s : Program) {a : Step (StageIndex n)}
    (ha : a ∈ QG.Canonical.Timing.actions (StageLayout.wiring n) s n) : compatible tensorAddress a := by
  unfold QG.Canonical.Timing.actions includeBlank at ha
  split_ifs at ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · intro t b
      simp [StageLayout.wiring, StageLayout.stage, StageLayout.relay, StageLayout.port]
    · exact program_compatible s ha
  · exact program_compatible s ha

/-- Standby, paired, memory and record trials all use the same kind table. -/
theorem trial_compatible (z : Check) (S : ℝ) {a : Step (StageIndex n)}
    (ha : a ∈ (z.steps (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n).map Prod.fst) :
    compatible tensorAddress a := by
  let s := z.site
  have hSecond (hx : a ∈ (if z.second then [if s.coherent then
      Step.transfer ((StageLayout.wiring n).port s .first) ((StageLayout.wiring n).port s .second)
      else Step.copy ((StageLayout.wiring n).memories s)] else [])) : compatible tensorAddress a := by
    by_cases h : z.second = true
    · rw [ite_eq_left h] at hx
      obtain rfl := List.mem_singleton.mp hx
      by_cases hC : s.coherent = true <;> simp [hC, compatible, StageLayout.wiring, StageLayout.port]
    · simp [h] at hx
  cases hz : z.port with
  | standby =>
    simp only [Check.steps, hz, List.map_ofFn] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact relay_compatible i
  | paired =>
    simp only [Check.steps, hz, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((rfl | rfl) | ha) | ha
    · intro t b
      simp [StageLayout.wiring, StageLayout.stage, StageLayout.side, StageLayout.relay]
    · intro t b
      simp [StageLayout.wiring, StageLayout.stage, StageLayout.relay, StageLayout.port]
    · by_cases hw : z.site.writer = true
      · have he : a = (if s.coherent then Step.transfer ((StageLayout.wiring n).port s .entry)
            ((StageLayout.wiring n).port s .first) else
            Step.detect s.basis ((StageLayout.wiring n).port s .entry) ((StageLayout.wiring n).memories s)) := by
          simpa [hw] using ha
        rw [he]
        by_cases hC : s.coherent = true <;> simp [hC, compatible, StageLayout.wiring, StageLayout.port]
      · simp [hw] at ha
    · exact hSecond (by by_cases hs : z.second = true <;> simp_all [s])
  | record last | memory last =>
    apply hSecond
    cases last <;> by_cases hs : z.second = true <;> simp_all [Check.steps, s]

section Physical

open private QG.Boson.sign_smul from QG.Boson.WhiteActions
open private MainWorkingRole.kind from QG.Scalar.Laboratory.Controls.MainWorkingRoles

private theorem template_kind (a : StageAddress n) :
    let z := StageTemplates.template a
    if tensorAddress (stageIndex n a) then z.2 = 0 else z.1 = 0 := by
  rcases a with ⟨r, t, b⟩ | ⟨sender, s, t, j⟩ | ⟨p, k, j⟩
  · have hKind : MainWorkingRole.kind (StageTemplates.railRole r t b).slot = (t, b) := by
      rcases r with (r | r) | ⟨s, k⟩ <;> rfl
    rw [StageTemplates.template_rail]
    change if tensorAddress (StageLayout.rail r t b) then _ else _
    rw [tensor_rail, MainWorkingRole.template, hKind]
    have h := (workingRail_spec t b (Fintype.equivFin MainWorkingRole.Slot
      (StageTemplates.railRole r t b).slot)).2.1.2
    cases t <;> exact h.1
  · change if tensorAddress (StageLayout.writers sender s t j) then _ else _
    rw [tensor_writer, ite_eq_left rfl, StageTemplates.template_writer, MainWorkingRole.template]
    exact (workingRail_spec true t (Fintype.equivFin MainWorkingRole.Slot
      (MainWorkingRole.write (n := n) s t j).slot)).2.1.2.1
  · simp only [tensorAddress, Equiv.symm_apply_apply, StageTemplates.template_pilot]
    exact ((triplePatternLibrary.rigid k).2.1 j).1

variable {c : Constants} {x : Realized c} {w : Field x} {S : ℝ}
  {modes : OscFrame w (StageIndex n)} {hd : 0 < c.length * cell S n}

private theorem physical_shape_kind (i : StageIndex n) :
    let z := StageTemplates.shapes c S hd i
    if tensorAddress i then z.2 = 0 else z.1 = 0 := by
  obtain ⟨a, rfl⟩ := (stageIndex n).surjective i
  have hD := StageTemplates.shapes_dilated c S hd a
  have hK := template_kind a
  dsimp only at hK ⊢
  cases hk : tensorAddress (stageIndex n a)
  · simp only [hk, Bool.false_eq_true, ite_false] at hK ⊢
    apply Subtype.ext
    funext i j
    ext y
    rw [(hD.2 y).2 i j, hK]
    simp
  · simp only [hk] at hK ⊢
    ext y
    rw [(hD.2 y).1, hK]
    simp

private theorem labels_sign_on_kind (z : Slice) (t : Bool)
    (hz : if t then z.2 = 0 else z.1 = 0) :
    (scalarLabel ((z, 0) : Label) = if t then (z, 0) else -((z, 0) : Label)) ∧
      (scalarLabel ((0, z) : Label) = if t then (0, z) else -((0, z) : Label)) := by
  rcases z with ⟨q, p⟩
  cases t
  · change q = 0 at hz
    subst q
    simp [scalarLabel]
  · change p = 0 at hz
    subst p
    simp [scalarLabel]

private theorem frame_mode_sign
    (hAxes : StationAxes modes (c.length * cell S n) (StageTemplates.shapes c S hd))
    (i : StageIndex n) :
    signAmp (modes.q i) = modeSign tensorAddress i • modes.q i ∧
      signAmp (modes.p i) = modeSign tensorAddress i • modes.p i := by
  let f := StageTemplates.shapes c S hd i
  obtain ⟨hP, hQ⟩ := labels_sign_on_kind f (tensorAddress i) (physical_shape_kind (hd := hd) i)
  have hEq (z : Label) (hz : scalarLabel z = if tensorAddress i then z else -z) :
      signAmp (amplitude c.hbar z) = modeSign tensorAddress i • amplitude c.hbar z := by
    rw [← amplitude_scalarLabel, hz]
    cases h : tensorAddress i <;> simp [h, modeSign, amplitude_neg_label]
  refine ⟨?_, ?_⟩
  · rw [(hAxes.2.2 i).1, ← Complex.coe_smul, QG.Boson.sign_smul, hEq _ hQ, smul_comm]
  · rw [(hAxes.2.2 i).2, ← Complex.coe_smul, QG.Boson.sign_smul, hEq _ hP, smul_comm]

private theorem mode_graph_sign (a : Shear c) (sectors : Sectors x.H)
    (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {f : Amp} (hf : Amplitude f) (t : Bool) (hSign : signAmp f = (if t then 1 else (-1 : ℂ)) • f)
    {v z : x.H.E} (h : Graph (w.freeΦ f).operator v z) :
    Graph (w.freeΦ f).operator (sectors.sign v) ((if t then 1 else (-1 : ℂ)) • sectors.sign z) := by
  let e : ℝ := if t then 1 else -1
  have hE : (e : ℂ) = if t then 1 else (-1 : ℂ) := by cases t <;> simp [e]
  have hSquare : (e : ℂ) * e = 1 := by cases t <;> simp [e]
  have hX := Fields.field_ordinary x a sectors b hx w hf
  have hMove (u : ℝ) : sectors.sign (sectors.displacement ((e * u) • f) v) =
      sectors.displacement (u • f) (sectors.sign v) := by
    have hAmp : signAmp ((e * u : ℝ) • f) = u • f := by
      simp only [← Complex.coe_smul, QG.Boson.sign_smul, hSign, ← hE, smul_smul, Complex.ofReal_mul]
      congr 1
      calc
        _ = (e : ℂ) * e * u := by ring
        _ = _ := by rw [hSquare, one_mul]
    rw [← Complex.coe_smul, sectors.sign_displacement (amplitude_smul _ hf) v]
    rw [Complex.coe_smul, hAmp]
  have hDeriv : HasDerivAt (fun u : ℝ => sectors.displacement (u • f) v) (Complex.I • z) (e * 0) := by
    simpa only [mul_zero] using (hX.2 _ _).mpr h
  have hArg : HasDerivAt (fun u : ℝ => e * u) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul e
  have hD := ((unitaryOp sectors.sign).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hDeriv.scomp 0 hArg)
  change HasDerivAt (fun u : ℝ => sectors.sign (sectors.displacement ((e * u) • f) v))
    (sectors.sign (e • (Complex.I • z))) 0 at hD
  rw [funext hMove, ← Complex.coe_smul, map_smul, map_smul, smul_comm (e : ℂ), hE] at hD
  exact (hX.2 _ _).mp hD

/-- Scalar sign acts by the scalar-occupation character on every column of
the actual station frame, with one linear action on its full residual stock. -/
theorem station_occupation_sign (D : Ordinary modes)
    (hAxes : StationAxes modes (c.length * cell S n) (StageTemplates.shapes c S hd))
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b) :
    ∃ R : Op D.rem, ∀ v u, sectors.sign (D.V v u) =
      (-1 : ℂ) ^ scalarOccupation tensorAddress v • D.V v (R u) := by
  apply occupation_sign_from_graphs D sectors.sign tensorAddress
  · intro i v z h
    exact mode_graph_sign a sectors b hx (modes.skew.1 i).1 (tensorAddress i) (frame_mode_sign hAxes i).1 h
  · intro i v z h
    exact mode_graph_sign a sectors b hx (modes.skew.1 i).2 (tensorAddress i) (frame_mode_sign hAxes i).2 h

/-- Every physical main gate implementation commutes with scalar sign. -/
theorem main_gate_sign (D : Ordinary modes)
    (hAxes : StationAxes modes (c.length * cell S n) (StageTemplates.shapes c S hd))
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    (s : Program) (g : Step (StageIndex n))
    (hg : g ∈ QG.Canonical.Timing.actions (StageLayout.wiring n) s n)
    (U : Unitary x.H x.H) (hU : QG.Canonical.Timing.does D U g) :
    Commute (unitaryOp sectors.sign) (unitaryOp U) := by
  obtain ⟨R, hR⟩ := station_occupation_sign D hAxes a sectors b hx
  exact gate_commute_of_occupation D tensorAddress sectors.sign R hR
    (StageActions.main_separated s hg) (main_compatible s hg) U hU

/-- Every physical trial gate implementation commutes with scalar sign. -/
theorem trial_gate_sign (D : Ordinary modes)
    (hAxes : StationAxes modes (c.length * cell S n) (StageTemplates.shapes c S hd))
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    (z : Check) (g : Step (StageIndex n))
    (hg : g ∈ (z.steps (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n).map Prod.fst)
    (U : Unitary x.H x.H) (hU : QG.Canonical.Timing.does D U g) :
    Commute (unitaryOp sectors.sign) (unitaryOp U) := by
  obtain ⟨R, hR⟩ := station_occupation_sign D hAxes a sectors b hx
  exact gate_commute_of_occupation D tensorAddress sectors.sign R hR
    (StageActions.trial_separated z S hg) (trial_compatible z S hg) U hU

end Physical

end Stage

section Presets

open QG.Canonical.InstalledSupply

variable {c : Constants} {x : Realized c} {w : Field x} {n m : ℕ} {S ε : ℝ}
  {modes : OscFrame w (StageIndex n)} {D : Ordinary modes} {hd : 0 < c.length * cell S n}

open private StageLighting.trialMeans_smooth from QG.Scalar.Laboratory.Communication.Offers.StageLighting

private theorem select_signed_pulse (F : QG.Canonical.Spares.Frame D m)
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {M ρ η δ : ℝ} (hn : 4 ≤ n) (hS : 0 < S) (hε : 0 < ε) (hM : 0 < M)
    (hρ : 0 < ρ) (hη : 0 < η) (hδ : 0 < δ)
    (y : Means (StageIndex n)) (hy : ∀ i (k : ℕ), ContDiff ℝ k (y i))
    (g : List (Step (StageIndex n))) (hg : ∀ i : Fin g.length, labStepSeparated (g.get i))
    (slots : List (ℝ × ℝ)) (hm : slots.length = g.length)
    (hSlots : ∀ i : Fin slots.length, InteriorSlot S (slots.get i))
    (hGate : ∀ (i : Fin g.length) (U : Unitary x.H x.H), QG.Canonical.Timing.does D U (g.get i) →
      Commute (unitaryOp sectors.sign) (unitaryOp U))
    (hPilot : ∀ u : ℝ, Commute (unitaryOp sectors.sign) (∑ i, deriv (y i) u •
      (w.freeΦ (modes.p i)).bounded (fun z => (labMomentumClip M z : ℂ)))) :
    ∃ T : StageCircles.Selected (S := S) (ε := ε) (y := y) (g := g) (slots := slots) F M ρ η n δ,
      QG.Canonical.Timing.uses T.circle (StageParity.drive D S) ∧
      ∀ u, Function.Commute (T.circle.B u) sectors.sign := by
  obtain ⟨C, hCut, hUses, hSign, hBank⟩ :=
    StageParity.exists_signed_circle F a sectors b hx hS hε hM y hy g hg slots hm hSlots hGate hPilot
  have hWindow : 0 < window S n := by
    have hn' : 0 < n := by omega
    unfold window cell link
    positivity
  obtain ⟨C', hB', hK', hRate', hCut', _, _, hRadius, hBudget⟩ :=
    StageCircles.exists_narrower_pulse C hε (lt_min hρ (div_pos (mul_pos hδ hWindow) hS)) hη
  have hTime : S * C'.Δ < δ * window S n := by
    rw [mul_comm]
    exact (lt_div_iff₀ hS).mp (hRadius.trans_le (min_le_right _ _))
  obtain ⟨P⟩ := exists_labCircleTrajectory C' hS
  let T : StageCircles.Selected (S := S) (ε := ε) (y := y) (g := g) (slots := slots) F M ρ η n δ :=
    ⟨C', P, hCut'.trans hCut, hRadius.trans_le (min_le_left _ _), hTime, hBudget,
      fun r B hB V hL u => by rw [hB']; exact hBank r B hB V hL u⟩
  refine ⟨T, fun i => ?_, fun u v => ?_⟩
  · change C'.K i = _ ∧ C'.rate i = _ ∧ ∀ u ∈ Set.Icc (-1:ℝ) 4, _
    rw [hK', hRate']
    exact hUses i
  · change C'.B u (sectors.sign v) = sectors.sign (C'.B u v)
    rw [hB']
    exact (DFunLike.congr_fun (hSign u).eq v).symm

/-- Choose one family over every main and calibration preset using the actual
measured means, exact gate and slot lists, and the same physical stage frame.
One sufficiently large Fourier cutoff and one reflected drive cover all the
presets on any later dial with sign-invariant finite stock. -/
theorem signed_preset_circles (F : QG.Canonical.Spares.Frame D m)
    (hAxes : StationAxes modes (c.length * cell S n) (StageTemplates.shapes c S hd))
    (install : Program → State x.H) (openAt : Program → ℝ → Opening modes)
    (triggers : Program → Instrument x.H x.H (ℕ × (ℕ → ℝ)) (ℕ × (ℕ → ℝ)))
    (a : Shear c) (sectors : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary sectors b)
    {M ρ η δ : ℝ} (hn : 4 ≤ n) (hS : 0 < S) (hε : 0 < ε) (hM : 0 < M)
    (hρ : 0 < ρ) (hη : 0 < η) (hδ : 0 < δ) :
    let trial := fun z : QG.Canonical.Timing.Check =>
      z.steps (StageLayout.wiring n) (StageLayout.side (z.site.trial == .sender)) S n
    let means : QG.Canonical.Timing.Preset → Means (StageIndex n) := Sum.elim
      (fun s => (StageLighting.measuredMainLayout hd install openAt triggers a sectors b hx s).grid.y)
      (fun z => StageLighting.trialMeans hn z S)
    let gates : QG.Canonical.Timing.Preset → List (Step (StageIndex n)) := Sum.elim
      (fun s => QG.Canonical.Timing.actions (StageLayout.wiring n) s n)
      (fun z => (trial z).map Prod.fst)
    let slots : QG.Canonical.Timing.Preset → List (ℝ × ℝ) := Sum.elim
      (fun s => QG.Canonical.Timing.commands s S n) (fun z => (trial z).map Prod.snd)
    ∃ T : ∀ s, StageCircles.Selected (S := S) (ε := ε) (y := means s) (g := gates s) (slots := slots s)
        F M ρ η n δ,
      (∀ s, QG.Canonical.Timing.uses (T s).circle (StageParity.drive D S)) ∧
      (∀ s u, Function.Commute ((T s).circle.B u) sectors.sign) ∧
      ∀ᶠ r in atTop, ∀ B : QG.Canonical.Timing.DialBank x r,
        Function.Commute B.Q x.θ.boundary.symmetry.sign →
        ∃ d : Op x.H, QG.Canonical.Timing.conjugateRows B d ∧
          ∀ s, QG.Canonical.Timing.blockClock B (T s).circle d s := by
  intro trial means gates slots
  have hEach (s : QG.Canonical.Timing.Preset) :
      ∃ T : StageCircles.Selected (S := S) (ε := ε) (y := means s) (g := gates s)
          (slots := slots s) F M ρ η n δ,
        QG.Canonical.Timing.uses T.circle (StageParity.drive D S) ∧
        ∀ u, Function.Commute (T.circle.B u) sectors.sign := by
    rcases s with s | z
    · let L := StageLighting.measuredMainLayout hd install openAt triggers a sectors b hx s
      have hSmooth := (mainLighting.choose_spec.2 L hS (by omega : 0 < n)).2.2.2.2.1
      exact select_signed_pulse F a sectors b hx hn hS hε hM hρ hη hδ _ hSmooth
        _ (fun i => StageActions.main_separated s (List.get_mem _ i))
        _ (StageActions.main_matched s S) (StageActions.main_slots hn hS s)
        (fun i U hU => main_gate_sign D hAxes a sectors b hx s _ (List.get_mem _ i) U hU)
        (StageParity.main_pilot_drive_commute hAxes install openAt triggers a sectors b hx hM s)
    · exact select_signed_pulse F a sectors b hx hn hS hε hM hρ hη hδ _
        (StageLighting.trialMeans_smooth hn hS z)
        _ (fun i => StageActions.trial_separated z S (List.get_mem _ i))
        _ (StageActions.trial_matched z S) (StageActions.trial_slots hn hS z)
        (fun i U hU => trial_gate_sign D hAxes a sectors b hx z _ (List.get_mem _ i) U hU)
        (StageParity.trial_pilot_drive_commute hAxes a sectors b hx hM hn z)
  choose T hUses hSign using hEach
  exact ⟨T, hUses, hSign, StageParity.preset_drive_eventually (fun s => (T s).circle) hε sectors
    (congrArg (fun d : BoundaryData c x.H => d.symmetry.sign) hx)
    (congrArg (fun d : BoundaryData c x.H => d.symmetry.mate) hx) hSign⟩

end Presets

end QG.Scalar.Measurements.Laboratory.GateParity
