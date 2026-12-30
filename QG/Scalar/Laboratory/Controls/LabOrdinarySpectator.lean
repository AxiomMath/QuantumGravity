import QG.Scalar.Laboratory.Dials.LabDialSpectator
import QG.Scalar.Laboratory.Controls.LabPointer

/-! A bounded operator commuting with the two working lines acts on the
same untouched factor in every column of the supplied ordinary ladders. -/

noncomputable section

open Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open private graph_inner from QG.Boson.Propagation
open private dialColumns_range_of_orthogonal from QG.Scalar.Laboratory.Dials.DialPacketAllocation
open private pointer_sum from QG.Scalar.Laboratory.Controls.LabPointer

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

private theorem labGraph_map {X : Spectrum x.H} {U : ℝ → Unitary x.H x.H}
    (hX : Stone X U) (Q : Op x.H) (hQ : ∀ t, Commute Q (unitaryOp (U t)))
    {v z : x.H.E} (hz : Graph X.operator v z) : Graph X.operator (Q v) (Q z) := by
  apply (hX.2 _ _).mp
  have h := (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hX.2 _ _).mpr hz)
  have he : (fun t => Q (U t v)) = (fun t => U t (Q v)) :=
    funext fun t => DFunLike.congr_fun (hQ t).eq v
  change HasDerivAt (fun t => Q (U t v)) (Q (Complex.I • z)) 0 at h
  rwa [he, map_smul] at h

private theorem labGraph_unique {H : Hilbert} {X : PartialOp H} {v z z' : H.E}
    (h : Graph X v z) (h' : Graph X v z') : z = z' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

private def labQuadratureQ (u v : x.H.E) := (Real.sqrt 2)⁻¹ • (u + v)
private def labQuadratureP (u v : x.H.E) := (Complex.I / Real.sqrt 2) • (u - v)

private theorem labQuadrature_raise (u v : x.H.E) :
    labQuadratureQ u v - Complex.I • labQuadratureP u v = (2 / Real.sqrt 2 : ℂ) • u := by
  simp only [labQuadratureQ, labQuadratureP, ← Complex.coe_smul, Complex.ofReal_inv,
    smul_smul, div_eq_mul_inv]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, sub_neg_eq_add]
  module

private theorem labQuadrature_annihilate (u : x.H.E) :
    labQuadratureQ u 0 + Complex.I • labQuadratureP u 0 = 0 := by
  simp only [labQuadratureQ, labQuadratureP, add_zero, sub_zero, ← Complex.coe_smul,
    Complex.ofReal_inv, smul_smul, ← mul_div_assoc, Complex.I_mul_I, neg_div,
    neg_smul, one_div, add_neg_cancel]

private theorem labQuadrature_factor_ne_zero : (2 / Real.sqrt 2 : ℂ) ≠ 0 :=
  div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by positivity))

private theorem labNumber_pred {a : ι → ℕ} {i : ι} (hi : 0 < a i) :
    changeNumber (changeNumber a i (a i - 1)) i (changeNumber a i (a i - 1) i + 1) = a := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [changeNumber, Nat.sub_add_cancel hi]
  · simp [changeNumber, hj]

variable {A : OscFrame w ι} (D : Ordinary A)

private theorem labWorking_graphs_map (Q : Op x.H)
    {U V : ι → ℝ → Unitary x.H x.H}
    (hU : ∀ i, Stone (w.freeΦ (A.q i)) (U i)) (hV : ∀ i, Stone (w.freeΦ (A.p i)) (V i))
    (hQ : ∀ i t, Commute Q (unitaryOp (U i t)) ∧ Commute Q (unitaryOp (V i t)))
    (i : ι) (a : ι → ℕ) (v : D.rem.E) :
    let up := Real.sqrt ((a i : ℝ) + 1) • D.V (changeNumber a i (a i + 1)) v
    let down := Real.sqrt (a i : ℝ) • D.V (changeNumber a i (a i - 1)) v
    Graph (w.freeΦ (A.q i)).operator (Q (D.V a v)) (Q (labQuadratureQ up down)) ∧
    Graph (w.freeΦ (A.p i)).operator (Q (D.V a v)) (Q (labQuadratureP up down)) :=
  ⟨labGraph_map (hU i) Q (fun t => (hQ i t).1) (D.ladder i a v).1,
    labGraph_map (hV i) Q (fun t => (hQ i t).2) (D.ladder i a v).2⟩

private theorem labWorking_zero_range (Q : Op x.H)
    {U V : ι → ℝ → Unitary x.H x.H}
    (hU : ∀ i, Stone (w.freeΦ (A.q i)) (U i)) (hV : ∀ i, Stone (w.freeΦ (A.p i)) (V i))
    (hQ : ∀ i t, Commute Q (unitaryOp (U i t)) ∧ Commute Q (unitaryOp (V i t)))
    (v : D.rem.E) : Q (D.V 0 v) ∈ range (D.V 0) := by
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
  have hq : Graph (w.freeΦ (A.q i)).operator (D.V b u) (labQuadratureQ up down) :=
    (D.ladder i b u).1
  have hp : Graph (w.freeΦ (A.p i)).operator (D.V b u) (labQuadratureP up down) :=
    (D.ladder i b u).2
  have h₀ := labWorking_graphs_map D Q hU hV hQ i 0 v
  have hq₀ : Graph (w.freeΦ (A.q i)).operator (Q (D.V 0 v)) (Q (labQuadratureQ up₀ 0)) := by
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul,
      Real.sqrt_zero, zero_smul] using h₀.1
  have hp₀ : Graph (w.freeΦ (A.p i)).operator (Q (D.V 0 v)) (Q (labQuadratureP up₀ 0)) := by
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul,
      Real.sqrt_zero, zero_smul] using h₀.2
  have hMatch : ⟪labQuadratureQ up down - Complex.I • labQuadratureP up down, Q (D.V 0 v)⟫_ℂ =
      ⟪D.V b u, Q (labQuadratureQ up₀ 0 + Complex.I • labQuadratureP up₀ 0)⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_I, neg_mul, sub_neg_eq_add,
      map_add, map_smul, inner_add_right, inner_smul_right,
      graph_inner _ hq hq₀, graph_inner _ hp hp₀]
  rw [labQuadrature_annihilate, map_zero, inner_zero_right, labQuadrature_raise,
    inner_smul_left, mul_eq_zero] at hMatch
  have hUp := hMatch.resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr labQuadrature_factor_ne_zero)
  change ⟪Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) u, Q (D.V 0 v)⟫_ℂ = 0 at hUp
  rw [labNumber_pred hi, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, mul_eq_zero] at hUp
  exact hUp.resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

/-- A single bounded map on the untouched factor describes the action on
every occupation column of the supplied ordinary working frame. -/
theorem labOrdinary_spectator_of_lines [Fintype ι] (Q : Op x.H)
    {U V : ι → ℝ → Unitary x.H x.H}
    (hU : ∀ i, Stone (w.freeΦ (A.q i)) (U i)) (hV : ∀ i, Stone (w.freeΦ (A.p i)) (V i))
    (hQ : ∀ i t, Commute Q (unitaryOp (U i t)) ∧ Commute Q (unitaryOp (V i t))) :
    ∃ R : Op D.rem, ∀ a v, Q (D.V a v) = D.V a (R v) := by
  let W := (D.V 0).toContinuousLinearMap
  let R : Op D.rem := W.adjoint.comp (Q.comp W)
  refine ⟨R, fun a v => ?_⟩
  let d (a : ι → ℕ) : ℕ := ∑ i, a i
  induction h : d a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : a = 0
    · subst a
      obtain ⟨u, hu⟩ := labWorking_zero_range D Q hU hV hQ v
      change D.V 0 u = Q (D.V 0 v) at hu
      change Q (D.V 0 v) = D.V 0 (W.adjoint (Q (D.V 0 v)))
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
    have hMapped := labWorking_graphs_map D Q hU hV hQ i b v
    rw [ih (d b) hd b rfl] at hMapped
    have hTarget := D.ladder i b (R v)
    have hq : Q (labQuadratureQ (up v) (down v)) = labQuadratureQ (up (R v)) (down (R v)) :=
      labGraph_unique hMapped.1 hTarget.1
    have hp : Q (labQuadratureP (up v) (down v)) = labQuadratureP (up (R v)) (down (R v)) :=
      labGraph_unique hMapped.2 hTarget.2
    have hStep := congrArg₂ (fun z z' : x.H.E => z - Complex.I • z') hq hp
    change Q (labQuadratureQ (up v) (down v)) - Complex.I • Q (labQuadratureP (up v) (down v)) =
      labQuadratureQ (up (R v)) (down (R v)) - Complex.I • labQuadratureP (up (R v)) (down (R v)) at hStep
    rw [← map_smul, ← map_sub, labQuadrature_raise, labQuadrature_raise, map_smul] at hStep
    have hUp := smul_right_injective x.H.E labQuadrature_factor_ne_zero hStep
    change Q (Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) v) =
      Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) (R v) at hUp
    rw [labNumber_pred hi, ← Complex.coe_smul, map_smul, Complex.coe_smul] at hUp
    exact smul_right_injective x.H.E (show Real.sqrt ((b i : ℝ) + 1) ≠ 0 by positivity) hUp

private theorem labOrdinary_pointer_spectator (Q : Op x.H) (R : Op D.rem)
    (hR : ∀ a v, Q (D.V a v) = D.V a (R v))
    (b : Fin 3) (I : OnePair ι) (J : Row ι) (a : ι → ℕ) (v : D.rem.E) :
    Q (pointer D b I J a v) = pointer D b I J a (R v) := by
  simp only [pointer_sum, map_sum, map_smul, hR]

/-- Every unitary implementing a frozen step on these ordinary columns
commutes with an operator acting only on their untouched factor. -/
theorem labOrdinary_does_commute (Q : Op x.H) (R : Op D.rem)
    (hR : ∀ a v, Q (D.V a v) = D.V a (R v)) {m : Step ι} {U : Unitary x.H x.H}
    (hU : Canonical.Timing.does D U m) : Commute Q (unitaryOp U) := by
  have hCheck (V : Unitary x.H x.H)
      (hV : ∀ a v, Q (V (D.V a v)) = V (Q (D.V a v))) : Commute Q (unitaryOp V) := by
    apply onTotal (labColumnTotal D.toColumns)
    rintro ⟨a, v⟩
    exact hV a v
  cases m with
  | transfer I J =>
    apply hCheck U
    intro a v
    change ∀ a v, U (D.V a v) =
      D.V (exchangeOne (I true) (J true) (exchangeOne (I false) (J false) a)) v at hU
    rw [hU, hR, hR, hU]
  | copy J =>
    apply hCheck U
    intro a v
    change ∀ a v, U (D.V a v) = D.V
      (Canonical.Timing.propagate (J false true) (J true true)
        (Canonical.Timing.propagate (J false false) (J true false) a)) v at hU
    rw [hU, hR, hR, hU]
  | detect b I J =>
    obtain ⟨V, rfl, hV⟩ := hU
    have hPart (s : Bool) : Commute Q (unitaryOp (V s)) := by
      apply hCheck (V s)
      intro a v
      rw [hV, hR, hV, labOrdinary_pointer_spectator D Q R hR]
    change Commute Q (unitaryOp (V true) * unitaryOp (V false))
    exact (hPart true).mul_right (hPart false)

/-- For an involutive implementing unitary, the explicit frozen logarithm
preserves the spectator on every ordinary occupation column. -/
theorem labOrdinary_logGate_of_involution [Fintype ι] (Q : Op x.H) (R : Op D.rem)
    (hR : ∀ a v, Q (D.V a v) = D.V a (R v)) {m : Step ι} {U : Unitary x.H x.H}
    (hInv : Function.Involutive U) (hU : Canonical.Timing.does D U m) :
    ∃ K : Op x.H, Canonical.Timing.logGate D m K ∧ Commute Q K := by
  refine ⟨_, labLog_of_involution D m U hInv hU, ?_⟩
  have h := labOrdinary_does_commute D Q R hR hU
  exact ((Commute.one_right Q).sub_right h).smul_right (Real.pi / 2)

end QG.Scalar.Laboratory
