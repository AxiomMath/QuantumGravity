import QG.Scalar.Laboratory.Controls.LabOpeningGauge

/-! Factor a joint ordinary ladder extension over its supplied working columns. -/

noncomputable section

open Set
open scoped Classical ComplexConjugate InnerProductSpace
open QG.ScalarModel
open QG.ScalarModel.Lab (Ordinary)
open QG.Boson QG.Recognition QG.Canonical.InstalledSupply

namespace QG.Scalar.Measurements.Laboratory.SpareFactor

open private graph_inner from QG.Boson.Propagation
open private dialColumns_range_of_orthogonal from QG.Scalar.Laboratory.Dials.DialPacketAllocation
open private labGraph_unique labQuadratureQ labQuadratureP labQuadrature_raise
  labQuadrature_annihilate labQuadrature_factor_ne_zero labNumber_pred
  from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} {A : OscFrame w ι}

private def WorkingLadder {H : Hilbert} (V : (ι → ℕ) → Iso H x.H) : Prop :=
  ∀ i a v,
    let up := Real.sqrt ((a i : ℝ) + 1) • V (changeNumber a i (a i + 1)) v
    let down := Real.sqrt (a i : ℝ) • V (changeNumber a i (a i - 1)) v
    Graph (w.freeΦ (A.q i)).operator (V a v) (labQuadratureQ up down) ∧
      Graph (w.freeΦ (A.p i)).operator (V a v) (labQuadratureP up down)

private theorem working_zero_mem (D : Ordinary A) {H : Hilbert} {V : (ι → ℕ) → Iso H x.H}
    (hV : WorkingLadder (A := A) V) (v : H.E) : V 0 v ∈ range (D.V 0) := by
  apply dialColumns_range_of_orthogonal D.toColumns
  intro a ha u
  obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
    by_contra! h
    exact ha (funext fun i => Nat.eq_zero_of_le_zero (h i))
  let b := changeNumber a i (a i - 1)
  let up := Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) u
  let down := Real.sqrt (b i : ℝ) • D.V (changeNumber b i (b i - 1)) u
  let up₀ := V (changeNumber 0 i 1) v
  have hq : Graph (w.freeΦ (A.q i)).operator (D.V b u) (labQuadratureQ up down) :=
    (D.ladder i b u).1
  have hp : Graph (w.freeΦ (A.p i)).operator (D.V b u) (labQuadratureP up down) :=
    (D.ladder i b u).2
  have hq₀ : Graph (w.freeΦ (A.q i)).operator (V 0 v) (labQuadratureQ up₀ 0) := by
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul,
      Real.sqrt_zero, zero_smul] using (hV i 0 v).1
  have hp₀ : Graph (w.freeΦ (A.p i)).operator (V 0 v) (labQuadratureP up₀ 0) := by
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul,
      Real.sqrt_zero, zero_smul] using (hV i 0 v).2
  have hMatch : ⟪labQuadratureQ up down - Complex.I • labQuadratureP up down, V 0 v⟫_ℂ =
      ⟪D.V b u, labQuadratureQ up₀ 0 + Complex.I • labQuadratureP up₀ 0⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, Complex.conj_I, neg_mul, sub_neg_eq_add,
      inner_add_right, inner_smul_right, graph_inner _ hq hq₀, graph_inner _ hp hp₀]
  rw [labQuadrature_annihilate, inner_zero_right, labQuadrature_raise,
    inner_smul_left, mul_eq_zero] at hMatch
  have hUp := hMatch.resolve_left ((map_ne_zero (starRingEnd ℂ)).mpr labQuadrature_factor_ne_zero)
  change ⟪Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) u, V 0 v⟫_ℂ = 0 at hUp
  rw [labNumber_pred hi, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, mul_eq_zero] at hUp
  exact hUp.resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

private theorem working_intertwine [Fintype ι] (D : Ordinary A) {H : Hilbert}
    {V : (ι → ℕ) → Iso H x.H} (hV : WorkingLadder (A := A) V) :
    ∃ R : Iso H D.rem, ∀ a v, V a v = D.V a (R v) := by
  let Z := (D.V 0).toContinuousLinearMap
  let R₀ := Z.adjoint.comp (V 0).toContinuousLinearMap
  have hZero (v : H.E) : V 0 v = D.V 0 (R₀ v) := by
    obtain ⟨u, hu⟩ := working_zero_mem D hV v
    change V 0 v = D.V 0 (Z.adjoint (V 0 v))
    rw [← hu, adjointIso]
  let R : Iso H D.rem :=
    { toLinearMap := R₀.toLinearMap
      norm_map' := fun v => by
        change ‖R₀ v‖ = ‖v‖
        rw [← (D.V 0).norm_map, ← hZero v, (V 0).norm_map] }
  refine ⟨R, fun a v => ?_⟩
  let d (a : ι → ℕ) : ℕ := ∑ i, a i
  induction h : d a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases ha : a = 0
    · subst a
      exact hZero v
    obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
      by_contra! hn
      exact ha (funext fun i => Nat.eq_zero_of_le_zero (hn i))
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
    have hMapped := hV i b v
    dsimp only at hMapped
    rw [ih (d b) hd b rfl] at hMapped
    have hTarget := D.ladder i b (R v)
    have hq := labGraph_unique hMapped.1 hTarget.1
    have hp := labGraph_unique hMapped.2 hTarget.2
    have hStep := congrArg₂ (fun z z' : x.H.E => z - Complex.I • z') hq hp
    change labQuadratureQ _ _ - Complex.I • labQuadratureP _ _ =
      labQuadratureQ _ _ - Complex.I • labQuadratureP _ _ at hStep
    rw [labQuadrature_raise, labQuadrature_raise] at hStep
    have hUp := smul_right_injective x.H.E labQuadrature_factor_ne_zero hStep
    rw [labNumber_pred hi] at hUp
    exact smul_right_injective x.H.E (show Real.sqrt ((b i : ℝ) + 1) ≠ 0 by positivity) hUp

private theorem spare_total {κ : Type} (D : Ordinary A) (T : Columns x.H ((ι ⊕ κ) → ℕ))
    (V : (κ → ℕ) → Iso T.rem D.rem)
    (hV : ∀ b a v, T.V (Sum.elim a b) v = D.V a (V b v)) :
    Dense (Submodule.span ℂ (⋃ b, range (V b)) : Set D.rem.E) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply le_antisymm _ bot_le
  intro z hz
  rw [Submodule.mem_bot]
  apply (D.V 0).injective
  rw [map_zero]
  let E := {y : x.H.E // y ∈ ⋃ a, range (T.V a)}
  have hTotal : Total (fun y : E => y.val) := by
    rw [totalSpan, Subtype.range_coe_subtype]
    exact T.total
  apply eqByTotal hTotal
  rintro ⟨y, hy⟩
  obtain ⟨a, u, rfl⟩ := mem_iUnion.mp hy
  let l : ι → ℕ := a ∘ Sum.inl
  let r : κ → ℕ := a ∘ Sum.inr
  have ha : Sum.elim l r = a := by funext i; cases i <;> rfl
  change ⟪T.V a u, D.V 0 z⟫_ℂ = ⟪T.V a u, 0⟫_ℂ
  rw [← ha, hV, inner_zero_right]
  by_cases hl : l = 0
  · rw [hl, (D.V 0).inner_map_map]
    have hMem : V r u ∈ ⋃ b, range (V b) := mem_iUnion.mpr ⟨r, mem_range_self u⟩
    exact (Submodule.mem_orthogonal _ _).mp hz _
      (Submodule.le_topologicalClosure _ (Submodule.subset_span hMem))
  · exact D.orthogonal l 0 hl _ _

private theorem update_left {κ : Type} (a : ι → ℕ) (b : κ → ℕ) (i : ι) (k : ℕ) :
    changeNumber (Sum.elim a b) (.inl i) k = Sum.elim (changeNumber a i k) b := by
  funext j
  rcases j with j | j
  · by_cases hj : j = i <;> simp [changeNumber, hj]
  · simp [changeNumber]

/-- The prescribed joint ordinary ladder extension is a spare frame over
the originally supplied working columns, with both quadratures retained. -/
theorem exists_spare_frame [Fintype ι] (D : Ordinary A) {m : ℕ}
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b)
    (q p : (ι ⊕ Fin m) → Amp)
    (first : ∀ i, q (.inl i) = A.q i ∧ p (.inl i) = A.p i)
    (pairs : Shift q p)
    (species : ∀ i, (ScalarOnly (q i) ∧ ScalarOnly (p i)) ∨ (TensorOnly (q i) ∧ TensorOnly (p i)))
    (spans : ∀ f, QG.Canonical.Spares.finitePlane A f ↔
      ∃ h ∈ Submodule.span ℝ (range q ∪ range p), f =ᵐ[MeasureTheory.volume] h) :
    ∃ F : QG.Canonical.Spares.Frame D m, F.q = q ∧ F.p = p := by
  obtain ⟨T, hT⟩ := Fields.ordinary_ladders a S b hx w pairs
  have hWorking (z : Fin m → ℕ) : WorkingLadder (A := A) (fun a => T.V (Sum.elim a z)) := by
    intro i u v
    have hId (v : x.H.E) : (LinearIsometryEquiv.refl ℂ x.H.E) v = v := rfl
    simpa only [hId, Sum.elim_inl, update_left, (first i).1, (first i).2, labQuadratureQ, labQuadratureP]
      using hT (.inl i) (Sum.elim u z) v
  choose V hV using fun z => working_intertwine D (hWorking z)
  let spare : Columns D.rem (Fin m → ℕ) :=
    { rem := T.rem
      V := V
      orthogonal := by
        intro b b' hbb' u v
        rw [← (D.V 0).inner_map_map, ← hV, ← hV]
        exact T.orthogonal _ _ (fun h => hbb' (funext fun i => congrFun h (.inr i))) u v
      total := spare_total D T V hV }
  have hSplit (n : (ι ⊕ Fin m) → ℕ) (v : T.rem.E) :
      T.V n v = D.V (n ∘ Sum.inl) (spare.V (n ∘ Sum.inr) v) := by
    have hn : Sum.elim (n ∘ Sum.inl) (n ∘ Sum.inr) = n := by
      funext i
      cases i <;> rfl
    exact hn ▸ hV (n ∘ Sum.inr) (n ∘ Sum.inl) v
  exact ⟨⟨T, q, p, first, pairs, species, spans, spare, LinearIsometryEquiv.refl ℂ T.rem.E,
    hSplit, hT⟩, rfl, rfl⟩

end QG.Scalar.Measurements.Laboratory.SpareFactor
