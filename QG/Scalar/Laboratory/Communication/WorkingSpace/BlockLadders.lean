import QG.Scalar.Laboratory.Controls.LabOpeningGauge

/-! Multiplicities of an occupation slice under its own exact quadratures. -/

noncomputable section

open Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.InstalledSupply
open private graph_inner from QG.Boson.Propagation
open private dialColumns_range_of_orthogonal from QG.Scalar.Laboratory.Dials.DialPacketAllocation
open private labGraph_unique labQuadratureQ labQuadratureP labQuadrature_raise
  labQuadrature_annihilate labQuadrature_factor_ne_zero labNumber_pred
  from QG.Scalar.Laboratory.Controls.LabOrdinarySpectator

variable {c : Constants} {x : Realized c} {ι : Type}

private def SliceLadders {H : Hilbert} (V : (ι → ℕ) → Iso H x.H)
    (Q A : ι → Spectrum x.H) : Prop :=
  ∀ i a v,
    let up := Real.sqrt ((a i : ℝ) + 1) • V (changeNumber a i (a i + 1)) v
    let down := Real.sqrt (a i : ℝ) • V (changeNumber a i (a i - 1)) v
    Graph (Q i).operator (V a v) (labQuadratureQ up down) ∧
      Graph (A i).operator (V a v) (labQuadratureP up down)

private theorem slice_zero_range (D : Columns x.H (ι → ℕ)) {H : Hilbert}
    {V : (ι → ℕ) → Iso H x.H} {Q A : ι → Spectrum x.H}
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (A i) i)
    (hV : SliceLadders V Q A) (v : H.E) :
    V 0 v ∈ range (D.V 0) := by
  apply dialColumns_range_of_orthogonal D
  intro a ha u
  obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
    by_contra! hn
    exact ha (funext fun i => Nat.eq_zero_of_le_zero (hn i))
  let b := changeNumber a i (a i - 1)
  let up := Real.sqrt ((b i : ℝ) + 1) • D.V (changeNumber b i (b i + 1)) u
  let down := Real.sqrt (b i : ℝ) • D.V (changeNumber b i (b i - 1)) u
  let up₀ := V (changeNumber 0 i 1) v
  have hq : Graph (Q i).operator (D.V b u) (labQuadratureQ up down) :=
    (hD i b u).1
  have hp : Graph (A i).operator (D.V b u) (labQuadratureP up down) :=
    (hD i b u).2
  have hq₀ : Graph (Q i).operator (V 0 v) (labQuadratureQ up₀ 0) := by
    simpa only [Pi.zero_apply, Nat.cast_zero, zero_add, Real.sqrt_one, one_smul,
      Real.sqrt_zero, zero_smul] using (hV i 0 v).1
  have hp₀ : Graph (A i).operator (V 0 v) (labQuadratureP up₀ 0) := by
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

private theorem slice_intertwine [Fintype ι] (D : Columns x.H (ι → ℕ)) {H : Hilbert}
    {V : (ι → ℕ) → Iso H x.H} {Q A : ι → Spectrum x.H}
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (A i) i)
    (hV : SliceLadders V Q A) : ∃ R : Iso H D.rem, ∀ a v, V a v = D.V a (R v) := by
  let Z := (D.V 0).toContinuousLinearMap
  let R₀ := Z.adjoint.comp (V 0).toContinuousLinearMap
  have hZero (v : H.E) : V 0 v = D.V 0 (R₀ v) := by
    obtain ⟨u, hu⟩ := slice_zero_range D hD hV v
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
    have hTarget := hD i b (R v)
    have hq := labGraph_unique hMapped.1 hTarget.1
    have hp := labGraph_unique hMapped.2 hTarget.2
    have hStep := congrArg₂ (fun z z' : x.H.E => z - Complex.I • z') hq hp
    change labQuadratureQ _ _ - Complex.I • labQuadratureP _ _ =
      labQuadratureQ _ _ - Complex.I • labQuadratureP _ _ at hStep
    rw [labQuadrature_raise, labQuadrature_raise] at hStep
    have hUp := smul_right_injective x.H.E labQuadrature_factor_ne_zero hStep
    rw [labNumber_pred hi] at hUp
    exact smul_right_injective x.H.E (show Real.sqrt ((b i : ℝ) + 1) ≠ 0 by positivity) hUp

private theorem slice_intertwine_of_update [Fintype ι] {κ : Type}
    (P : Columns x.H (κ → ℕ)) (D : Columns x.H (ι → ℕ)) (J : Unitary x.H x.H)
    (e : (ι → ℕ) → κ → ℕ) (j : ι → κ)
    (hcoord : ∀ a i, e a (j i) = a i)
    (hupdate : ∀ a i k, changeNumber (e a) (j i) k = e (changeNumber a i k))
    {Q A : ι → Spectrum x.H}
    (hP : ∀ i, ladderAt P J (Q i) (A i) (j i))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (A i) i) :
    ∃ R : Iso P.rem D.rem, ∀ a v, J (P.V (e a) v) = D.V a (R v) := by
  let V (a : ι → ℕ) : Iso P.rem x.H := J.toLinearIsometry.comp (P.V (e a))
  have hV_apply (a : ι → ℕ) (v : P.rem.E) : V a v = J (P.V (e a) v) := rfl
  have hV : SliceLadders V Q A := by
    intro i a v
    have hre (t : ℝ) (u : x.H.E) : J (t • u) = t • J u := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    simpa only [hV_apply,
      labQuadratureQ, labQuadratureP, hcoord, hupdate, hre, map_add, map_sub, map_smul]
      using hP i (e a) v
  exact slice_intertwine D hD hV

variable {α β : Type}

private theorem block_update_left (a : α → ℕ) (b : β → ℕ) (i : α) (k : ℕ) :
    changeNumber (Sum.elim a b) (.inl i) k = Sum.elim (changeNumber a i k) b := by
  funext j
  rcases j with j | j
  · by_cases hj : j = i <;> simp [changeNumber, hj]
  · simp [changeNumber]

private theorem block_update_right (a : α → ℕ) (b : β → ℕ) (i : β) (k : ℕ) :
    changeNumber (Sum.elim a b) (.inr i) k = Sum.elim a (changeNumber b i k) := by
  funext j
  rcases j with j | j
  · simp [changeNumber]
  · by_cases hj : j = i <;> simp [changeNumber, hj]

/-- Holding the right occupation fixed gives one left multiplicity isometry
for every occupation in the left ladder. -/
theorem blockLadders_left [Fintype α] (P : Columns x.H ((α ⊕ β) → ℕ))
    (D : Columns x.H (α → ℕ)) (J : Unitary x.H x.H) {Q A : α → Spectrum x.H}
    (hP : ∀ i, ladderAt P J (Q i) (A i) (.inl i))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (A i) i)
    (b : β → ℕ) :
    ∃ R : Iso P.rem D.rem, ∀ a v, J (P.V (Sum.elim a b) v) = D.V a (R v) :=
  slice_intertwine_of_update P D J (fun a => Sum.elim a b) Sum.inl
    (fun _ _ => rfl) (fun a => block_update_left a b) hP hD

/-- Holding the left occupation fixed gives one right multiplicity isometry
for every occupation in the right ladder. -/
theorem blockLadders_right [Fintype β] (P : Columns x.H ((α ⊕ β) → ℕ))
    (F : Columns x.H (β → ℕ)) (K : Unitary x.H x.H) {Q A : β → Spectrum x.H}
    (hP : ∀ i, ladderAt P K (Q i) (A i) (.inr i))
    (hF : ∀ i, ladderAt F (LinearIsometryEquiv.refl ℂ x.H.E) (Q i) (A i) i)
    (a : α → ℕ) :
    ∃ R : Iso P.rem F.rem, ∀ b v, K (P.V (Sum.elim a b) v) = F.V b (R v) :=
  slice_intertwine_of_update P F K (fun b => Sum.elim a b) Sum.inr
    (fun _ _ => rfl) (block_update_right a) hP hF

end QG.Scalar.Measurements.Laboratory
