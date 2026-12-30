import QG.Scalar.Laboratory.Controls.LabPressedWriter
import QG.Scalar.Laboratory.Controls.LabTerminalLocality
import QG.Witness.Processing
import QG.Witness.Split

/-! A normal read of the original occupation columns. Valid coherent
words share an environment only when their untouched occupations agree.
Every invalid occupation has its own environment index. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition
open private columnsHilbertSum from QG.Scalar.Laboratory.Controls.StockState

private theorem labRead_ket_inner {α : Type} [Fintype α] (i j : α) :
    ⟪ket i, ket j⟫_ℂ = if i = j then 1 else 0 :=
  (orthonormal_iff_ite.mp (EuclideanSpace.basisFun α ℂ).orthonormal) i j

private theorem labRead_single_inner {H : Hilbert} {α : Type} (i j : α) (u v : H.E) :
    ⟪(lp.single 2 i u : Idle H α), lp.single 2 j v⟫_ℂ =
      if i = j then ⟪u, v⟫_ℂ else 0 := by
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j <;> simp [h]

private theorem labOccupationChannel_exists {H : Hilbert} {ι α β : Type}
    [Fintype α] [Countable β] (T : Columns H ι) (r : ι → α) (e : ι → β)
    (hinj : Function.Injective (fun a => (r a, e a))) :
    ∃ D : Channel H (Register α), ∀ a b u v B,
      ⟪T.V a u, D.pull B (T.V b v)⟫_ℂ =
        if e a = e b then ⟪ket (r a), B (ket (r b))⟫_ℂ * ⟪u, v⟫_ℂ else 0 := by
  obtain ⟨K, ⟨J⟩⟩ := hasSplit (joint T.rem β) (Register α)
  let F (a : ι) (v : T.rem.E) : K.E := J.pair (lp.single 2 (e a) v) (ket (r a))
  have hInner (a b : ι) (u v : T.rem.E) :
      ⟪F a u, F b v⟫_ℂ =
        (if r a = r b then 1 else 0) * (if e a = e b then ⟪u, v⟫_ℂ else 0) := by
    dsimp only [F]
    rw [J.inner, labRead_ket_inner, labRead_single_inner, mul_comm]
  let L (a : ι) : Iso T.rem K :=
    ⟨(pairWith J (ket (r a))).toLinearMap.comp
        (lp.singleContinuousLinearMap ℂ (fun _ : β => T.rem.E) 2 (e a)).toLinearMap,
      fun v => by
        change ‖J.pair (lp.single 2 (e a) v) (ket (r a))‖ = ‖v‖
        rw [pairNorm, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
        have hk : ‖ket (r a)‖ = 1 := (EuclideanSpace.basisFun α ℂ).orthonormal.norm_eq_one _
        rw [hk, mul_one]⟩
  have hL (a : ι) (u : T.rem.E) : L a u = F a u := rfl
  have hOrth : OrthogonalFamily ℂ (fun _ : ι => T.rem.E) L := by
    intro a b hab u v
    rw [hL, hL, hInner]
    by_cases hr : r a = r b
    · rw [ite_eq_right (fun he => hab (hinj (Prod.ext hr he))), mul_zero]
    · rw [ite_eq_right hr, zero_mul]
  let V : Iso H K := hOrth.linearIsometry.comp (columnsHilbertSum T).linearIsometryEquiv.toLinearIsometry
  have hV (a : ι) (u : T.rem.E) : V (T.V a u) = F a u := by
    let U := (columnsHilbertSum T).linearIsometryEquiv
    have hU : U (T.V a u) = lp.single 2 a u := by
      apply U.symm.injective
      rw [U.symm_apply_apply, (columnsHilbertSum T).linearIsometryEquiv_symm_apply_single]
    change hOrth.linearIsometry (U (T.V a u)) = _
    rw [hU, OrthogonalFamily.linearIsometry_apply_single, hL]
  refine ⟨process J.right V, fun a b u v B => ?_⟩
  change ⟪T.V a u, sandwich V.toContinuousLinearMap (J.right.pull B) (T.V b v)⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪V (T.V a u), J.right.pull B (V (T.V b v))⟫_ℂ = _
  rw [hV, hV]
  simp only [F, J.second, J.inner, labRead_single_inner]
  rw [mul_comm, mul_ite, mul_zero]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

/-- The literal recorded occupation pair on the full original columns. -/
theorem labRecords_exists (T : OscFrame w ι) (W : Writers ι) :
    ∃ D : Channel x.H (Register Report), Canonical.Timing.records T W D := by
  obtain ⟨D, hD⟩ := labOccupationChannel_exists T.toColumns (Canonical.Timing.readPair W) id
    (fun _ _ h => congrArg Prod.snd h)
  refine ⟨D, fun a b u v B => ?_⟩
  rw [hD]
  simp only [id_eq]
  split_ifs with h
  · subst b
    rfl
  · rfl

/-- The original occupation event, including joint blank rail events,
is a normal sharp projection on the full physical space. -/
theorem labOccupationCheck_exists (T : OscFrame w ι) (S : Set (ι → ℕ)) :
    ∃ P : Op x.H, T.check S P := by
  let r (a : ι → ℕ) : Bool := decide (a ∈ S)
  obtain ⟨D, hD⟩ := labOccupationChannel_exists T.toColumns r id
    (fun _ _ h => congrArg Prod.snd h)
  refine ⟨D.pull (diag true), fun b v => ?_⟩
  apply eqByTotal (labColumnTotal T.toColumns)
  rintro ⟨a, u⟩
  change ⟪T.V a u, D.pull (diag true) (T.V b v)⟫_ℂ =
    ⟪T.V a u, if b ∈ S then T.V b v else 0⟫_ℂ
  rw [hD]
  simp only [id_eq]
  by_cases hab : a = b
  · subst a
    rw [ite_eq_left rfl]
    by_cases hb : b ∈ S
    · have hr : r b = true := decide_eq_true hb
      rw [hr, ite_eq_left hb, (T.V b).inner_map_map]
      rw [show (diag true) (ket true) = (⟪ket true, ket true⟫_ℂ) • ket true by rfl,
        inner_smul_right]
      have hk : ⟪ket true, ket true⟫_ℂ = 1 := (labRead_ket_inner true true).trans (by simp)
      rw [hk, one_mul, one_mul]
    · have hr : r b = false := decide_eq_false hb
      rw [hr, ite_eq_right hb, inner_zero_right]
      rw [show (diag true) (ket false) = (⟪ket true, ket false⟫_ℂ) • ket true by rfl,
        inner_smul_right]
      have hk : ⟪ket true, ket false⟫_ℂ = 0 := (labRead_ket_inner true false).trans (by simp)
      rw [hk, zero_mul, zero_mul]
  · rw [ite_eq_right hab]
    split_ifs
    · exact (T.orthogonal _ _ hab u v).symm
    · rw [inner_zero_right]

private def labReadEnvironment (I : Rails ι) (R : (ι → ℕ) → Report)
    (quantum : Bool) (a : ι → ℕ) : (ι → ℕ) ⊕ (ι → ℕ) :=
  if quantum ∧ R a ≠ none then .inl (fun i => if i ∈ range (Function.uncurry I) then 0 else a i)
  else .inr a

omit [Fintype ι] in
private theorem labReadEnvironment_eq (I : Rails ι) (R : (ι → ℕ) → Report)
    (quantum : Bool) (a b : ι → ℕ) :
    labReadEnvironment I R quantum a = labReadEnvironment I R quantum b ↔
      if quantum ∧ R a ≠ none ∧ R b ≠ none then
        ∀ i, i ∉ range (Function.uncurry I) → a i = b i else a = b := by
  by_cases ha : quantum ∧ R a ≠ none <;> by_cases hb : quantum ∧ R b ≠ none
  · have h : quantum ∧ R a ≠ none ∧ R b ≠ none := ⟨ha.1, ha.2, hb.2⟩
    simp only [labReadEnvironment, ite_eq_left ha, ite_eq_left hb, ite_eq_left h, Sum.inl.injEq]
    refine ⟨fun he i hi => ?_, fun he => funext fun i => ?_⟩
    · simpa only [ite_eq_right hi] using congrFun he i
    · by_cases hi : i ∈ range (Function.uncurry I) <;> simp [hi, he]
  · have h : ¬(quantum ∧ R a ≠ none ∧ R b ≠ none) := fun h => hb ⟨h.1, h.2.2⟩
    simp only [labReadEnvironment, ite_eq_left ha, ite_eq_right hb, ite_eq_right h, Sum.inl_ne_inr, false_iff]
    rintro rfl
    exact hb ha
  · have h : ¬(quantum ∧ R a ≠ none ∧ R b ≠ none) := fun h => ha ⟨h.1, h.2.1⟩
    simp only [labReadEnvironment, ite_eq_right ha, ite_eq_left hb, ite_eq_right h, Sum.inr_ne_inl, false_iff]
    rintro rfl
    exact ha hb
  · have h : ¬(quantum ∧ R a ≠ none ∧ R b ≠ none) := fun h => ha ⟨h.1, h.2.1⟩
    simp only [labReadEnvironment, ite_eq_right ha, ite_eq_right hb, ite_eq_right h, Sum.inr.injEq]

omit [Fintype ι] in
private theorem labQuantumRead_rails (I : Rails ι) {a b : ι → ℕ}
    (ha : quantumRead I a ≠ none) (hb : quantumRead I b ≠ none)
    (hr : quantumRead I a = quantumRead I b) : ∀ t k, a (I t k) = b (I t k) := by
  have h₁ : ∀ t k, a (I t k) < 2 := by
    by_contra! h
    obtain ⟨t, k, hk⟩ := h
    exact ha (dite_eq_right (fun h' => (not_lt_of_ge hk) (h' t k)))
  have h₂ : ∀ t k, b (I t k) < 2 := by
    by_contra! h
    obtain ⟨t, k, hk⟩ := h
    exact hb (dite_eq_right (fun h' => (not_lt_of_ge hk) (h' t k)))
  rw [quantumRead, quantumRead, dite_eq_left h₁, dite_eq_left h₂] at hr
  simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at hr
  intro t k
  have h : values I a t = values I b t := by
    cases t
    · exact hr.1.1
    · exact hr.1.2
  unfold values at h
  have ha₀ := h₁ t false
  have ha₁ := h₁ t true
  have hb₀ := h₂ t false
  have hb₁ := h₂ t true
  cases k <;> omega

/-- The terminal channel reads the original physical frame. Valid rail
words retain their full coherences visible to the report, with all
untouched occupations held fixed. Invalid words and classical writes
use the exact diagonal law of `Terminal`. -/
theorem labTerminal_exists (T : OscFrame w ι) (I : Rails ι) (W : Writers ι)
    (quantum : Bool) : ∃ D : Channel x.H (Register Report), Terminal T I W quantum D := by
  let R := if quantum then quantumRead I else writerRead W
  let e := labReadEnvironment I R quantum
  have hInj : Function.Injective (fun a => (R a, e a)) := by
    intro a b h
    have hr := congrArg Prod.fst h
    have he := (labReadEnvironment_eq I R quantum a b).mp (congrArg Prod.snd h)
    by_cases hp : quantum ∧ R a ≠ none ∧ R b ≠ none
    · rw [ite_eq_left hp] at he
      have hR : R = quantumRead I := ite_eq_left hp.1
      funext i
      by_cases hi : i ∈ range (Function.uncurry I)
      · obtain ⟨⟨t, k⟩, rfl⟩ := hi
        have ha : quantumRead I a ≠ none := by simpa only [← hR] using hp.2.1
        have hb : quantumRead I b ≠ none := by simpa only [← hR] using hp.2.2
        have hr' : quantumRead I a = quantumRead I b := by simpa only [← hR] using hr
        exact labQuantumRead_rails I ha hb hr' t k
      · exact he i hi
    · rwa [ite_eq_right hp] at he
  obtain ⟨D, hD⟩ := labOccupationChannel_exists T.toColumns R e hInj
  refine ⟨D, fun a b u v B => ?_⟩
  dsimp only
  rw [hD]
  have he : e a = e b ↔ (if quantum ∧ R a ≠ none ∧ R b ≠ none then
      ∀ i, i ∉ range (Function.uncurry I) → a i = b i else a = b) :=
    labReadEnvironment_eq I R quantum a b
  by_cases hs : e a = e b
  · rw [ite_eq_left hs, ite_eq_left (he.mp hs)]
  · rw [ite_eq_right hs, ite_eq_right (he.not.mp hs)]

omit [Fintype ι] in
/-- Reading the freshly pressed rails returns precisely the original
letter when the incoming addressed occupations are zero. -/
theorem labQuantumRead_pressed (I : Rails ι) (hI : live I) (l : ScalarModel.Lab.Letter)
    (a : ι → ℕ) (hBlank : ∀ t k, a (I t k) = 0) :
    quantumRead I (pressed I l a) = recorded .first l := by
  have hPress (t k : Bool) : pressed I l a (I t k) = bits l t k := by
    rw [labPressed_apply_rail I hI, hBlank, mul_zero, zero_add]
  have hValid (t k : Bool) : pressed I l a (I t k) < 2 := by
    rw [hPress]
    unfold bits digit
    have h := (if t then l.2 else l.1).isLt
    cases k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [quantumRead, dite_eq_left hValid]
  apply congrArg (fun q : ScalarModel.Lab.Letter => some (some q, none))
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [values, hPress, bits, digit, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- One terminal decoder at the installed setting and supported-label
ball, independently of the opening date and input state. -/
theorem labInstalledTerminal_exists (T : Installation w ι) {S : ℝ} {n : ℕ}
    (s : Program) (k : Use) (hT : Addressed T S n) :
    ∃ D : Channel x.H (Register Report),
      Terminal T.modes (T.rails s k) (T.write s) ((s.coherent && s.writer) || k == .entry) D ∧
      Accessible (supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n * c.length))) D.pull := by
  obtain ⟨D, hD⟩ := labTerminal_exists T.modes (T.rails s k) (T.write s)
    ((s.coherent && s.writer) || k == .entry)
  exact ⟨D, hD, labInstalledTerminal_accessible T s k hT hD⟩

/-- The paired and record calibrations have the original record decoder
in their common installed read ball. -/
theorem labInstalledRecords_exists (T : Installation w ι) {S : ℝ} {n : ℕ}
    (s : Program) (hT : Addressed T S n) :
    ∃ D : Channel x.H (Register Report), Canonical.Timing.records T.modes (T.write s) D ∧
      Accessible (supportedLabels x (Metric.ball (c.length • readPoint s S) (c.length * cell S n))) D.pull := by
  obtain ⟨D, hD⟩ := labRecords_exists T.modes (T.write s)
  exact ⟨D, hD, labInstalledRecords_accessible T s hT hD⟩

end QG.Scalar.Laboratory
