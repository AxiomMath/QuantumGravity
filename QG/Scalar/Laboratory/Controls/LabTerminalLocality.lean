import QG.Scalar.Laboratory.Controls.LabOpeningLocality

/-! Accessibility of the frozen terminal and record matrix laws. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition QG.Canonical.Timing
open private matrixEntry matrix_clear clear sliceSupport_cell from QG.Scalar.Laboratory.Controls.LabOpeningLocality
open private columnsHilbertSum from QG.Scalar.Laboratory.Controls.StockState

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} (T : OscFrame w ι)

private def keep (I : Finset ι) (a : ι → ℕ) (i : ι) := if i ∈ I then a i else 0

private def merge (I : Finset ι) (a b : ι → ℕ) (i : ι) := if i ∈ I then a i else b i

private theorem keep_eq {I : Finset ι} {a b : ι → ℕ} :
    keep I a = keep I b ↔ ∀ i ∈ I, a i = b i := by
  constructor
  · intro h i hi
    simpa [keep, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ I <;> simp [keep, hi, h]

private theorem clear_eq {I : Finset ι} {a b : ι → ℕ} :
    clear I a = clear I b ↔ ∀ i ∉ I, a i = b i := by
  constructor
  · intro h i hi
    simpa [clear, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ I <;> simp [clear, hi, h]

private theorem occupation_eq_of_keep_clear {I : Finset ι} {a b : ι → ℕ}
    (h₁ : keep I a = keep I b) (h₂ : clear I a = clear I b) : a = b := by
  funext i
  by_cases hi : i ∈ I
  · exact keep_eq.mp h₁ i hi
  · exact clear_eq.mp h₂ i hi

@[simp] private theorem keep_merge (I : Finset ι) (a b : ι → ℕ) :
    keep I (merge I a b) = keep I a :=
  keep_eq.mpr fun i hi => by simp [merge, hi]

@[simp] private theorem clear_merge (I : Finset ι) (a b : ι → ℕ) :
    clear I (merge I a b) = clear I b :=
  clear_eq.mpr fun i hi => by simp [merge, hi]

private def coordinate (z : x.H.E) (a : ι → ℕ) : T.rem.E :=
  (columnsHilbertSum T.toColumns).linearIsometryEquiv z a

private theorem coordinate_inner (z : x.H.E) (a : ι → ℕ) (u : T.rem.E) :
    ⟪u, coordinate T z a⟫_ℂ = ⟪T.V a u, z⟫_ℂ := by
  let E := (columnsHilbertSum T.toColumns).linearIsometryEquiv
  have h : E.symm (lp.single 2 a u) = T.V a u :=
    (columnsHilbertSum T.toColumns).linearIsometryEquiv_symm_apply_single u
  rw [← h, ← E.inner_map_map, E.apply_symm_apply, lp.inner_single_left]
  rfl

private theorem composition_entry (F G : Op x.H) (n m : ι → ℕ) (u v : T.rem.E) :
    matrixEntry T (F * G) n m u v =
      ∑' j, matrixEntry T F n j u (coordinate T (G (T.V m v)) j) := by
  let E := (columnsHilbertSum T.toColumns).linearIsometryEquiv
  let L := (innerSL ℂ (T.V n u)).comp F
  have h := (columnsHilbertSum T.toColumns).hasSum_linearIsometryEquiv_symm (E (G (T.V m v)))
  have h₀ : HasSum (fun j => T.V j (coordinate T (G (T.V m v)) j)) (G (T.V m v)) := by
    simpa only [E, coordinate, LinearIsometryEquiv.symm_apply_apply] using h
  exact (h₀.mapL L).tsum_eq.symm

/-- A bounded occupation matrix on the addressed modes, tensored with the
identity on all other occupations and the original multiplicity, commutes
with every bounded operator commuting with the two physical lines there. -/
theorem labAddressedMatrix_commutes (F B : Op x.H) (I : Finset ι)
    (hc : ∀ i ∈ I, (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i)))))
    (f : (ι → ℕ) → (ι → ℕ) → ℂ)
    (hf : ∀ n m u v, ⟪T.V n u, F (T.V m v)⟫_ℂ =
      if (∀ i ∉ I, n i = m i) then
        f (fun i => if i ∈ I then n i else 0) (fun i => if i ∈ I then m i else 0) * ⟪u,v⟫_ℂ
      else 0) :
    Commute F B := by
  have hF (n m : ι → ℕ) (u v : T.rem.E) :
      matrixEntry T F n m u v =
        if clear I n = clear I m then f (keep I n) (keep I m) * ⟪u,v⟫_ℂ else 0 := by
    rw [clear_eq]
    exact hf n m u v
  have hB (n m : ι → ℕ) (u v : T.rem.E) :
      matrixEntry T B n m u v =
        if keep I n = keep I m then matrixEntry T B (clear I n) (clear I m) u v else 0 := by
    simpa only [keep_eq] using matrix_clear T B I hc n m u v
  have hcoord (n m : ι → ℕ) (v : T.rem.E) :
      coordinate T (F (T.V m v)) n =
        if clear I n = clear I m then f (keep I n) (keep I m) • v else 0 := by
    apply ext_inner_left ℂ
    intro u
    rw [coordinate_inner]
    change matrixEntry T F n m u v = _
    rw [hF]
    split_ifs <;> simp [inner_smul_right]
  apply onTotal (labColumnTotal T.toColumns)
  rintro ⟨m, v⟩
  apply eqByTotal (labColumnTotal T.toColumns)
  rintro ⟨n, u⟩
  change matrixEntry T (F * B) n m u v = matrixEntry T (B * F) n m u v
  rw [composition_entry, composition_entry,
    tsum_eq_single (merge I m n), tsum_eq_single (merge I n m)]
  · rw [hF, clear_merge, ite_eq_left rfl, keep_merge, coordinate_inner]
    change f (keep I n) (keep I m) * matrixEntry T B (merge I m n) m u v = _
    rw [hcoord, clear_merge, ite_eq_left rfl, keep_merge]
    have hmul (a b : ι → ℕ) (z : ℂ) :
        matrixEntry T B a b u (z • v) = z * matrixEntry T B a b u v := by
      simp [matrixEntry, map_smul]
    rw [hmul, hB (merge I m n) m, hB n (merge I n m)]
    simp only [clear_merge, keep_merge, ite_true]
  · intro j hj
    rw [hcoord]
    by_cases h : clear I j = clear I m
    · rw [ite_eq_left h, hB, ite_eq_right]
      exact fun he => hj (occupation_eq_of_keep_clear (he.symm.trans (keep_merge I n m).symm)
        (h.trans (clear_merge I n m).symm))
    · rw [ite_eq_right h]
      simp [matrixEntry]
  · intro j hj
    rw [hF]
    by_cases h : clear I n = clear I j
    · rw [ite_eq_left h, coordinate_inner]
      change f (keep I n) (keep I j) * matrixEntry T B j m u v = 0
      rw [hB, ite_eq_right, mul_zero]
      exact fun he => hj (occupation_eq_of_keep_clear (he.trans (keep_merge I m n).symm)
        (h.symm.trans (clear_merge I m n).symm))
    · rw [ite_eq_right h]

private theorem readLaw_accessible_generated (I : Finset ι) (G : Algebra x.H)
    (hG : ∀ i ∈ I, (∀ t : ℝ, unitaryOp (w.W (t • T.q i)) ∈ G) ∧
      (∀ t : ℝ, unitaryOp (w.W (t • T.p i)) ∈ G))
    (quantum : Bool) (R : (ι → ℕ) → Report) (hR : ∀ a, R (keep I a) = R a)
    (D : Channel x.H (Register Report))
    (hLaw : ∀ a b u v X, ⟪T.V a u, D.pull X (T.V b v)⟫_ℂ =
      if (if quantum ∧ R a ≠ none ∧ R b ≠ none then ∀ i ∉ I, a i = b i else a = b)
      then ⟪ket (R a), X (ket (R b))⟫_ℂ * ⟪u,v⟫_ℂ else 0) :
    Accessible (generated G) D.pull := by
  intro X B hB
  apply labAddressedMatrix_commutes T (D.pull X) B I
    (fun i hi => ⟨fun t => hB _ (Or.inl ((hG i hi).1 t)),
      fun t => hB _ (Or.inl ((hG i hi).2 t))⟩)
    (fun a b => if (quantum ∧ R a ≠ none ∧ R b ≠ none) ∨ a = b
      then ⟪ket (R a), X (ket (R b))⟫_ℂ else 0)
  intro a b u v
  rw [hLaw]
  change _ = if (∀ i ∉ I, a i = b i) then
    (if (quantum ∧ R (keep I a) ≠ none ∧ R (keep I b) ≠ none) ∨ keep I a = keep I b
      then ⟪ket (R (keep I a)), X (ket (R (keep I b)))⟫_ℂ else 0) * ⟪u,v⟫_ℂ else 0
  simp only [hR]
  by_cases ho : ∀ i ∉ I, a i = b i
  · by_cases hq : quantum ∧ R a ≠ none ∧ R b ≠ none
    · simp [hq]
    · have he : keep I a = keep I b ↔ a = b :=
        ⟨fun h => occupation_eq_of_keep_clear h (clear_eq.mpr ho), fun h => congrArg (keep I) h⟩
      by_cases hab : a = b <;> simp [hq, he, hab]
  · have hab : a ≠ b := fun he => ho (fun i _ => congrFun he i)
    by_cases hq : quantum ∧ R a ≠ none ∧ R b ≠ none <;> simp [hq, ho, hab]

private def railsSet (I : Rails ι) : Finset ι :=
  Finset.univ.image (Function.uncurry I)

private def writersSet (W : Writers ι) : Finset ι :=
  Finset.univ.image (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2)

private theorem mem_railsSet (I : Rails ι) (i : ι) :
    i ∈ railsSet I ↔ i ∈ range (Function.uncurry I) := by
  simp [railsSet, Set.mem_range]

private theorem mem_writersSet (W : Writers ι) (i : ι) :
    i ∈ writersSet W ↔ i ∈ range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2) := by
  simp [writersSet, Set.mem_range]

private theorem quantumRead_keep (I : Rails ι) (a : ι → ℕ) :
    quantumRead I (keep (railsSet I) a) = quantumRead I a := by
  have h (t b : Bool) : keep (railsSet I) a (I t b) = a (I t b) := by
    simp [keep, mem_railsSet, show I t b ∈ range (Function.uncurry I) from ⟨(t, b), rfl⟩]
  simp only [quantumRead, values, h]

private def recordCoordinates : Writers (Bool × Bool × Fin 4) := fun t b i => (t, b, i)

private theorem same_record_coordinates (W : Writers ι) (a : ι → ℕ) :
    (fun p : Bool × Bool × Fin 4 => keep (writersSet W) a (W p.1 p.2.1 p.2.2)) =
      (fun p : Bool × Bool × Fin 4 => a (W p.1 p.2.1 p.2.2)) := by
  funext p
  have h : W p.1 p.2.1 p.2.2 ∈ writersSet W :=
    (mem_writersSet W _).2 ⟨p, rfl⟩
  simp [keep, h]

private theorem writerRead_keep (W : Writers ι) (a : ι → ℕ) :
    writerRead W (keep (writersSet W) a) = writerRead W a := by
  change writerRead recordCoordinates (fun p => keep (writersSet W) a (W p.1 p.2.1 p.2.2)) =
    writerRead recordCoordinates (fun p => a (W p.1 p.2.1 p.2.2))
  rw [same_record_coordinates]

private theorem readPair_keep (W : Writers ι) (a : ι → ℕ) :
    readPair W (keep (writersSet W) a) = readPair W a := by
  change readPair recordCoordinates (fun p => keep (writersSet W) a (W p.1 p.2.1 p.2.2)) =
    readPair recordCoordinates (fun p => a (W p.1 p.2.1 p.2.2))
  rw [same_record_coordinates]

variable [Fintype ι]

/-- The exact terminal law is accessible in any algebra generated by a set
containing both physical lines on each addressed rail or record slot. -/
theorem labTerminal_accessible_generated {I : Rails ι} {W : Writers ι}
    {quantum : Bool} {D : Channel x.H (Register Report)} (hD : Terminal T I W quantum D)
    (G : Algebra x.H)
    (hG : ∀ i ∈ (if quantum then range (Function.uncurry I)
      else range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2)),
      (∀ t : ℝ, unitaryOp (w.W (t • T.q i)) ∈ G) ∧
      (∀ t : ℝ, unitaryOp (w.W (t • T.p i)) ∈ G)) :
    Accessible (generated G) D.pull := by
  cases quantum
  · refine readLaw_accessible_generated T (writersSet W) G (fun i hi => ?_) false
      (writerRead W) (writerRead_keep W) D ?_
    · exact hG i ((mem_writersSet W i).mp hi)
    · simpa [Terminal] using hD
  · refine readLaw_accessible_generated T (railsSet I) G (fun i hi => ?_) true
      (quantumRead I) (quantumRead_keep I) D ?_
    · exact hG i ((mem_railsSet I i).mp hi)
    · simpa [Terminal, mem_railsSet] using hD

/-- The exact `Timing.records` matrix law is accessible from the two
physical lines on every addressed record slot. -/
theorem labRecords_accessible_generated {W : Writers ι}
    {D : Channel x.H (Register Report)} (hD : records T W D)
    (G : Algebra x.H)
    (hG : ∀ i ∈ range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2),
      (∀ t : ℝ, unitaryOp (w.W (t • T.q i)) ∈ G) ∧
      (∀ t : ℝ, unitaryOp (w.W (t • T.p i)) ∈ G)) :
    Accessible (generated G) D.pull := by
  refine readLaw_accessible_generated T (writersSet W) G
    (fun i hi => hG i ((mem_writersSet W i).mp hi)) false (readPair W) (readPair_keep W) D ?_
  intro a b u v X
  by_cases hab : a = b
  · subst b
    simpa [ev] using hD a a u v X
  · simpa [hab] using hD a b u v X


/-- The coherent terminal needs the physical rails, while its record
alternative needs the record writer addresses. -/
theorem labTerminal_accessible_axes {I : Rails ι} {W : Writers ι} {quantum : Bool}
    {D : Channel x.H (Register Report)} (hD : Terminal T I W quantum D) :
    Accessible (T.axes (if quantum then range (Function.uncurry I)
      else range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2))) D.pull := by
  unfold OscFrame.axes
  apply labTerminal_accessible_generated T hD
  intro i hi
  exact ⟨fun t => ⟨i, hi, t, 0, by rw [zero_smul, add_zero]⟩,
    fun t => ⟨i, hi, 0, t, by rw [zero_smul, zero_add]⟩⟩

theorem labRecords_accessible_axes {W : Writers ι} {D : Channel x.H (Register Report)}
    (hD : records T W D) :
    Accessible (T.axes (range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2))) D.pull := by
  unfold OscFrame.axes
  apply labRecords_accessible_generated T hD
  intro i hi
  exact ⟨fun t => ⟨i, hi, t, 0, by rw [zero_smul, add_zero]⟩,
    fun t => ⟨i, hi, 0, t, by rw [zero_smul, zero_add]⟩⟩

/-- An addressed terminal whose selected profiles fit inside the region is
accessible in its original supported-label algebra. -/
theorem labTerminal_accessible_supportedLabels {I : Rails ι} {W : Writers ι} {quantum : Bool}
    {D : Channel x.H (Register Report)} (hD : Terminal T I W quantum D)
    {d : ℝ} {F : ι → Slice} {O : Set Space3} (hT : StationAxes T d F)
    (hO : ∀ i ∈ (if quantum then range (Function.uncurry I)
      else range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2)), SliceSupport (F i) O) :
    Accessible (supportedLabels x O) D.pull :=
  fun X => stationAxes_local hT hO (labTerminal_accessible_axes T hD X)

theorem labRecords_accessible_supportedLabels {W : Writers ι} {D : Channel x.H (Register Report)}
    (hD : records T W D) {d : ℝ} {F : ι → Slice} {O : Set Space3} (hT : StationAxes T d F)
    (hO : ∀ i ∈ range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2), SliceSupport (F i) O) :
    Accessible (supportedLabels x O) D.pull :=
  fun X => stationAxes_local hT hO (labRecords_accessible_axes T hD X)

/-- The exact accessibility clause in the main terminal test at the
installation's prescribed read centre and radius. -/
theorem labInstalledTerminal_accessible (U : Installation w ι) {S : ℝ} {n : ℕ}
    (s : Program) (k : Use) (hU : Addressed U S n) {D : Channel x.H (Register Report)}
    (hD : Terminal U.modes (U.rails s k) (U.write s) ((s.coherent && s.writer) || k == .entry) D) :
    Accessible (supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n * c.length))) D.pull := by
  rw [mul_comm (cell S n) c.length]
  refine labTerminal_accessible_supportedLabels U.modes hD hU.1 ?_
  split
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact sliceSupport_cell hU.1.1 (((hU.2.2 s).2.2.2.1 k).2 a b).1
  · rintro _ ⟨⟨j, b, i⟩, rfl⟩
    exact sliceSupport_cell hU.1.1 ((hU.2.2 s).2.2.2.2.2.1 j b i).1

/-- The record reader is accessible in the same installed read ball used
by the paired and record calibration alternatives. -/
theorem labInstalledRecords_accessible (U : Installation w ι) {S : ℝ} {n : ℕ}
    (s : Program) (hU : Addressed U S n) {D : Channel x.H (Register Report)}
    (hD : records U.modes (U.write s) D) :
    Accessible (supportedLabels x (Metric.ball (c.length • readPoint s S) (c.length * cell S n))) D.pull := by
  refine labRecords_accessible_supportedLabels U.modes hD hU.1 ?_
  rintro _ ⟨⟨j, b, i⟩, rfl⟩
  exact sliceSupport_cell hU.1.1 ((hU.2.2 s).2.2.2.2.2.1 j b i).1

end QG.Scalar.Laboratory
