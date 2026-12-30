import QG.Scalar.BlackHoles.Binding.Vacancies.BindingVacancyCopies
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingCopySupport
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

/-! The first physical shift is assembled from the canonical fixed rows and
the framed vacancy copies of each complete row. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.BindingFirstCopies

open GlobalTableSpectrum (floor)
open BindingPhysicalLevels (firstSource firstHead withHead SourceActions)
open BindingPhysicalSource (MovingSymmetries range_mapsTo commute_apply)
open private project_row from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {x : Realized c} {j : ℕ}
  (G : FixedCompression.Inputs p x j) (S : MovingSymmetries G)

private theorem firstSource_eq_zero {m : ℕ} (hm : m < floor j) (v : (firstSource G m).E) :
    (v : x.H.E) = 0 := by
  obtain ⟨u, hu⟩ := v.property
  change G.fixedRow m u = v.val at hu
  rw [← hu, BindingCopySupport.fixedRow_beforeFloor G hm, zero_apply]

private def zeroCopy {m : ℕ} (hm : m < floor j) : (firstSource G m).E →ₗᵢ[ℂ] x.H.E where
  toLinearMap := 0
  norm_map' v := by
    change ‖(0 : x.H.E)‖ = ‖v.val‖
    rw [firstSource_eq_zero G hm v]

/-- At an admitted row the successor is the physical framed vacancy copy.
Below the assignment floor its source is the zero Hilbert space. -/
def firstNext (d m : ℕ) : (firstSource G m).E →ₗᵢ[ℂ] x.H.E :=
  if hm : floor j ≤ m then
    BindingVacancyCopies.first G S m d ((le_max_left 1024 j).trans hm)
  else zeroCopy G (lt_of_not_ge hm)

theorem firstNext_admitted (d : ℕ) {m : ℕ} (hm : floor j ≤ m) :
    firstNext G S d m = BindingVacancyCopies.first G S m d ((le_max_left 1024 j).trans hm) :=
  dite_eq_left hm

theorem firstNext_beforeFloor (d : ℕ) {m : ℕ} (hm : m < floor j) (u : (firstSource G m).E) :
    firstNext G S d m u = 0 := by
  rw [firstNext, dite_eq_right (not_le_of_gt hm)]
  rfl

/-- Every successor has an exact norm sum indexed by the first vacancy bank's slots. -/
theorem firstReads (m d : ℕ) (v : (firstSource G m).E) :
    ∃ a : ℕ → x.H.E, HasSum a (firstNext G S d m v) ∧ ∀ k,
      (vacancyFramePatch x (stripWindow (BindingHeadSupport.firstStrip m))
        (BindingVacancyBanks.firstLabel ((m, d), k))).reads (a k) := by
  by_cases hm : floor j ≤ m
  · rw [firstNext_admitted G S d hm]
    exact BindingVacancyCopies.first_patchSum G S m d ((le_max_left 1024 j).trans hm) v
  · rw [firstNext_beforeFloor G S d (lt_of_not_ge hm)]
    refine ⟨0, hasSum_zero, ?_⟩
    intro k
    let V := vacancyFramePatch x (stripWindow (BindingHeadSupport.firstStrip m))
      (BindingVacancyBanks.firstLabel ((m, d), k))
    change V.reads 0
    exact (VacancyPatchBanks.mem_readSubspace x V measurableSet_Ico 0).mp
      ((VacancyPatchBanks.readSubspace x V measurableSet_Ico).zero_mem)

/-- The full successor copy lies in the corresponding canonical vacancy bank. -/
theorem next_reads (m d : ℕ) (v : (firstSource G m).E) :
    (BindingVacancyBanks.firstVacancy x m d).reads (firstNext G S d m v) := by
  obtain ⟨a, hsum, hreads⟩ := firstReads G S m d v
  exact BindingVacancyBanks.first_reads_hasSum x m d hsum hreads

/-- The fixed heads at every admitted row are orthogonal to all physical
five/six vacancy reads. -/
def HeadVacancyOrthogonal : Prop :=
  ∀ m ≥ floor j, ∀ {v : x.H.E}, v ∈ Set.range (G.fixedRow m) →
    ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E}, V.reads w → ⟪v, w⟫_ℂ = 0

/-- The initial floor can be chosen before the canonical assignment and its
moving reserve are supplied. -/
theorem exists_headVacancy_floor (p : Body.Calibration b) (x : Realized c) :
    ∃ M ≥ 1024, ∀ {k : ℕ} (G : FixedCompression.Inputs p x k),
      M ≤ floor k → HeadVacancyOrthogonal G := by
  obtain ⟨M, hM, _, hfixed⟩ := BindingCopySupport.exists_uniform_orthogonality_floor p x
  refine ⟨M, hM, ?_⟩
  intro k G hk m hm
  exact hfixed G m (hk.trans hm)

private theorem heads_orthogonal {m n : ℕ} (hmn : m ≠ n)
    (v : (firstSource G m).E) (w : (firstSource G n).E) :
    ⟪firstHead G m v, firstHead G n w⟫_ℂ = 0 := by
  obtain ⟨u, hu⟩ := v.property
  obtain ⟨z, hz⟩ := w.property
  change ⟪v.val, w.val⟫_ℂ = 0
  rw [← show G.fixedRow m u = v.val from hu, ← show G.fixedRow n z = w.val from hz]
  rw [← (G.fixedRow m).adjoint_inner_right, show (G.fixedRow m).adjoint = G.fixedRow m
    from (project_row G m).1.star_eq]
  change ⟪u, (G.fixedRow m * G.fixedRow n) z⟫_ℂ = 0
  have ha : G.fixedRow m * G.fixedRow n = 0 :=
    FixedRowProjections.fixedApart p x (floor j) G.moving G.project
      (GlobalTableSpectrum.pairwiseRows p x G.enclosure) G.scaleCommutes hmn
  rw [ha, zero_apply, inner_zero_right]

private theorem head_next_orthogonal (h : HeadVacancyOrthogonal G) (m n d : ℕ)
    (v : (firstSource G m).E) (w : (firstSource G n).E) :
    ⟪firstHead G m v, firstNext G S d n w⟫_ℂ = 0 := by
  change ⟪v.val, firstNext G S d n w⟫_ℂ = 0
  by_cases hm : floor j ≤ m
  · exact h m hm v.property _ (next_reads G S n d w)
  · rw [firstSource_eq_zero G (lt_of_not_ge hm) v, inner_zero_left]

/-- The entire first family is orthogonal, including its canonical fixed heads. -/
theorem firstOrthogonal (h : HeadVacancyOrthogonal G) :
    OrthogonalFamily ℂ (fun a : ℕ × ℕ => (firstSource G a.2).E)
      (fun a => withHead (firstHead G) (firstNext G S) a.1 a.2) := by
  rintro ⟨d, m⟩ ⟨e, n⟩ hne v w
  cases d with
  | zero =>
    cases e with
    | zero => exact heads_orthogonal G (fun hm => hne (Prod.ext rfl hm)) v w
    | succ e => exact head_next_orthogonal G S h m n e v w
  | succ d =>
    cases e with
    | zero =>
      exact inner_eq_zero_symm.mp (head_next_orthogonal G S h n m d w v)
    | succ e =>
      have hd : (m, d) ≠ (n, e) := by
        intro hmd
        obtain ⟨hm, hd⟩ := Prod.mk.inj hmd
        exact hne (Prod.ext (congrArg Nat.succ hd) hm)
      exact VacancyPatchBanks.inner_eq_zero_of_apart x _ _ (BindingVacancyBanks.firstApart x hd)
        (next_reads G S m d v) (next_reads G S n e w)

private theorem common_action (T : x.H.E → x.H.E) (hzero : T 0 = 0)
    (hT : ∀ m, MapsTo T ((G.fixedRow m).range : Set x.H.E) (G.fixedRow m).range)
    (hcopy : ∀ m d (hm : floor j ≤ m) (v : (firstSource G m).E),
      let E := BindingVacancyCopies.first G S m d ((le_max_left 1024 j).trans hm)
      T (E v) = E ⟨T v.val, hT m v.property⟩) :
    ∃ R : ∀ m, (firstSource G m).E → (firstSource G m).E, ∀ d m v,
      T (withHead (firstHead G) (firstNext G S) d m v) =
        withHead (firstHead G) (firstNext G S) d m (R m v) := by
  refine ⟨fun m v => ⟨T v.val, hT m v.property⟩, ?_⟩
  intro d m v
  cases d with
  | zero => rfl
  | succ d =>
    change T (firstNext G S d m v) = firstNext G S d m ⟨T v.val, hT m v.property⟩
    by_cases hm : floor j ≤ m
    · rw [firstNext_admitted G S d hm]
      exact hcopy m d hm v
    · rw [firstNext_beforeFloor G S d (lt_of_not_ge hm),
        firstNext_beforeFloor G S d (lt_of_not_ge hm), hzero]

/-- The ordinary spatial charge event in the mass-normalized coordinates used by the inserts. -/
theorem momentum_cut_eq (x : Realized c) (U : Set Space3) :
    RowMomentum.cut x ((fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U) =
      x.F.charge.P (Prod.snd ⁻¹' U) := by
  have hL : c.length ≠ 0 := (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)).ne'
  have hH : c.hbar ≠ 0 := c.quantum.ne'
  have hs : (c.hbar / c.length) * (c.length / c.hbar) = 1 := by field_simp
  unfold RowMomentum.cut
  congr 1
  ext z
  change (c.hbar / c.length) • ((c.length / c.hbar) • z.2) ∈ U ↔ z.2 ∈ U
  rw [smul_smul, hs, one_smul]

/-- Each of the four ambient symmetries acts by the same restriction to the
actual fixed row on its head and on all of its successor copies. -/
theorem firstActions : SourceActions (withHead (firstHead G) (firstNext G S)) := by
  constructor
  · intro U hU
    let W := (fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U
    have hW : MeasurableSet W := ((measurable_const (a := c.hbar / c.length)).smul measurable_id) hU
    rw [← momentum_cut_eq x U]
    apply common_action G S (RowMomentum.cut x W) (map_zero _)
      (fun m => range_mapsTo (commute_apply (BindingPhysicalSource.first_momentum G S m hW)))
    intro m d hm v
    let hm' := (le_max_left 1024 j).trans hm
    exact BindingPhysicalInsert.momentum (BindingVacancyCopies.firstPlans m d hm')
      (BindingPhysicalSource.first G S m hm') hW v
  · let T := x.θ.boundary.symmetry.sign
    apply common_action G S T (map_zero T)
      (fun m => range_mapsTo (commute_apply (BindingPhysicalSource.first_sign G S m)))
    intro m d hm v
    let hm' := (le_max_left 1024 j).trans hm
    exact BindingPhysicalInsert.sign (BindingVacancyCopies.firstPlans m d hm')
      (BindingPhysicalSource.first G S m hm') v
  · let T := RowMate.mateOp x.θ.boundary.symmetry
    apply common_action G S T (map_zero T)
      (fun m => range_mapsTo (BindingPhysicalSource.first_mate G S m))
    intro m d hm v
    let hm' := (le_max_left 1024 j).trans hm
    exact BindingPhysicalInsert.mate (BindingVacancyCopies.firstPlans m d hm')
      (BindingPhysicalSource.first G S m hm') v
  · intro A hA
    let T := x.F.boost A
    apply common_action G S T (map_zero T)
      (fun m => range_mapsTo (commute_apply (BindingPhysicalSource.first_rotation G S m A hA)))
    intro m d hm v
    let hm' := (le_max_left 1024 j).trans hm
    exact BindingPhysicalInsert.rotation (BindingVacancyCopies.firstPlans m d hm')
      (BindingPhysicalSource.first G S m hm') A hA v

end QG.Scalar.Binding.BindingFirstCopies
