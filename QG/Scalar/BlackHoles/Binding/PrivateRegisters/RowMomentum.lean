import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap

/-! Total momentum on canonical binding rows, in the same physical units
used by the vacancy coarea coordinates. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.BH Set MeasureTheory Filter
open QG.Canonical.BindingRanges (scale rowSpan)
open scoped Classical Topology

namespace QG.Scalar.Binding.RowMomentum

variable {c : Constants} {b : Radius} (p : Body.Calibration b) (x : Realized c)

/-- The canonical total-momentum event in mass-normalized coordinates. -/
def cut (S : Set Space3) : Op x.H :=
  x.F.charge.P ((fun z : Four => (c.length / c.hbar) • z.2) ⁻¹' S)

private theorem preimage_measurable {S : Set Space3} (hS : MeasurableSet S) :
    MeasurableSet ((fun z : Four => (c.length / c.hbar) • z.2) ⁻¹' S) :=
  ((measurable_const (a := c.length / c.hbar)).smul (measurable_snd (α := ℝ) (β := Space3))) hS

private theorem physical_momentum {n : ℕ} (k : Shell n) :
    (c.length / c.hbar) • (freeTotal c.hbar k).2 = Body.momentum c k := by
  rw [QG.Boson.freeTotal_space]
  change (c.length / c.hbar) • (∑ i, c.hbar • k i) = c.length • ∑ i, k i
  rw [← Finset.smul_sum, smul_smul, div_mul_cancel₀ _ (ne_of_gt c.quantum)]

theorem cut_wave {S : Set Space3} (hS : MeasurableSet S) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (cut x S v) k =
      if Body.momentum c k ∈ S then x.F.wave n v k else 0 := by
  filter_upwards [x.F.particles _ (preimage_measurable (c := c) hS) n v] with k hk
  simpa only [cut, mem_preimage, physical_momentum] using hk

/-- The physical event is an orthogonal projection for every measurable set. -/
theorem cut_projection {S : Set Space3} (hS : MeasurableSet S) :
    IsStarProjection (cut x S) := by
  let U := (fun z : Four => (c.length / c.hbar) • z.2) ⁻¹' S
  have hU := preimage_measurable (c := c) hS
  refine ⟨?_, x.F.charge.symm U hU⟩
  change x.F.charge.P U * x.F.charge.P U = x.F.charge.P U
  rw [← x.F.charge.inter _ _ hU hU, Set.inter_self]

private theorem momentum_partition {n : ℕ} (k : Shell (n+3))
    (τ : Equiv.Perm (Fin (n+3))) :
    Body.momentum c k = (c.length • ∑ i : Fin 3, k (τ (Fin.natAdd n i))) +
      c.length • ∑ i : Fin n, k (τ (Fin.castAdd 3 i)) := by
  change c.length • (∑ i, k i) = _
  rw [← Equiv.sum_comp τ k, Fin.sum_univ_add, smul_add, add_comm]

/-- The enclosing momentum radius read by the canonical copy. -/
def radius (m : ℕ) (copy : Bool) : ℝ :=
  if copy then scale m / 50 else (scale m) ^ (1/16 : ℝ)

theorem sectionWave_momentum {m n : ℕ} {copy hard : Bool} {S : Set ℝ}
    {g : Space3 → Sector n} {k : Shell (n+3)} {σ : Spins (n+3)}
    (hw : Body.sectionWave p x (scale m) copy hard S g k σ ≠ 0) :
    ‖Body.momentum c k‖ ≤ radius m copy := by
  obtain ⟨τ, _, hr, _⟩ := MarkerRows.sectionWave_witness p hw
  rw [momentum_partition (c := c) k τ]
  exact hr.2.2.1

private theorem sectionWave_cut {m n : ℕ} {copy hard : Bool} (V : Set ℝ) (S : Set Space3)
    (g : Space3 → Sector n) (k : Shell (n+3)) (σ : Spins (n+3)) :
    (if Body.momentum c k ∈ S then Body.sectionWave p x (scale m) copy hard V g k σ else 0) =
      Body.sectionWave p x (scale m) copy hard V
        (fun q w s => if q + c.length • ∑ i, w i ∈ S then g q w s else 0) k σ := by
  by_cases h : Body.momentum c k ∈ S
  · rw [ite_eq_left h]
    unfold Body.sectionWave
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hm := momentum_partition (c := c) k τ
    dsimp only [Function.comp_apply]
    simp only [← hm, h, ite_true]
  · rw [ite_eq_right h]
    unfold Body.sectionWave
    symm
    apply Finset.sum_eq_zero
    intro τ _
    have hm := momentum_partition (c := c) k τ
    dsimp only [Function.comp_apply]
    simp only [← hm, h, ite_false, mul_zero, ite_self]

/-- A total-momentum cut stays in the same canonical row and assigned filter. -/
theorem cut_maps_row (m : ℕ) (copy : Bool) (V : Set ℝ)
    {S : Set Space3} (hS : MeasurableSet S) :
    MapsTo (cut x S) (rowSpan x p m copy V) (rowSpan x p m copy V) := by
  let L := RowTableSpectrum.rowSubmodule p x m copy V
  rw [← RowTableSpectrum.rowSubmodule_coe p x m copy V]
  change L ≤ L.comap (cut x S).toLinearMap
  apply Submodule.topologicalClosure_minimal _ _ ((Submodule.isClosed_topologicalClosure _).preimage (cut x S).continuous)
  apply Submodule.span_le.mpr
  rintro v ⟨n, g, hard, hz, hw⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨n, fun q w s => if q + c.length • ∑ i, w i ∈ S then g q w s else 0, hard, ?_, ?_⟩
  · intro j hj
    filter_upwards [cut_wave x hS j v, hz j hj] with k hk hv
    change x.F.wave j (cut x S v) k = 0
    rw [hk, hv]
    simp only [Pi.zero_apply, ite_self]
  · filter_upwards [cut_wave x hS (n+3) v, hw] with k hk hv
    change x.F.wave (n+3) (cut x S v) k = _
    rw [hk, hv]
    funext σ
    have he := sectionWave_cut p x V S g k σ (m := m) (copy := copy) (hard := hard)
    by_cases h : Body.momentum c k ∈ S <;> simpa only [h, ite_true, ite_false, Pi.zero_apply] using he

theorem row_commutes {first m : ℕ} (copy : Bool) {S : Set Space3} (hS : MeasurableSet S) :
    Commute (RowProjections.row x p first m copy) (cut x S) := by
  let R := RowProjections.row x p first m copy
  let Q := cut x S
  by_cases hm : first ≤ m
  · have h : R * (Q * R) = Q * R := by
      apply ContinuousLinearMap.ext
      intro v
      change R (Q (R v)) = Q (R v)
      have hmem : R v ∈ rowSpan x p m copy univ := by
        rw [← RowProjections.rowRange x p first m hm copy]
        exact ⟨v, rfl⟩
      have hmem' := cut_maps_row p x m copy univ hS hmem
      rw [← RowProjections.rowRange x p first m hm copy] at hmem'
      obtain ⟨w, hw⟩ := hmem'
      change R w = Q (R v) at hw
      rw [← hw]
      exact congrArg (fun P : Op x.H => P w) (RowProjections.rowProjection x p first m copy).2
    have hR : star R = R := (RowProjections.rowProjection x p first m copy).1.star_eq
    have hQ : star Q = Q := (x.F.charge.symm _ (preimage_measurable (c := c) hS)).star_eq
    have h' : (R * Q) * R = R * Q := by
      simpa only [star_mul, hR, hQ] using congrArg star h
    exact h'.symm.trans ((mul_assoc R Q R).trans h)
  · rw [RowProjections.rowBeforeStart x p first m (lt_of_not_ge hm) copy]
    exact Commute.zero_left _

/-- The actual joint charge projection onto the enclosing momentum ball fixes
each vector of a canonical filtered row. -/
theorem rowSpan_fixed {m : ℕ} {copy : Bool} {V : Set ℝ} {S : Set Space3}
    (hS : MeasurableSet S) (hball : {q : Space3 | ‖q‖ ≤ radius m copy} ⊆ S)
    {v : x.H.E} (hv : v ∈ rowSpan x p m copy V) :
    cut x S v = v := by
  let L := RowTableSpectrum.rowSubmodule p x m copy V
  let F := cut x S - 1
  have hsub : L ≤ F.toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ F.isClosed_ker
    apply Submodule.span_le.mpr
    rintro u ⟨n, g, hard, hz, hw⟩
    change cut x S u - u = 0
    apply sub_eq_zero.mpr
    let E : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    apply E.ext
    intro j
    have hcut := cut_wave x hS j u
    by_cases hj : j = n+3
    · subst j
      filter_upwards [hcut, hw] with k hk hku
      change x.F.wave (n+3) (cut x S u) k = x.F.wave (n+3) u k
      rw [hk, hku]
      by_cases h : Body.momentum c k ∈ S
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        funext σ
        exact (not_not.mp (fun hw' => h (hball (sectionWave_momentum p x hw')))).symm
    · filter_upwards [hcut, hz j hj] with k hk hku
      change x.F.wave j (cut x S u) k = x.F.wave j u k
      rw [hk, hku]
      simp only [Pi.zero_apply, ite_self]
  have hv' : v ∈ L := by
    change v ∈ (RowTableSpectrum.rowSubmodule p x m copy V : Set x.H.E)
    rwa [RowTableSpectrum.rowSubmodule_coe p x m copy V]
  exact sub_eq_zero.mp (hsub hv')

/-- Both the ordinary table symbol and the physical momentum event are
multipliers on the same Fock shell, with no restriction to body rows. -/
theorem table_bounded_commutes {j : ℕ}
    (G : FixedCompression.Inputs p x j) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) {S : Set Space3} (hS : MeasurableSet S) :
    Commute (G.table.bounded f) (cut x S) := by
  let E := RowTableSpectrum.sectors x
  let A := RowTableCarrier.tableObservable p c x G.enclosure
  let T := G.table.bounded f
  let Q := cut x S
  show T * Q = Q * T
  apply ContinuousLinearMap.ext
  intro v
  apply E.ext
  intro n
  change x.F.wave n (T (Q v)) =ᵐ[volume] x.F.wave n (Q (T v))
  have h₁ := A.spectral_bounded E hf n (Q v)
  have h₂ := A.spectral_bounded E hf n v
  change ∀ᵐ k ∂volume, x.F.wave n (T (Q v)) k = f (A.value n k) • x.F.wave n (Q v) k at h₁
  change ∀ᵐ k ∂volume, x.F.wave n (T v) k = f (A.value n k) • x.F.wave n v k at h₂
  filter_upwards [h₁, h₂, cut_wave x hS n v, cut_wave x hS n (T v)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄, h₂]
  by_cases h : Body.momentum c k ∈ S <;> simp only [h, ite_true, ite_false, smul_zero]

/-- If the actual moving reserve preserves total momentum, every fixed row
also reduces the physical momentum cut. -/
theorem fixedRow_commutes {j : ℕ} (G : FixedCompression.Inputs p x j)
    (hG : QG.Canonical.BindingRanges.MomentumMap G.moving)
    (i : ℕ) {S : Set Space3} (hS : MeasurableSet S) :
    Commute (G.fixedRow i) (cut x S) := by
  have hQ : Commute G.moving (cut x S) :=
    hG ((fun q : Space3 => (c.length / c.hbar) • q) ⁻¹' S)
      ((measurable_const_smul (c.length / c.hbar)) hS)
  have hl := row_commutes p x (first := GlobalTableSpectrum.floor j) (m := i) false hS
  have hr := row_commutes p x (first := GlobalTableSpectrum.floor j) (m := i) true hS
  exact hl.add_left (hr.sub_left (hr.mul_left hQ))

/-- Compressing the table can mix prices within one scale while preserving
commutation with every physical momentum projection. -/
theorem compressed_cut_commutes {j : ℕ} (G : FixedCompression.Inputs p x j)
    (hG : QG.Canonical.BindingRanges.MomentumMap G.moving)
    {S : Set Space3} (hS : MeasurableSet S) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute ((FixedCompression.spectrum G).P U) (cut x S) := by
  apply FixedCompression.cut_commutes G (cut x S) (cut_projection x hS)
    (fun i => fixedRow_commutes p x G hG i hS) _ hU
  intro i hi
  exact table_bounded_commutes p x G (RowTableBlocks.blockSymbol_bb ((le_max_left 1024 j).trans hi)) hS

end QG.Scalar.Binding.RowMomentum
