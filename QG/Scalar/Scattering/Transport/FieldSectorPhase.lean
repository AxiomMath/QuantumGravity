import QG.Boson.PowerCore.Multipliers
import QG.Scalar.Scattering.Products.FieldPhase
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpectatorPhase

/-! Sector multiplication by a measurable symmetric field energy. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private fibrePhase_measurable fibrePhase_norm from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreDispersion

variable {c : Constants} {k : ℕ}

private def fieldSectorCoordinates (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private def fieldSectorPhaseMultiplier (c : Constants) {E : Shell k → ℝ}
    (hm : Measurable E) (t : ℝ) : Fields.SpinWave k ≃ₗᵢ[ℂ] Fields.SpinWave k :=
  trialPhaseIsometry (volume : Measure (Shell k)) (hm.const_mul (-(t / c.hbar)))

/-- Apply the field phase on shell k and annihilate all other shells. -/
def fieldSectorPhase (x : Realized c) {E : Shell k → ℝ} (hm : Measurable E)
    (t : ℝ) : Op x.H :=
  Fields.shellBlock (fieldSectorCoordinates x) (fun _ : Spins k =>
    (fieldSectorPhaseMultiplier c hm t : Fields.SpinWave k →L[ℂ] Fields.SpinWave k))

theorem fieldSectorPhase_wave (x : Realized c) {E : Shell k → ℝ} (hm : Measurable E)
    (he : ∀ (σ : Equiv.Perm (Fin k)) q, E (q ∘ σ) = E q) (t : ℝ) (u : x.H.E) :
    (x.F.wave k (fieldSectorPhase x hm t u) =ᵐ[volume]
      fun q => cis (-(t / c.hbar) * E q) • x.F.wave k u q) ∧
      ∀ l, l ≠ k → x.F.wave l (fieldSectorPhase x hm t u) =ᵐ[volume] 0 := by
  refine Fields.shellBlock_action (fieldSectorCoordinates x) _ u ?_ ?_
  · refine PowerCore.mulSector_valid (x.F.valid k u)
      (fibrePhase_measurable (hm.const_mul (-(t / c.hbar)))) (fun σ q => ?_)
      zero_le_one (fun q hq => ?_)
    · rw [he σ q]
    · rw [fibrePhase_norm] at hq
      exact (lt_irrefl _ hq).elim
  · intro i
    let w := Fields.spinCoord (fieldSectorCoordinates x) k i u
    change ⇑(fieldSectorPhaseMultiplier c hm t w) =ᵐ[volume]
      fun q => (cis (-(t / c.hbar) * E q) • x.F.wave k u q) i
    filter_upwards [trialPhaseIsometry_ae (volume : Measure (Shell k))
      (hm.const_mul (-(t / c.hbar))) w, Fields.spinCoord_ae (fieldSectorCoordinates x) u i]
      with q hphase hcoord
    change w q = x.F.wave k u q i at hcoord
    simpa only [fieldSectorPhaseMultiplier, Pi.smul_apply, smul_eq_mul, hcoord] using hphase

private theorem fieldSectorPhaseMultiplier_symm {E : Shell k → ℝ} (hm : Measurable E)
    (t : ℝ) : (fieldSectorPhaseMultiplier c hm t).symm = fieldSectorPhaseMultiplier c hm (-t) := by
  ext u : 1
  change trialPhaseIsometry (volume : Measure (Shell k)) (hm.const_mul (-(t / c.hbar))).neg u =
    trialPhaseIsometry (volume : Measure (Shell k)) (hm.const_mul (-(-t / c.hbar))) u
  apply Lp.ext
  filter_upwards [trialPhaseIsometry_ae (volume : Measure (Shell k))
      (hm.const_mul (-(t / c.hbar))).neg u, trialPhaseIsometry_ae (volume : Measure (Shell k))
      (hm.const_mul (-(-t / c.hbar))) u] with q h₁ h₂
  rw [h₁, h₂]
  simp only [Pi.neg_apply, neg_mul, neg_neg, neg_div]

theorem fieldSectorPhase_adjoint (x : Realized c) {E : Shell k → ℝ} (hm : Measurable E)
    (_he : ∀ (σ : Equiv.Perm (Fin k)) q, E (q ∘ σ) = E q) (t : ℝ) :
    (fieldSectorPhase x hm t).adjoint = fieldSectorPhase x hm (-t) := by
  simp only [fieldSectorPhase, Fields.shellBlock, map_sum,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    LinearIsometryEquiv.adjoint_eq_symm, fieldSectorPhaseMultiplier_symm,
    ContinuousLinearMap.comp_assoc]

/-- Select the first matching partition in a fixed finite enumeration.
Its cell is measurable and each momentum lies in exactly one cell. -/
theorem fieldSectorPhase_cells (c : Constants) {k g : ℕ} {E : Shell k → ℝ}
    (hm : Measurable E)
    (hs : ∀ q, ∃ ρ : SignedPhasePartition k,
      FieldBlocks g ρ ∧ E q = signedPhaseEnergy c ρ q) :
    ∃ B : SignedPhasePartition k → Set (Shell k), (∀ p, MeasurableSet (B p)) ∧
      (∀ p q, q ∈ B p → FieldBlocks g p ∧ E q = signedPhaseEnergy c p q) ∧
      ∀ q, ∃! p, q ∈ B p := by
  classical
  let e := Fintype.equivFin (SignedPhasePartition k)
  let M (p : SignedPhasePartition k) : Set (Shell k) :=
    {q | FieldBlocks g p ∧ E q = signedPhaseEnergy c p q}
  let B (p : SignedPhasePartition k) : Set (Shell k) :=
    M p \ ⋃ i : {i // e i < e p}, M i
  have hM (p : SignedPhasePartition k) : MeasurableSet (M p) := by
    by_cases hp : FieldBlocks g p
    · simpa only [M, hp, true_and] using
        measurableSet_eq_fun hm (signedPhaseEnergy_continuous c p).measurable
    · simp [M, hp]
  have hB (p : SignedPhasePartition k) : MeasurableSet (B p) :=
    (hM p).diff (MeasurableSet.iUnion fun i => hM i)
  refine ⟨B, hB, fun _ _ hq => hq.1, ?_⟩
  intro q
  let s := Finset.univ.filter (fun p : SignedPhasePartition k => q ∈ M p)
  have hs' : s.Nonempty := by
    obtain ⟨p, hp, hq⟩ := hs q
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hq⟩⟩
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image e hs'
  have hpM := (Finset.mem_filter.mp hp).2
  have hqB : q ∈ B p := by
    refine ⟨hpM, ?_⟩
    intro hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    exact (not_lt_of_ge (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))) i.property
  have hunique (j : SignedPhasePartition k) (hjp : j ≠ p) : q ∉ B j := by
    intro hj
    have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩)
    have hlt := lt_of_le_of_ne hle (fun h => hjp (e.injective h.symm))
    exact hj.2 (mem_iUnion.mpr ⟨⟨p, hlt⟩, hpM⟩)
  exact ⟨p, hqB, fun j hj => by
    by_contra hjp
    exact hunique j hjp hj⟩

/-- The phase expansion uses the wave restricted to each measurable partition cell. -/
theorem fieldSectorPhase_group (x : Realized c) {g : ℕ} {E : Shell k → ℝ}
    (hm : Measurable E) (he : ∀ (σ : Equiv.Perm (Fin k)) q, E (q ∘ σ) = E q)
    (hs : ∀ q, ∃ ρ : SignedPhasePartition k,
      FieldBlocks g ρ ∧ E q = signedPhaseEnergy c ρ q) (u : x.H.E) :
    FieldPhase c g (fun t => x.F.wave k (fieldSectorPhase x hm t u)) := by
  classical
  obtain ⟨B, hB, hphase, hpartition⟩ := fieldSectorPhase_cells c hm hs
  let f (p : SignedPhasePartition k) := (B p).indicator (x.F.wave k u)
  refine ⟨f, ?_, ?_, fun t => (fieldSectorPhase_wave x hm he t u).1.trans ?_⟩
  · intro p i
    convert MemLp.indicator (hB p).nullMeasurableSet ((x.F.valid k u).1 i) using 1
    funext q
    by_cases hq : q ∈ B p <;> simp [f, hq]
  · intro p hp
    funext q
    exact indicator_of_notMem (fun hq : q ∈ B p => hp (hphase p q hq).1) _
  · apply Eventually.of_forall
    intro q
    obtain ⟨p, hqB, hunique⟩ := hpartition q
    funext i
    unfold signedPhaseSector
    rw [Finset.sum_eq_single p]
    · simp only [f, indicator_of_mem hqB, signedPhaseFactor, Pi.smul_apply, smul_eq_mul]
      rw [(hphase p q hqB).2]
    · intro j _ hjp
      simp only [f, indicator_of_notMem (fun hj => hjp (hunique j hj)), Pi.zero_apply, mul_zero]
    · intro hp
      exact (hp (Finset.mem_univ _)).elim

end QG.Scalar.Scattering
