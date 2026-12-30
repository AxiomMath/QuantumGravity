import QG.Scalar.Laboratory.Communication.Apertures.BandRead

/-! Counting marked embeddings with all residual legs in the low region. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Removal
open private labelMark labelMark_measurable labelBand_unique permModes permModes_apply
  permModes_preserving card_labelEmbeddings labelHead labelMark_join
  from QG.Scalar.Laboratory.Controls.LabFrameOccupation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j n : ℕ}

def bandMark (x : Realized c) (j : ℕ) (b : Fin 40 ↪ Fin n) (y : Modes n) : Prop :=
  labelMark c j b y ∧ ∀ i, i ∉ Set.range b → y.1 i ∈ lowRegion x

theorem bandMark_unique (hSep : SeparatedBands x j) {y : Modes n} {b e : Fin 40 ↪ Fin n}
    (hb : bandMark x j b y) (he : bandMark x j e y) : e = b := by
  apply Function.Embedding.ext
  intro l
  have hIn : e l ∈ Set.range b := by
    by_contra hn
    exact not_lt_of_ge (hSep.2 l (y.1 (e l)) (he.1.1 l)) (hb.2 _ hn)
  obtain ⟨i, hi⟩ := hIn
  have hs := hb.1.1 i
  change |c.length * ‖y.1 (b i)‖ - bandSlot j i| < _ at hs
  rw [hi] at hs
  exact hi.symm.trans (congrArg b (labelBand_unique hSep.1 (he.1.1 l) hs).symm)

theorem bandHead_tail_not_mem (m : ℕ) (i : Fin m) : Fin.natAdd 40 i ∉ Set.range (labelHead m) := by
  rintro ⟨l, he⟩
  have h := congrArg Fin.val he
  change l.val = 40 + i.val at h
  omega

theorem bandMark_join (m : ℕ) (a : Modes 40) (y : Modes m) :
    bandMark x j (labelHead m) (Removal.join a y) ↔
      (highSupport c j a.1 ∧ a.2 = (fun _ : Fin 40 => sc)) ∧ ∀ i, y.1 i ∈ lowRegion x := by
  rw [bandMark, labelMark_join]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i
    simpa only [Removal.join, Fin.append_right] using h (Fin.natAdd 40 i) (bandHead_tail_not_mem m i)
  · intro h i
    refine Fin.addCases (motive := fun i =>
      i ∉ Set.range (labelHead m) → (Removal.join a y).1 i ∈ lowRegion x) ?_ ?_ i
    · intro l hl
      exact (hl ⟨l, rfl⟩).elim
    · intro l _
      simpa only [Removal.join, Fin.append_right] using h l

private theorem bandMark_measurable (b : Fin 40 ↪ Fin n) :
    MeasurableSet {y : Modes n | bandMark x j b y} := by
  apply MeasurableSet.inter (labelMark_measurable b)
  change MeasurableSet {y : Modes n | ∀ i, i ∉ Set.range b → y.1 i ∈ lowRegion x}
  rw [show {y : Modes n | ∀ i, i ∉ Set.range b → y.1 i ∈ lowRegion x} =
      ⋂ i : {i : Fin n // i ∉ Set.range b}, {y : Modes n | y.1 i ∈ lowRegion x} by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]]
  exact MeasurableSet.iInter fun i => measurableSet_lt
    (((measurable_pi_apply i.val).comp measurable_fst).norm.const_mul _) measurable_const

def bandDensity (x : Realized c) (j : ℕ) (u : Sector n) (b : Fin 40 ↪ Fin n) (y : Modes n) : ℝ :=
  if bandMark x j b y then ‖u y.1 y.2‖ ^ 2 else 0

theorem bandDensity_integrable {u : Sector n} (hu : SymmetricSector u) (b : Fin 40 ↪ Fin n) :
    Integrable (bandDensity x j u b) (dm n) :=
  ((sector_memLp hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).indicator (bandMark_measurable b)

private theorem bandDensity_integral_eq {u : Sector n} (hu : SymmetricSector u) (b e : Fin 40 ↪ Fin n) :
    (∫ y, bandDensity x j u b y ∂dm n) = ∫ y, bandDensity x j u e y ∂dm n := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair b e b.injective e.injective
  rw [← (permModes_preserving σ).integral_comp' (bandDensity x j u b)]
  apply integral_congr_ae
  have hae : ∀ᵐ y : Modes n ∂dm n, ∀ a, u (y.1 ∘ σ) (a ∘ σ) = u y.1 a :=
    Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)
  have hr (i : Fin n) : i ∈ Set.range b ↔ σ i ∈ Set.range e := by
    constructor
    · rintro ⟨l, rfl⟩
      exact ⟨l, (hσ l).symm⟩
    · rintro ⟨l, hl⟩
      exact ⟨l, σ.injective ((hσ l).trans hl)⟩
  filter_upwards [hae] with y hy
  rw [bandDensity, bandDensity, permModes_apply, hy y.2]
  have hm : bandMark x j b (y.1 ∘ σ, y.2 ∘ σ) ↔ bandMark x j e y := by
    rw [bandMark, bandMark]
    refine and_congr ?_ ⟨?_, ?_⟩
    · simp only [labelMark, Function.comp_def, hσ]
    · intro h i hi
      have hTail : σ.symm i ∉ Set.range b := by
        intro hh
        exact hi (by simpa only [Equiv.apply_symm_apply] using (hr (σ.symm i)).mp hh)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i) hTail
    · intro h i hi
      exact h (σ i) (fun hh => hi ((hr i).mpr hh))
  rw [hm]

private theorem bandDensity_sum_le (hSep : SeparatedBands x j) (u : Sector n) (y : Modes n) :
    (∑ b : Fin 40 ↪ Fin n, bandDensity x j u b y) ≤ ‖u y.1 y.2‖ ^ 2 := by
  by_cases h : ∃ b : Fin 40 ↪ Fin n, bandMark x j b y
  · obtain ⟨b, hb⟩ := h
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp [bandDensity, hb]
    · intro e _ he
      exact ite_eq_right (fun hm => he (bandMark_unique hSep hb hm))
  · have hZero (b : Fin 40 ↪ Fin n) : bandDensity x j u b y = 0 :=
      ite_eq_right (fun hb => h ⟨b, hb⟩)
    simpa only [hZero, Finset.sum_const_zero] using sq_nonneg ‖u y.1 y.2‖

theorem bandDensity_count_le (hSep : SeparatedBands x j) (v : x.H.E) (m : ℕ) :
    (((40 + m).factorial : ℝ) / m.factorial) *
      (∫ y, bandDensity x j (x.F.wave (40 + m) v) (labelHead m) y ∂dm (40 + m)) ≤
      (sectorInner (x.F.wave (40 + m) v) (x.F.wave (40 + m) v)).re := by
  let u := x.F.wave (40 + m) v
  have hu := x.F.valid (40 + m) v
  rw [← card_labelEmbeddings m, ← sector_integral_sq hu]
  calc
    _ = ∑ b : Fin 40 ↪ Fin (40 + m), ∫ y, bandDensity x j u b y ∂dm (40 + m) := by
      rw [Finset.sum_congr rfl (fun b _ => bandDensity_integral_eq (x := x) (j := j) hu b (labelHead m)),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∫ y, ∑ b : Fin 40 ↪ Fin (40 + m), bandDensity x j u b y ∂dm (40 + m) :=
      (integral_finsetSum _ fun b _ => bandDensity_integrable hu b).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ fun b _ => bandDensity_integrable hu b)
      ((sector_memLp hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)) (bandDensity_sum_le hSep u)

end QG.Scalar.Measurements.Laboratory
