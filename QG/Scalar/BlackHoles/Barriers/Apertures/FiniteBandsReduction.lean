import QG.Scalar.BlackHoles.Barriers.Apertures.Rates
import QG.Scalar.BlackHoles.Barriers.Apertures.Modes

/-! Decomposition of the mode-frequency domain and reindexing of the retained finite band. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped ENNReal Classical

namespace QG.Scalar.Barriers

/-- Common lower frequency cutoffs for the retained power and entropy bands. -/
def finiteBandCut (l : ℕ) : ℝ :=
  if l = 0 then 1/2^21 else if l = 1 then 1/16000 else 1/8000

theorem finiteBandCut_pos (l : ℕ) : 0 < finiteBandCut l := by
  unfold finiteBandCut
  split_ifs <;> norm_num

/-- Finite contribution of a species, with the full angular multiplicity at each degree. -/
def finiteBandSector (F : Barrier) (φ : ℝ → ℝ → ℝ) (s : Species) : ℝ≥0∞ :=
  ∑ l ∈ Finset.Icc (start s) 17, (↑(2*l+1) : ℝ≥0∞) *
    ∫⁻ z in Ioc (finiteBandCut l) (3/2), ENNReal.ofReal (φ z (Γ F s l z*thermal z)/(2*Real.pi))

/-- Scalar degrees zero through seventeen and two copies of odd degrees two through seventeen. -/
def finiteBandRate (F : Barrier) (φ : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  finiteBandSector F φ .scalar + 2*finiteBandSector F φ .odd

private theorem integrated_mask_eq (g : ModeIndex → ℝ → ℝ) (S : ModeIndex → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) :
    integrated (fun i z => if z ∈ S i then g i z else 0) =
      ∑' i : ModeIndex, ∫⁻ z in S i, ENNReal.ofReal (g i z/(2*Real.pi))
        ∂(volume.restrict (Ioi 0)) := by
  unfold integrated
  apply tsum_congr
  intro i
  rw [← lintegral_indicator (hS i)]
  exact lintegral_congr (fun z => by by_cases hz : z ∈ S i <;> simp [hz])

private theorem integrated_mask_le (g : ModeIndex → ℝ → ℝ) (P : ModeIndex → ℝ → Prop)
    [∀ i z, Decidable (P i z)] :
    integrated (fun i z => if P i z then g i z else 0) ≤ integrated g := by
  unfold integrated
  exact ENNReal.tsum_le_tsum (fun i => lintegral_mono (fun z => by by_cases hz : P i z <;> simp [hz]))

private def bandSet (i : ModeIndex) : Set ℝ :=
  if i.degree ≤ 17 then Ioc (finiteBandCut i.degree) (3/2) else ∅

private theorem bandSet_measurable (i : ModeIndex) : MeasurableSet (bandSet i) := by
  unfold bandSet
  split_ifs <;> measurability

private theorem bandSet_mem (i : ModeIndex) (z : ℝ) :
    z ∈ bandSet i ↔ i.degree ≤ 17 ∧ finiteBandCut i.degree < z ∧ z ≤ 3/2 := by
  by_cases h : i.degree ≤ 17 <;> simp [bandSet, h]

/-- The masked mode sum equals the finite scalar and spin-two sums. -/
theorem integrated_finiteBand_eq (F : Barrier) (φ : ℝ → ℝ → ℝ) :
    integrated (fun i z => if i.degree ≤ 17 ∧ finiteBandCut i.degree < z ∧ z ≤ 3/2
      then φ z (occupation F i z) else 0) = finiteBandRate F φ := by
  let g (s : Species) (l : ℕ) :=
    ∫⁻ z in Ioc (finiteBandCut l) (3/2), ENNReal.ofReal (φ z (Γ F s l z*thermal z)/(2*Real.pi))
  let f (s : Species) (l : ℕ) := if l ≤ 17 then g s l else 0
  have hmask : integrated (fun i z => if i.degree ≤ 17 ∧ finiteBandCut i.degree < z ∧ z ≤ 3/2
      then φ z (occupation F i z) else 0) = ∑' i : ModeIndex, f i.type i.degree := by
    simp only [← bandSet_mem]
    rw [integrated_mask_eq _ _ bandSet_measurable]
    apply tsum_congr
    intro i
    by_cases hi : i.degree ≤ 17
    · have hsub : Ioc (finiteBandCut i.degree) (3/2) ⊆ Ioi (0 : ℝ) :=
        fun _ hz => (finiteBandCut_pos i.degree).trans hz.1
      rw [show bandSet i = Ioc (finiteBandCut i.degree) (3/2) by simp [bandSet, hi],
        Measure.restrict_restrict_of_subset hsub]
      simp only [f, hi, ite_true, g, occupation]
    · simp [bandSet, hi, f]
  have hsector (s : Species) :
      (∑' n : ℕ, (↑(2*(n+start s)+1) : ℝ≥0∞)*f s (n+start s)) = finiteBandSector F φ s := by
    have hs : start s ≤ 2 := by cases s <;> norm_num [start]
    rw [tsum_eq_sum (s := Finset.range (18-start s)) (fun n hn => by
      have hn' : ¬n+start s ≤ 17 := by simp only [Finset.mem_range] at hn; omega
      simp [f, hn'])]
    have hImage : (Finset.range (18-start s)).image (fun n => n+start s) =
        Finset.Icc (start s) 17 := by
      ext l
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨n, hn, rfl⟩
        omega
      · intro hl
        exact ⟨l-start s, by omega, by omega⟩
    unfold finiteBandSector
    rw [← hImage, Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    apply Finset.sum_congr rfl
    intro n hn
    have hdeg : n+start s ≤ 17 := by
      simp only [Finset.mem_range] at hn
      omega
    simp [f, g, hdeg]
  have hParity : finiteBandSector F φ .polar = finiteBandSector F φ .odd := by
    unfold finiteBandSector
    rw [show start .polar = start .odd from rfl]
    apply Finset.sum_congr rfl
    intro l hl
    apply congrArg ((↑(2*l+1) : ℝ≥0∞) * ·)
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro z hz
    have hdeg : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    simp only [bothSpins F l hdeg z ((finiteBandCut_pos l).trans hz.1)]
  rw [hmask, tsum_multiplicities f, tsum_species, hsector, hsector, hsector, hParity]
  unfold finiteBandRate
  rw [two_mul, add_assoc]

theorem finiteBandRate_le_integrated (F : Barrier) (φ : ℝ → ℝ → ℝ) :
    finiteBandRate F φ ≤ integrated (fun i z => φ z (occupation F i z)) := by
  rw [← integrated_finiteBand_eq]
  exact integrated_mask_le _ _

private def bandRegions (c₀ c₁ c₂ : ℝ) (k : Fin 6) (i : ModeIndex) : Set ℝ :=
  match k.val with
  | 0 => bandSet i
  | 1 => {z | i = monopole ∧ z ≤ c₀}
  | 2 => {z | i.type = .scalar ∧ i.degree = 1 ∧ z ≤ c₁}
  | 3 => {z | 2 ≤ i.degree ∧ i.degree ≤ 17 ∧ z ≤ c₂}
  | 4 => {z | 18 ≤ i.degree ∧ z ≤ (i.degree : ℝ)/12}
  | _ => {z | 3/2 ≤ z ∧ (i.degree : ℝ) ≤ 12*z}

private theorem measurableSet_constant_and (P : Prop) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet {z : ℝ | P ∧ z ∈ S} := by
  by_cases h : P <;> simp [h, hS]

private theorem bandRegions_measurable (c₀ c₁ c₂ : ℝ) (k : Fin 6) (i : ModeIndex) :
    MeasurableSet (bandRegions c₀ c₁ c₂ k i) := by
  fin_cases k
  · exact bandSet_measurable i
  · exact measurableSet_constant_and _ measurableSet_Iic
  · exact measurableSet_constant_and _ (measurableSet_constant_and _ measurableSet_Iic)
  · exact measurableSet_constant_and _ (measurableSet_constant_and _ measurableSet_Iic)
  · exact measurableSet_constant_and _ measurableSet_Iic
  · exact measurableSet_Ici.inter (measurableSet_le measurable_const (measurable_const.mul measurable_id))

private theorem eq_monopole_of_degree_zero (i : ModeIndex) (hi : i.degree = 0) : i = monopole := by
  rcases i with ⟨s, l, j, hm⟩
  change l = 0 at hi
  subst l
  have hs : s = .scalar := by
    by_contra h
    exact (by norm_num : ¬ 2 ≤ 0) (hm h)
  subst s
  have hj : j = 0 := by
    apply Fin.ext
    have h := j.isLt
    change j.val < 1 at h
    change j.val = 0
    omega
  subst j
  rfl

private theorem bandRegions_cover {c₀ c₁ c₂ : ℝ}
    (h₀ : finiteBandCut 0 ≤ c₀) (h₁ : finiteBandCut 1 ≤ c₁) (h₂ : finiteBandCut 2 ≤ c₂)
    (i : ModeIndex) : (⋃ k : Fin 6, bandRegions c₀ c₁ c₂ k i) = univ := by
  apply eq_univ_of_forall
  intro z
  apply mem_iUnion.mpr
  by_cases hdeg : i.degree ≤ 17
  · by_cases hz : z ≤ (3/2 : ℝ)
    · by_cases hlo : finiteBandCut i.degree < z
      · exact ⟨0, (bandSet_mem i z).mpr ⟨hdeg, hlo, hz⟩⟩
      · have hle := le_of_not_gt hlo
        by_cases h0 : i.degree = 0
        · exact ⟨1, eq_monopole_of_degree_zero i h0, hle.trans (h0.symm ▸ h₀)⟩
        · by_cases h1 : i.degree = 1
          · have hs : i.type = .scalar := by
              by_contra h
              exact (by norm_num : ¬ 2 ≤ 1) (h1 ▸ i.high h)
            exact ⟨2, hs, h1, hle.trans (h1.symm ▸ h₁)⟩
          · have h2 : 2 ≤ i.degree := by omega
            have hcut : finiteBandCut i.degree = finiteBandCut 2 := by
              simp [finiteBandCut, h0, h1]
            exact ⟨3, h2, hdeg, hle.trans (hcut.symm ▸ h₂)⟩
    · have hdeg' : (i.degree : ℝ) ≤ 17 := by exact_mod_cast hdeg
      exact ⟨5, (le_of_not_ge hz), by linarith only [hdeg', lt_of_not_ge hz]⟩
  · have h18 : 18 ≤ i.degree := by omega
    by_cases hz : z ≤ (i.degree : ℝ)/12
    · exact ⟨4, h18, hz⟩
    · have hd : (18 : ℝ) ≤ i.degree := by exact_mod_cast h18
      have hlt := lt_of_not_ge hz
      exact ⟨5, by linarith only [hd, hlt], by linarith only [hlt]⟩

/-- The finite band and five tails cover the full positive-frequency integral.
The low masks may extend above their respective band cutoffs. -/
theorem integrated_le_finiteBand_add_tails (F : Barrier) (φ : ℝ → ℝ → ℝ)
    {c₀ c₁ c₂ : ℝ} (h₀ : finiteBandCut 0 ≤ c₀) (h₁ : finiteBandCut 1 ≤ c₁)
    (h₂ : finiteBandCut 2 ≤ c₂) :
    integrated (fun i z => φ z (occupation F i z)) ≤
      finiteBandRate F φ +
      integrated (fun i z => if i = monopole ∧ z ≤ c₀ then φ z (occupation F i z) else 0) +
      integrated (fun i z => if i.type = .scalar ∧ i.degree = 1 ∧ z ≤ c₁ then φ z (occupation F i z) else 0) +
      integrated (fun i z => if 2 ≤ i.degree ∧ i.degree ≤ 17 ∧ z ≤ c₂ then φ z (occupation F i z) else 0) +
      integrated (fun i z => if 18 ≤ i.degree ∧ z ≤ (i.degree : ℝ)/12 then φ z (occupation F i z) else 0) +
      integrated (fun i z => if 3/2 ≤ z ∧ (i.degree : ℝ) ≤ 12*z then φ z (occupation F i z) else 0) := by
  let g (i : ModeIndex) (z : ℝ) := φ z (occupation F i z)
  let S (k : Fin 6) (i : ModeIndex) := bandRegions c₀ c₁ c₂ k i
  have h := calc
    integrated g ≤ ∑' i : ModeIndex, ∑' k : Fin 6,
        ∫⁻ z in S k i, ENNReal.ofReal (g i z/(2*Real.pi)) ∂(volume.restrict (Ioi 0)) := by
      unfold integrated
      apply ENNReal.tsum_le_tsum
      intro i
      simpa only [S, bandRegions_cover h₀ h₁ h₂ i, Measure.restrict_univ] using
        (lintegral_iUnion_le (μ := volume.restrict (Ioi 0)) (fun k => bandRegions c₀ c₁ c₂ k i)
          (fun z => ENNReal.ofReal (g i z/(2*Real.pi))))
    _ = ∑' k : Fin 6, integrated (fun i z => if z ∈ S k i then g i z else 0) := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr (fun k => (integrated_mask_eq _ _ (bandRegions_measurable c₀ c₁ c₂ k)).symm)
  rw [tsum_fintype] at h
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  simp only [S, bandRegions, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Set.mem_ofPred_eq,
    bandSet_mem, g, integrated_finiteBand_eq] at h
  simpa only [add_assoc] using h

end QG.Scalar.Barriers
