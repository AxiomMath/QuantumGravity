import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Scattering.Delay.ActiveRadialPairing

/-! Active section integrability after both lower-clock test cuts. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical ActiveBands

variable {c : Constants} {x : Realized c}

/-- At every fixed finite test count, bounded-energy weighted marginals for
one actual band supply all of its lifted sections on the gated columns. -/
theorem lowerClock_bandDomain_of_weightedMarginals (p : Packets x) (A : CollisionData)
    (ϑ : LogMass.Cutoff) (d : Data) (B : ℝ) (j N : ℕ) (u v : x.H.E)
    (hm : ∀ r s, 2 ≤ r → 2 ≤ s → ∀ i l,
      Measurable (fun z : Shell r × Shell s => block d A c j r s z.1 z.2 i l))
    (hW : ∀ r s, 2 ≤ r → 2 ≤ s → ShellWeightedMarginals p (block d A c j r s) B) :
    LowerClock.bandDomain p A ϑ d j N (LowerClock.cut x B N u) (LowerClock.cut x B N v) := by
  intro a ha b hb n hn
  have hna := Finset.mem_range.mp hn
  have ha' := (Finset.mem_Icc.mp ha).1
  have hb' := (Finset.mem_Icc.mp hb).1
  have hr : 2 ≤ a - n := by omega
  have hs : 2 ≤ b - n := by omega
  obtain ⟨r, h⟩ : ∃ r, a - n = 2 + r := ⟨a - n - 2, by omega⟩
  obtain ⟨s, h'⟩ : ∃ s, b - n = 2 + s := ⟨b - n - 2, by omega⟩
  change RadialForms.Sections x (RadialForms.active p ϑ (some (width d j))
    (block d A c j (a-n) (b-n))) (RadialForms.activeDomain p ϑ (some (width d j))
    (block d A c j (a-n) (b-n))) n _ _
  rw [h, h']
  exact activeRadialSections_of_weightedMarginals p ϑ (width := some (width d j))
    (width_bounds d j) r s n _
    (hm _ _ (by omega) (by omega)) (hW _ _ (by omega) (by omega)) _ _
    (LowerClock.cut_boundedEnergy x B N u) (LowerClock.cut_boundedEnergy x B N v)

theorem lowerClock_angular_le_one (d : Data) (k : ℕ) (z : ℝ) : d.angular k z ≤ 1 := by
  by_cases hz : 0 < z
  · exact ((d.sum_one z hz).summable.le_tsum k (fun m _ => d.nonneg m z)).trans_eq
      (d.sum_one z hz).tsum_eq
  · by_contra! h
    obtain ⟨l, L, hl, -, hsupport⟩ := d.support
    have hd : 0 < dyad k := pow_pos (by norm_num) _
    exact hz ((mul_pos hl hd).trans_le (hsupport k z (ne_of_gt (zero_lt_one.trans h))).1)

/-- Angular localization of the actual adjusted two-body block preserves the
uniform row and column Schur bounds of the uncut kernel at energy B. -/
theorem lowerClock_pairBand_fibreSchur (d : Data) (A : CollisionData) (c : Constants)
    (k : ℕ) (B : ℝ) : PairFibreSchurBound (block d A c (2*k+1) 2 2) B := by
  have hbase := pairFibreSchurBound_of_energy_normalized
    (pairFibreSchurBound_energyNormalized A c true B)
  have hnorm (p q : Shell 2) (i j : Spins 2) :
      ‖block d A c (2*k+1) 2 2 p q i j‖ₑ ≤ ‖pairKernel A c true p q i j‖ₑ := by
    rw [block_original]
    simp only [originalLaw, ← ofReal_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (d.nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left (norm_nonneg _) (lowerClock_angular_le_one d _ _))
  intro i j
  obtain ⟨C, hC, hbound⟩ := hbase i j
  refine ⟨C, hC, fun P hP hE a => ?_⟩
  obtain ⟨hrow, hcol⟩ := hbound P hP hE a
  exact ⟨(lintegral_mono fun b => hnorm _ _ i j).trans hrow,
    (lintegral_mono fun b => hnorm _ _ i j).trans hcol⟩

/-- The original angular pair band has the prescribed two active radial
sections with any number of spectators and both lower-clock cuts in place. -/
theorem lowerClock_pairBand_sections (p : Packets x) (d : Data) (A : CollisionData)
    (ϑ : LogMass.Cutoff) (B : ℝ) (k N n : ℕ) (u v : x.H.E) :
    let K := block d A c (2*k+1) 2 2
    let w := some (width d (2*k+1))
    RadialForms.Sections x (RadialForms.active p ϑ w K) (RadialForms.activeDomain p ϑ w K)
      n (LowerClock.cut x B N u) (LowerClock.cut x B N v) := by
  let K := block d A c (2*k+1) 2 2
  have hm (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j) := by
    have hdist : Measurable (fun z : Shell 2 × Shell 2 => pairDistance z.1 z.2 i j) :=
      measurable_const.sub ((measurable_pairCos i j).pow_const 2)
    have hangular : Measurable (fun z : Shell 2 × Shell 2 =>
        (d.angular k (pairDistance z.1 z.2 i j) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((d.smooth k 0).continuous.measurable.comp hdist)
    simp only [K, block_original, originalLaw]
    exact hangular.mul (measurable_pairKernel A c true i j)
  exact activeRadialSections_of_weightedMarginals p ϑ (width := some (width d (2*k+1)))
    (width_bounds d _) 0 0 n K hm
    (pairWeightedMarginals_of_fibreSchur p K hm (lowerClock_pairBand_fibreSchur d A c k B))
    _ _ (LowerClock.cut_boundedEnergy x B N u) (LowerClock.cut_boundedEnergy x B N v)

end QG.Scalar.Scattering
