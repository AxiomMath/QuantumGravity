import QG.Scalar.Measurements.NullFaces.Operators.FaceExteriorWriter
import QG.Boson.Diagonal
import QG.Scalar.Fields.Occupation.FockSector

/-! The high-frequency and particle-count events on the actual incident waves. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Integration QG.Boson

variable {H : Hilbert} {hbar : ℝ}

/-- The actual symmetric-sector chart of a supplied Fock carrier. -/
def faceFockSectors (F : Fock H hbar) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

/-- Counts particles whose individual free energy exceeds the threshold. -/
def faceMomentumCount (hbar a : ℝ) : ShellObservable ℝ where
  value n k := ∑ j : Fin n, if a < hbar * ‖k j‖ then (1 : ℝ) else 0
  measurable n := by
    apply Finset.measurable_sum
    intro j _
    change Measurable (({k : Shell n | a < hbar * ‖k j‖}).indicator (fun _ => (1 : ℝ)))
    exact measurable_const.indicator (measurableSet_lt measurable_const (by fun_prop))
  perm n σ k := Equiv.sum_comp σ fun j => if a < hbar * ‖k j‖ then (1 : ℝ) else 0

/-- The occupation event for at least the prescribed count of particles
above the threshold, on the native Fock carrier. -/
def faceMomentumOccupation (F : Fock H hbar) (a q : ℝ) : Op H :=
  ((faceMomentumCount hbar a).spectral (faceFockSectors F)).P (Set.Ici q)

theorem faceMomentumOccupation_projection (F : Fock H hbar) (a q : ℝ) :
    IsStarProjection (faceMomentumOccupation F a q) := by
  let S := (faceMomentumCount hbar a).spectral (faceFockSectors F)
  refine ⟨?_, S.symm _ measurableSet_Ici⟩
  change S.P (Set.Ici q) * S.P (Set.Ici q) = S.P (Set.Ici q)
  simpa only [Set.inter_self] using
    (S.inter (Set.Ici q) (Set.Ici q) measurableSet_Ici measurableSet_Ici).symm

theorem faceMomentumOccupation_wave (F : Fock H hbar) (a q : ℝ) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, F.wave n (faceMomentumOccupation F a q v) k =
      if q ≤ (faceMomentumCount hbar a).value n k then F.wave n v k else 0 :=
  (faceMomentumCount hbar a).spectral_event (faceFockSectors F) (Set.Ici q)
    measurableSet_Ici n v

private theorem faceMomentumCount_energy {a q : ℝ} (hh : 0 ≤ hbar) (ha : 0 < a)
    (hq : 0 < q) {n : ℕ} (k : Shell n) (hk : q ≤ (faceMomentumCount hbar a).value n k) :
    a * q < (freeTotal hbar k).1 := by
  classical
  let E (j : Fin n) := hbar * ‖k j‖
  let B (j : Fin n) : ℝ := if a < E j then 1 else 0
  change q ≤ ∑ j, B j at hk
  have hSome : ∃ j, a < E j := by
    by_contra! hNone
    have hZero : (∑ j, B j) = 0 := by simp [B, fun j => not_lt.mpr (hNone j)]
    linarith
  obtain ⟨j, hj⟩ := hSome
  have hSum : ∑ i, E i = (freeTotal hbar k).1 := by
    simp [freeTotal, E, Prod.fst_sum, smul_eq_mul]
  calc
    a * q ≤ a * ∑ i, B i := mul_le_mul_of_nonneg_left hk ha.le
    _ = ∑ i, a * B i := Finset.mul_sum ..
    _ < ∑ i, E i := by
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : a < E i
        · simpa [B, hi] using hi.le
        · simpa [B, hi] using mul_nonneg hh (norm_nonneg (k i))
      · exact ⟨j, Finset.mem_univ _, by simp [B, hj]⟩
    _ = _ := hSum

/-- The actual occupation count controls total spectral energy pointwise.
This gives the Markov bound on the original mixed stock. In particular
`q = 1` gives the probability of any occupation above `a`. -/
theorem faceMomentumOccupation_mass (F : Fock H hbar) (hh : 0 ≤ hbar)
    (ρ : State H) {E a q : ℝ} (ha : 0 < a) (hq : 0 < q) (hE : MeanBound ρ F.energy E) :
    promisedStockEnergy ρ (faceMomentumOccupation F a q) ≤ E / (a * q) := by
  let T := faceMomentumOccupation F a q
  let P := F.energy.P (Set.Iic (a * q))
  have hKill (v : H.E) : T (P v) = 0 := by
    apply (faceFockSectors F).ext
    intro n
    have hEnergy := F.particles (Prod.fst ⁻¹' Set.Iic (a * q))
      (measurable_fst measurableSet_Iic) n v
    rw [← F.totalEnergy (Set.Iic (a * q)) measurableSet_Iic] at hEnergy
    filter_upwards [faceMomentumOccupation_wave F a q n (P v), hEnergy,
      QG.Scalar.Fields.wave_zero (faceFockSectors F) n] with k hk hp hz
    change F.wave n (T (P v)) k = F.wave n (0 : H.E) k
    change F.wave n (P v) k =
      (if (freeTotal hbar k).1 ≤ a * q then F.wave n v k else 0) at hp
    change F.wave n (0 : H.E) k = 0 at hz
    rw [hk, hp, hz]
    by_cases h : q ≤ (faceMomentumCount hbar a).value n k
    · rw [ite_eq_left h, ite_eq_right (not_le_of_gt (faceMomentumCount_energy hh ha hq k h))]
    · rw [ite_eq_right h]
  have hMass : promisedStockEnergy ρ T ≤ promisedStockEnergy ρ (1 - P) := by
    have hSum (A : Op H) : Summable (fun j => ‖A (ρ.vec j)‖ ^ 2) :=
      (idleSquare (amplify ℕ A (faceDensityVector ρ))).summable
    apply (hSum T).tsum_le_tsum _ (hSum (1 - P))
    intro j
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hEq : T ((1 - P) (ρ.vec j)) = T (ρ.vec j) := by
      rw [sub_apply, one_apply_eq_self, map_sub, hKill, sub_zero]
    rw [← hEq]
    simpa only [one_mul] using T.le_of_opNorm_le
      ((faceMomentumOccupation_projection F a q).norm_le _) ((1 - P) (ρ.vec j))
  exact hMass.trans (faceEnergyCut_complement_mass F.energy ρ (mul_pos ha hq) hE)

end QG.Scalar.Laboratory
