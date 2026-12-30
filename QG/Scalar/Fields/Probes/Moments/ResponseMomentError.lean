import QG.Scalar.Fields.Probes.Moments.ResponseMomentEnclosure
import QG.Boson.Free

/-! Ordinary cut-energy graph control for the errors in the response moment
    enclosures. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Recognition QG.Spectral

private def responseMomentWithEnergy (hbar : ℝ) : ShellObservable (ℝ × ℝ) where
  value n k := ((freeTotal hbar k).1, responseMomentObservable.value n k)
  measurable n := (measurable_fst.comp ((ShellObservable.charge hbar).measurable n)).prodMk
    (responseMomentObservable.measurable n)
  perm n σ k := by
    have he : (freeTotal hbar (k ∘ σ)).1 = (freeTotal hbar k).1 :=
      congrArg (fun p : Four => p.1) ((ShellObservable.charge hbar).perm n σ k)
    rw [he, responseMomentObservable.perm]

private theorem response_moment_le_energy {hbar : ℝ} (hh : 0 < hbar) {n : ℕ} (k : Shell n) :
    responseMomentObservable.value n k ≤ ((2 : ℝ) ^ (8 / 15 : ℝ) / hbar) * (freeTotal hbar k).1 := by
  change (∑ i : Fin n, responseRemovalLeg (k i)) ≤ _
  rw [freeTotal_time, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold responseRemovalLeg
  have hm : ‖k i‖ ^ (23 / 15 : ℝ) = ‖k i‖ ^ (8 / 15 : ℝ) * ‖k i‖ := by
    rw [show (23 / 15 : ℝ) = 8 / 15 + 1 by norm_num,
      Real.rpow_add' (norm_nonneg _) (by norm_num), Real.rpow_one]
  have hr : (2 : ℝ) ^ (8 / 15 : ℝ) / hbar * (hbar * ‖k i‖) =
      (2 : ℝ) ^ (8 / 15 : ℝ) * ‖k i‖ := by
    field_simp [hh.ne']
  rw [hr]
  split
  · next h =>
      rw [hm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) h (by norm_num)) (norm_nonneg _)
  · positivity

/-- Any error controlled in the ordinary cut-energy graph of order `d/2`
    has a clipped response moment graph of the same order. This applies
    irrespective of which placement enclosure the error lies outside. -/
theorem response_momentGraph_of_energy {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : 0 < hbar) (d : ℕ) {v y : H.E}
    (hy : Graph ((S.fock hbar).energy.power ((d : ℝ) / 2)) v y) :
    let B := Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / hbar)) ^ d)
    ∃ z, ResponseMomentGraph S d v z ∧ ‖z‖ ≤ B * ‖y‖ := by
  dsimp only
  let K := max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / hbar)
  let B := Real.sqrt (K ^ d)
  let A := (responseMomentWithEnergy hbar).spectral S
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ := zero_le_one.trans hK
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  let g (p : ℝ × ℝ) : ℂ := (min B (Real.sqrt ((1 + p.2) ^ d) / (1 + max 0 p.1) ^ ((d : ℝ) / 2)) : ℝ)
  have hnorm (p : ℝ × ℝ) : ‖g p‖ ≤ B := by
    have hnon : 0 ≤ min B (Real.sqrt ((1 + p.2) ^ d) / (1 + max 0 p.1) ^ ((d : ℝ) / 2)) := by
      exact le_min hB (div_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
    change ‖((min B (Real.sqrt ((1 + p.2) ^ d) / (1 + max 0 p.1) ^ ((d : ℝ) / 2)) : ℝ) : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_of_nonneg hnon]
    exact min_le_left _ _
  have hg : IsBoundedBorel g := ⟨by dsimp [g]; fun_prop, B, hnorm⟩
  let z := A.bounded g y
  refine ⟨z, ?_, ((A.bounded g).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (boundedNorm A hg hB hnorm) (norm_nonneg _))⟩
  intro n
  have hy' := (S.energy_graph (powerMeas ((d : ℝ) / 2)) v y).mp hy
  filter_upwards [hy' n, (responseMomentWithEnergy hbar).spectral_bounded S hg n y] with k hyk hzk
  let E := (freeTotal hbar k).1
  have hE : 0 ≤ E := by dsimp [E]; rw [freeTotal_time]; positivity
  have hBase : 0 < 1 + E := by positivity
  have hDen : 0 < (1 + E) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hBase _
  have hm : 1 + responseMomentObservable.value n k ≤ K * (1 + E) := by
    have h := (response_moment_le_energy hh k).trans
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _) hE)
    change responseMomentObservable.value n k ≤ K * E at h
    linarith only [h, hK]
  have hm₀ : 0 ≤ 1 + responseMomentObservable.value n k := by
    change 0 ≤ 1 + ∑ i : Fin n, responseRemovalLeg (k i)
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => responseRemovalLeg_nonneg _)
  have hRoot : Real.sqrt ((1 + E) ^ d) = (1 + E) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hBase.le]
    ring_nf
  have hClip : Real.sqrt ((1 + responseMomentObservable.value n k) ^ d) / (1 + E) ^ ((d : ℝ) / 2) ≤ B := by
    apply (div_le_iff₀ hDen).mpr
    have h := Real.sqrt_le_sqrt (pow_le_pow_left₀ hm₀ hm d)
    rwa [mul_pow, Real.sqrt_mul (pow_nonneg hK₀ d), hRoot] at h
  rw [hzk, hyk]
  change ((min B (Real.sqrt ((1 + responseMomentObservable.value n k) ^ d) / (1 + max 0 E) ^ ((d : ℝ) / 2)) : ℝ) : ℂ) •
      (((1 + E) ^ ((d : ℝ) / 2) : ℝ) : ℂ) • S.wave n v k =
    ((Real.sqrt ((1 + responseMomentObservable.value n k) ^ d) : ℝ) : ℂ) • S.wave n v k
  rw [max_eq_right hE, min_eq_right hClip, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hDen.ne']

private theorem response_momentGraph_add {H : Hilbert} {S : Sectors H} {d : ℕ}
    {u v z y : H.E} (hu : ResponseMomentGraph S d u z) (hv : ResponseMomentGraph S d v y) :
    ResponseMomentGraph S d (u + v) (z + y) := by
  intro n
  filter_upwards [S.wave_add n u v, S.wave_add n z y, hu n, hv n] with k h₁ h₂ a b
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply, a, b, smul_add]

/-- A retained enclosed column supplies the placement price. Its discarded
    error only needs the ordinary cut-energy graph of order `d/2`.
    The graph is for the exact sum of the retained column and its error. -/
theorem response_momentGraph_of_approximation {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : 0 < hbar) (d : ℕ) {R : ℝ} {v u y : H.E}
    (hSupport : ∀ n, ∀ᵐ k ∂volume, responseMomentObservable.value n k ≤ R ∨ S.wave n u k = 0)
    (hy : Graph ((S.fock hbar).energy.power ((d : ℝ) / 2)) (v - u) y) :
    let B := Real.sqrt ((max 1 ((2 : ℝ) ^ (8 / 15 : ℝ) / hbar)) ^ d)
    ∃ z, ResponseMomentGraph S d v z ∧ ‖z‖ ≤ Real.sqrt ((1 + R) ^ d) * ‖u‖ + B * ‖y‖ := by
  obtain ⟨z₁, hz₁, hn₁⟩ := response_momentGraph_of_support S d u hSupport
  obtain ⟨z₂, hz₂, hn₂⟩ := response_momentGraph_of_energy S hh d hy
  have h := response_momentGraph_add hz₁ hz₂
  rw [show u + (v - u) = v by abel] at h
  exact ⟨z₁ + z₂, h, (norm_add_le _ _).trans (add_le_add hn₁ hn₂)⟩

end QG.Scalar.Fields
