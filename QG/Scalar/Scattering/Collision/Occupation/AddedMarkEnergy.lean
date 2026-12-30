import QG.Scalar.Scattering.Collision.Occupation.AddedMarkBlockBound
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyRow

/-! Energy normalization of the canonical added marked coefficient. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

def addedMarkEnergyDenominator (p : Shell 2) (q : Shell 3) (a : Fin 3) : ℝ :=
  let σ := markedOutputPermutation a
  Real.sqrt (hardEnergyProduct p 0 1) * Real.sqrt (hardEnergyProduct q (σ 0) (σ 1))

def energyNormalizedAddedMark (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) : ℂ :=
  addedMarkSlot A c p q a i j / (addedMarkEnergyDenominator p q a : ℂ)

theorem measurable_energyNormalizedAddedMark (A : CollisionData) (c : Constants) (a : Fin 3)
    (i : Spins 2) (j : Spins 3) :
    Measurable (fun z : Shell 2 × Shell 3 => energyNormalizedAddedMark A c z.1 z.2 a i j) := by
  unfold energyNormalizedAddedMark
  exact (measurable_addedMarkSlot A c a i j).div
    (Complex.continuous_ofReal.measurable.comp (by unfold addedMarkEnergyDenominator hardEnergyProduct; fun_prop))

private theorem minkowski_sub_null (P : Four) (k : Space3) :
    minkowski (P - nullVec k) (P - nullVec k) =
      minkowski P P - 2 * minkowski P (nullVec k) := by
  simp only [minkowski, nullVec, Prod.fst_sub, Prod.snd_sub, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm k P.2]
  ring

private theorem hardProducts_of_window_last (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2)
    {p : Shell 2} {q : Shell 3} (hP : ‖(total p).2‖ < (total p).1)
    (hcon : total p = total q) (hn : markedWindow A c p q 2 ≠ 0) :
    let m := invariantMass (total p)
    m^2 ≤ 4 * hardEnergyProduct p 0 1 ∧
      7/8 * m^2 ≤ 4 * hardEnergyProduct q 0 1 := by
  intro m
  let P := total p
  let z := c.vertex * m
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have h := markedWindow_cuts A c p q 2 hm hn
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hz₁ : z < 1/2 := h.ceiling.trans_le hA
  have hρ : markedRho p q 2 ≤ 1/16 :=
    h.softUpper.le.trans ((pow_le_pow_left₀ hz.le hz₁.le 4).trans (by norm_num))
  have hs : -minkowski P (nullVec (q 2)) ≤ (1/16) * m^2 :=
    (div_le_iff₀ (sq_pos_of_pos hm)).mp hρ
  have hm₂ : m^2 = -minkowski P P := Real.sq_sqrt (Real.sqrt_pos.mp hm).le
  have hQ : P - nullVec (q 2) = nullVec (q 0) + nullVec (q 1) := by
    rw [show P = total q from hcon, total, Fin.sum_univ_three, add_sub_cancel_right]
  have hmass : 7/8 * m^2 ≤ -minkowski (P - nullVec (q 2)) (P - nullVec (q 2)) := by
    rw [minkowski_sub_null]
    linarith only [hm₂, hs]
  have hQmass : invariantMass (P - nullVec (q 2)) ^ 2 =
      -minkowski (P - nullVec (q 2)) (P - nullVec (q 2)) :=
    Real.sq_sqrt ((by positivity : 0 ≤ 7/8 * m^2).trans hmass)
  constructor
  · unfold m
    rw [total, Fin.sum_univ_two]
    exact null_pair_mass_sq_le_energy _ _
  · calc
      _ ≤ invariantMass (P - nullVec (q 2)) ^ 2 := hQmass ▸ hmass
      _ ≤ _ := by rw [hQ]; exact null_pair_mass_sq_le_energy _ _

/-- The energy product of the four hard laboratory legs controls the
square of the common mass, uniformly over boosts. -/
theorem addedMarkEnergyDenominator_lower (A : CollisionData) (c : Constants) (hA : A.Rs ≤ 1/2)
    {p : Shell 2} {q : Shell 3} (a : Fin 3) (hP : ‖(total p).2‖ < (total p).1)
    (hcon : total p = total q) (hn : markedWindow A c p q a ≠ 0) :
    (invariantMass (total p))^2 / 8 ≤ addedMarkEnergyDenominator p q a := by
  let m := invariantMass (total p)
  let σ := markedOutputPermutation a
  have hm : 0 < m := invariantMass_pos_of_future (total p) hP
  have hcon' : total p = total (q ∘ σ) := by simpa only [total_perm] using hcon
  have hn' : markedWindow A c p (q ∘ σ) 2 ≠ 0 := by
    rwa [markedWindow_output_permute, show σ 2 = a from markedOutputPermutation_two a]
  obtain ⟨hL, hR⟩ := hardProducts_of_window_last A c hA hP hcon' hn'
  have hl : 0 ≤ hardEnergyProduct p 0 1 := by unfold hardEnergyProduct; positivity
  have hr : 0 ≤ hardEnergyProduct q (σ 0) (σ 1) := by unfold hardEnergyProduct; positivity
  have hleft : m / 2 ≤ Real.sqrt (hardEnergyProduct p 0 1) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hl]
    change m^2 ≤ _ at hL
    nlinarith only [hL]
  have hright : m / 4 ≤ Real.sqrt (hardEnergyProduct q (σ 0) (σ 1)) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hr]
    change 7/8 * m^2 ≤ 4 * hardEnergyProduct q (σ 0) (σ 1) at hR
    nlinarith only [hR, sq_nonneg m]
  unfold addedMarkEnergyDenominator
  calc
    _ = (m / 2) * (m / 4) := by unfold m; ring
    _ ≤ _ := mul_le_mul hleft hright (by positivity) (Real.sqrt_nonneg _)

theorem addedMarkSlot_eq_energyNormalized_mul (A : CollisionData) (c : Constants)
    (hA : A.Rs ≤ 1/2) {p : Shell 2} {q : Shell 3}
    (a : Fin 3) (i : Spins 2) (j : Spins 3) (hP : ‖(total p).2‖ < (total p).1)
    (hcon : total p = total q) :
    addedMarkSlot A c p q a i j =
      energyNormalizedAddedMark A c p q a i j * (addedMarkEnergyDenominator p q a : ℂ) := by
  by_cases hn : markedWindow A c p q a = 0
  · simp [energyNormalizedAddedMark, addedMarkSlot_eq_zero_of_window_zero A c p q a i j hn]
  have hd := addedMarkEnergyDenominator_lower A c hA a hP hcon hn
  have hm := invariantMass_pos_of_future _ hP
  have hd₀ : 0 < addedMarkEnergyDenominator p q a := (by positivity : 0 < (invariantMass (total p))^2 / 8).trans_le hd
  unfold energyNormalizedAddedMark
  exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd₀.ne')).symm

theorem energyNormalizedAddedMark_output_permute (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    energyNormalizedAddedMark A c p (q ∘ markedOutputPermutation a) 2 i
      (j ∘ markedOutputPermutation a) = energyNormalizedAddedMark A c p q a i j := by
  have h₂ : markedOutputPermutation (2 : Fin 3) = Equiv.refl (Fin 3) := by
    ext l
    fin_cases l <;> rfl
  simp only [energyNormalizedAddedMark, addedMarkSlot_output_permute, markedOutputPermutation_two,
    addedMarkEnergyDenominator, hardEnergyProduct, h₂, Equiv.refl_apply, Function.comp_apply]

/-- After transferring energy weights to both wave packets the same
simple soft pole has one remaining power of the mass in its numerator. -/
theorem exists_energyNormalizedAddedMark_boosted_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (p : Shell 2) (q : Shell 3)
      (a : Fin 3) (i : Spins 2) (j : Spins 3), A.Rs ≤ 1/2 →
      c.vertex * invariantMass (total p) < 1 →
      total p = total q → ‖(total p).2‖ < (total p).1 →
      0 < restSoftEnergy (total p) (q a) →
      let m := invariantMass (total p)
      ‖energyNormalizedAddedMark A c p q a i j‖ ≤
        C * m * (1 + Real.log (1 / (c.vertex * m))) ^ b /
          restSoftEnergy (total p) (q a) := by
  obtain ⟨K, hK, b, h⟩ := exists_markedWindow_tree_boosted_bound c
  refine ⟨8 * K, by positivity, b, ?_⟩
  intro A p q a i j hA hz hcon hP hE m
  have hm : 0 < m := invariantMass_pos_of_future _ hP
  let ℓ := 1 + Real.log (1 / (c.vertex * m))
  let E := restSoftEnergy (total p) (q a)
  have hℓ : 0 ≤ ℓ := by
    have hlog := Real.log_nonneg ((le_div_iff₀ (mul_pos (vertex_pos c) hm)).mpr
      (by simpa only [one_mul] using hz.le))
    dsimp only [ℓ]
    linarith
  have hR : 0 ≤ (8 * K) * m * ℓ^b / E := by positivity
  by_cases hn : markedWindow A c p q a = 0
  · simpa only [energyNormalizedAddedMark, addedMarkSlot_eq_zero_of_window_zero A c p q a i j hn,
      zero_div, norm_zero] using hR
  have hd := addedMarkEnergyDenominator_lower A c hA a hP hcon hn
  have hd₀ : 0 < m^2/8 := by positivity
  have hdd : 0 < addedMarkEnergyDenominator p q a := hd₀.trans_le hd
  have hk := (norm_addedMarkSlot_le A c p q a i j).trans (h A p q a i j hA hz hcon hP hE)
  unfold energyNormalizedAddedMark
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdd.le]
  calc
    _ ≤ (K * m^3 * ℓ^b / E) / (m^2/8) := div_le_div₀ (by positivity) hk hd₀ hd
    _ = _ := by
      change (K * m^3 * ℓ^b / E) / (m^2/8) = (8 * K) * m * ℓ^b / E
      field_simp [hm.ne', show E ≠ 0 from hE.ne']

end QG.Scalar.Scattering
