import QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestEnergyMeasure

/-! Added marks on the laboratory shell with the canonical normalization. -/

noncomputable section
open Set
open scoped Classical BigOperators InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson

private theorem step_mem_Icc (A : CollisionData) (x : ℝ) : A.χ x ∈ Icc 0 1 := by
  constructor
  · simpa only [A.step.2.1 (min x 1) (min_le_right _ _)] using A.step.1 (min_le_left x 1)
  · simpa only [A.step.2.2 (max x 2) (le_max_right _ _)] using A.step.1 (le_max_left x 2)

private theorem mul_mem_unitInterval {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    x * y ∈ Icc 0 1 :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩

private theorem prod_mem_unitInterval {I : Type} (s : Finset I) (f : I → ℝ)
    (h : ∀ x ∈ s, f x ∈ Icc 0 1) : (∏ x ∈ s, f x) ∈ Icc 0 1 :=
  ⟨Finset.prod_nonneg fun x hx => (h x hx).1,
    Finset.prod_le_one₀ (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)⟩

theorem abs_markedWindow_le_one (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) : |markedWindow A c p q a| ≤ 1 := by
  have hz (x : ℝ) : A.zeta x ∈ Icc 0 1 := by
    unfold CollisionData.zeta
    exact ⟨sub_nonneg.mpr (step_mem_Icc A _).2, sub_le_self _ (step_mem_Icc A _).1⟩
  have h : markedWindow A c p q a ∈ Icc 0 1 := by
    unfold markedWindow
    apply mul_mem_unitInterval
    · apply mul_mem_unitInterval
      · exact mul_mem_unitInterval (mul_mem_unitInterval (hz _) (step_mem_Icc A _))
          (step_mem_Icc A _)
      · exact prod_mem_unitInterval _ _ fun _ _ =>
          mul_mem_unitInterval (step_mem_Icc A _) (step_mem_Icc A _)
    · exact prod_mem_unitInterval _ _ fun _ _ => mul_mem_unitInterval
        (mul_mem_unitInterval (step_mem_Icc A _) (step_mem_Icc A _))
        (prod_mem_unitInterval _ _ fun _ _ => step_mem_Icc A _)
  rw [abs_of_nonneg h.1]
  exact h.2

theorem markedRho_eq_restSoftEnergy (p : Shell 2) (q : Shell 3) (a : Fin 3) :
    markedRho p q a = restSoftEnergy (total p) (q a) / invariantMass (total p) := by
  unfold markedRho restSoftEnergy
  rw [div_div, pow_two]

private theorem total_restMomenta {n : ℕ} (P : Four) (hP : ‖P.2‖ < P.1) (p : Shell n)
    (hp : total p = P) :
    total (fun l => (rest P (nullVec (p l))).2) = (invariantMass P, 0) := by
  let L := inverseBoost (pairBoost P hP)
  change total (momentumMap L ∘ p) = _
  calc
    total (momentumMap L ∘ p) = L.L (total p) := by
      simp only [total, Function.comp_apply, ← momentum_null, map_sum]
    _ = (invariantMass P, 0) := by rw [hp]; exact rest_totalMomentum P hP

private theorem markedRho_rest_eq (p : Shell 2) (q : Shell 3) (a : Fin 3)
    (hP : ‖(total p).2‖ < (total p).1) :
    let P := total p
    let pR : Shell 2 := fun l => (rest P (nullVec (p l))).2
    let qR : Shell 3 := fun l => (rest P (nullVec (q l))).2
    markedRho pR qR a = markedRho p q a := by
  intro P pR qR
  let L := inverseBoost (pairBoost P hP)
  have hpR := total_restMomenta P hP p rfl
  have hq : rest P (nullVec (q a)) = nullVec (qR a) := momentum_null L _
  have he := L.metric P (nullVec (q a))
  change minkowski (rest P P) (rest P (nullVec (q a))) = _ at he
  rw [rest_totalMomentum P hP, hq] at he
  unfold markedRho
  change -minkowski (total pR) (nullVec (qR a)) / invariantMass (total pR)^2 =
    -minkowski P (nullVec (q a)) / invariantMass P^2
  rw [hpR, invariantMass_rest _ (invariantMass_pos_of_future P hP).le, he]

/-- A boost-independent bound on every cutoff-weighted spin entry. The
factor of mass cubed appears after expressing the pole in soft energy. -/
theorem exists_markedWindow_tree_boosted_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData) (p : Shell 2) (q : Shell 3)
      (a : Fin 3) (i : Spins 2) (j : Spins 3), A.Rs ≤ 1/2 → c.vertex * invariantMass (total p) < 1 →
      total p = total q → ‖(total p).2‖ < (total p).1 →
      0 < restSoftEnergy (total p) (q a) →
      let m := invariantMass (total p)
      ‖(markedWindow A c p q a : ℂ) * treeEntry c p q i j‖ ≤
        C * m^3 * (1 + Real.log (1 / (c.vertex * m))) ^ b /
          restSoftEnergy (total p) (q a) := by
  obtain ⟨K, hK, b, hrest⟩ := exists_marked_rest_tree_bound c
  let D : ℝ := (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3)
  let C := (972 : ℝ)^5 * D * K
  refine ⟨C, by unfold C D; positivity, b, ?_⟩
  intro A p q a i j hsmall hz hcon hP hE m
  let P := total p
  let ℓ := 1 + Real.log (1 / (c.vertex * m))
  let ρ := markedRho p q a
  have hm : 0 < m := invariantMass_pos_of_future P hP
  by_cases hn : markedWindow A c p q a = 0
  · simp only [hn, Complex.ofReal_zero, zero_mul, norm_zero]
    have hC : 0 ≤ C := by unfold C D; positivity
    have hℓ : 0 ≤ ℓ := by
      unfold ℓ
      have hb : 1 ≤ 1 / (c.vertex * m) :=
        (le_div_iff₀ (mul_pos (vertex_pos c) hm)).mpr (by simpa only [one_mul] using hz.le)
      have hl := Real.log_nonneg hb
      linarith
    exact div_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg hm.le _)) (pow_nonneg hℓ _)) hE.le
  let pR : Shell 2 := fun l => (rest P (nullVec (p l))).2
  let qR : Shell 3 := fun l => (rest P (nullVec (q l))).2
  have hpR : total pR = (m, 0) := total_restMomenta P hP p rfl
  have hqR : total qR = (m, 0) := total_restMomenta P hP q hcon.symm
  have hW : markedWindow A c p q a = markedWindow A c pR qR a := markedWindow_eq_rest A c p q a hm
  have hρ : markedRho pR qR a = ρ := markedRho_rest_eq p q a hP
  have hρE : ρ = restSoftEnergy P (q a) / m := markedRho_eq_restSoftEnergy p q a
  have hentry (i' : Spins 2) (j' : Spins 3) :
      ‖(markedWindow A c pR qR a : ℂ) * treeEntry c pR qR i' j'‖ ≤ K * m^2 * ℓ^b / ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_markedWindow_le_one A c pR qR a)).trans ?_
    rw [← hρ]
    exact hrest A pR qR a i' j' m hm hpR hqR hsmall (hW ▸ hn)
  have hL := norm_markedWindow_tree_le_rest_entries A c p q a i j hcon hm
  change ‖(markedWindow A c p q a : ℂ) * treeEntry c p q i j‖ ≤
    C * m^3 * ℓ^b / restSoftEnergy P (q a)
  refine hL.trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => hentry i' j') (by positivity)).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hρE]
  unfold C D
  field_simp [hE.ne', hm.ne']

end QG.Scalar.Scattering
