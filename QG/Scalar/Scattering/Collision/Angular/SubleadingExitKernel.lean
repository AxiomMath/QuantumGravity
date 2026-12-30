import QG.Scalar.Scattering.Collision.Angular.SubleadingExit
import QG.Scalar.Scattering.Collision.Angular.PairScreen
import QG.Scalar.Scattering.Collision.Angular.PairAngles

/-! The scalar-to-tensor two-particle kernel on the positive rest chart. -/

noncomputable section

open Function MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre physicalRestCentre_massParameter
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private subleadingScalarSpin from QG.Scalar.Scattering.Collision.Angular.SubleadingRest
open private subleadingTrial_scalar from QG.Scalar.Scattering.Collision.Angular.SubleadingGeneratorElastic
open private injectionAntipode from QG.Scalar.Scattering.Collision.Angular.SubleadingInjection

private abbrev exitSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def tensorPair (j : Spins 2) : Prop := ∀ l, j l ≠ sc

private theorem tensorPair_iff (j : Spins 2) : tensorPair j ↔ j 0 ≠ sc ∧ j 1 ≠ sc := by
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h l => by fin_cases l; exacts [h.1, h.2]⟩

/-- The exact scalar-to-tensor pair entry. The arguments are output, input, spin. -/
def subleadingExitKernel (A : CollisionData) (c : Constants) (m : ℝ)
    (l a : Angle) (j : Spins 2) : ℂ :=
  if tensorPair j then pairKernel A c true (opposite m a.val) (opposite m l.val) subleadingScalarSpin j
  else 0

theorem measurable_subleadingExitKernel (A : CollisionData) (c : Constants) (m : ℝ)
    (j : Spins 2) : Measurable (fun z : Angle × Angle => subleadingExitKernel A c m z.2 z.1 j) := by
  by_cases hj : tensorPair j
  · simp only [subleadingExitKernel, ite_eq_left hj]
    have h : Continuous (fun a : Angle => opposite m a.val) := by unfold opposite; fun_prop
    let restPair (z : Angle × Angle) : Shell 2 × Shell 2 :=
      (opposite m z.1.val, opposite m z.2.val)
    have hPair : Measurable restPair :=
      (h.measurable.comp measurable_fst).prodMk (h.measurable.comp measurable_snd)
    change Measurable ((fun z : Shell 2 × Shell 2 =>
      pairKernel A c true z.1 z.2 subleadingScalarSpin j) ∘ restPair)
    exact (measurable_pairKernel A c true subleadingScalarSpin j).comp hPair
  · simp only [subleadingExitKernel, ite_eq_right hj]
    exact measurable_const

private theorem subleadingExitKernel_tree (A : CollisionData) (c : Constants) {ξ : ℝ}
    (hξ : 0 < ξ) (l a : Angle) (j : Spins 2) :
    let m := c.mass * Real.sqrt ξ
    subleadingExitKernel A c m l a j = if tensorPair j then
      (pairChargeMultiplier A ξ ⟪a.val,l.val⟫_ℝ / 2 : ℝ) •
        treeEntry c (opposite m a.val) (opposite m l.val) subleadingScalarSpin j else 0 := by
  intro m
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hP (z : Angle) : boostedRestPair P z = opposite m z.val :=
    boostedRestPair_at_rest hm z
  by_cases hj : tensorPair j
  · have hlead : lead j = 0 := by simp [lead, hj 1]
    have hs : ¬ allScalar j := fun h => hj 0 (h 0)
    have hi : ¬ mixedPair subleadingScalarSpin := by simp [mixedPair, subleadingScalarSpin]
    have hcos : pairCos (boostedRestPair P a) (boostedRestPair P l) subleadingScalarSpin j =
        ⟪a.val,l.val⟫_ℝ := by
      simp only [pairCos_boostedRestPair P P.property, hlead, show lead subleadingScalarSpin = 0 by
        simp [lead, subleadingScalarSpin], ite_true]
    have hmass : c.G * invariantMass P ^ 2 / c.hbar = ξ := physicalRestCentre_massParameter c ⟨ξ,hξ⟩
    simp only [subleadingExitKernel, ite_eq_left hj, ← hP, pairKernel, total_boostedRestPair P P.property,
      hmass, hcos, hs, and_false, ite_false, hi, false_and,
      add_zero, Complex.real_smul]
    let Z := treeEntry c (boostedRestPair P a) (boostedRestPair P l) subleadingScalarSpin j
    let Q := pairChargeMultiplier A ξ ⟪a.val,l.val⟫_ℝ
    change Z / 2 * (Q : ℂ) = ((Q / 2 : ℝ) : ℂ) * Z
    push_cast
    ring
  · simp only [subleadingExitKernel, ite_eq_right hj]

private theorem pairChargeMultiplier_neg (A : CollisionData) (ξ b : ℝ) :
    pairChargeMultiplier A ξ (-b) = pairChargeMultiplier A ξ b := by
  have h : ((1 - -b)/2) * (1 - (1 - -b)/2) = ((1-b)/2) * (1 - (1-b)/2) := by ring
  unfold pairChargeMultiplier
  dsimp only
  rw [h]

private theorem opposite_antipode (m : ℝ) (l : Angle) :
    opposite m (injectionAntipode l).val = opposite m l.val ∘ exitSwap := by
  funext j
  fin_cases j <;> simp [opposite, exitSwap, injectionAntipode, angleIsometry, smul_neg, neg_smul,
    neg_div]

private theorem subleadingExitKernel_swap (A : CollisionData) (c : Constants) {ξ : ℝ}
    (hξ : 0 < ξ) (l a : Angle) (j : Spins 2) :
    let m := c.mass * Real.sqrt ξ
    subleadingExitKernel A c m (injectionAntipode l) a (j ∘ exitSwap) =
      subleadingExitKernel A c m l a j := by
  intro m
  have ht : tensorPair (j ∘ exitSwap) ↔ tensorPair j :=
    ⟨fun h s => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (exitSwap.symm s),
      fun h s => h (exitSwap s)⟩
  rw [subleadingExitKernel_tree A c hξ (injectionAntipode l) a (j ∘ exitSwap),
    subleadingExitKernel_tree A c hξ l a j, ht, opposite_antipode]
  split
  · have hi : ⟪a.val,(injectionAntipode l).val⟫_ℝ = -⟪a.val,l.val⟫_ℝ := inner_neg_right _ _
    rw [hi, pairChargeMultiplier_neg]
    exact congrArg (fun z : ℂ => (pairChargeMultiplier A ξ ⟪a.val,l.val⟫_ℝ / 2 : ℝ) • z)
      (treeEntry_permutation c 2 2 (Equiv.refl _) exitSwap
        (opposite m a.val) (opposite m l.val) subleadingScalarSpin j)
  · rfl

private theorem opposite_leg_ne_zero {m : ℝ} (hm : 0 < m) (l : Angle) (t : Fin 2) :
    opposite m l.val t ≠ 0 := by
  have hnorm : ‖l.val‖ = 1 := mem_sphere_zero_iff_norm.mp l.property
  have hl : l.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  fin_cases t
  · exact smul_ne_zero (half_pos hm).ne' hl
  · exact smul_ne_zero (show -m/2 ≠ 0 by linarith) hl

private theorem treeEntry_out_screen (c : Constants) (p q : Shell 2) (i j : Spins 2)
    (t : Fin 2) (hq : q t ≠ 0) :
    Screen (q t) (fun d => treeEntry c p q i (Function.update j t d)) := by
  let modes : PairIndex 2 2 → Mode :=
    Sum.elim (fun l => basisMode (p l) (i l)) (fun l => basisMode (q l) (j l))
  obtain ⟨L,hL⟩ := tree_multilinear c (signedLegs p q)
  let F := L.toLinearMap modes (Sum.inr t)
  have he (d : Component) : treeEntry c p q i (Function.update j t d) = F (basisMode (q t) d) := by
    unfold treeEntry
    rw [hL]
    change L _ = L (Function.update modes (Sum.inr t) (basisMode (q t) d))
    congr 1
    funext k
    rcases k with k | k
    · simp [modes]
    · by_cases hk : k = t
      · subst k; simp [modes]
      · simp [modes, hk, Function.update_of_ne]
  simp only [he]
  exact screen_basisMode_linear (q t) hq F

private theorem subleadingExitKernel_screen (A : CollisionData) (c : Constants) {ξ : ℝ}
    (hξ : 0 < ξ) (l a : Angle) :
    let m := c.mass * Real.sqrt ξ
    SpinScreened (opposite m l.val) (subleadingExitKernel A c m l a) := by
  intro m t j
  let p := opposite m a.val
  let q := opposite m l.val
  let w : ℂ := ((pairChargeMultiplier A ξ ⟪a.val,l.val⟫_ℝ / 2 : ℝ) : ℂ)
  let s : Fin 2 := exitSwap t
  have hst : s ≠ t := by fin_cases t <;> decide
  have hslots (v : Fin 2) : v = t ∨ v = s := by fin_cases t <;> fin_cases v <;> decide
  have he (x y : Axis) : tensorPair (Function.update j t (tt x y)) ↔ j s ≠ sc := by
    constructor
    · intro h
      simpa only [Function.update_of_ne hst] using h s
    · intro h v
      rcases hslots v with rfl | rfl
      · simp [tt, sc]
      · simpa only [Function.update_of_ne hst] using h
  have hentry (x y : Axis) : subleadingExitKernel A c m l a (Function.update j t (tt x y)) =
      if j s ≠ sc then w * treeEntry c p q subleadingScalarSpin (Function.update j t (tt x y)) else 0 := by
    rw [subleadingExitKernel_tree A c hξ l a (Function.update j t (tt x y)), he]
    simp only [w, p, q, m, Complex.real_smul]
  simp only [Screen, hentry]
  by_cases hj : j s ≠ sc
  · have hq : q t ≠ 0 := opposite_leg_ne_zero (mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)) l t
    have hs := Boson.screen_smul w (treeEntry_out_screen c p q subleadingScalarSpin j t hq)
    simpa only [Screen, ite_eq_left hj, Pi.smul_apply, smul_eq_mul] using hs
  · simp [hj]

private theorem subleadingTrial_exit_split (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) (l a : Angle) (j : Spins 2) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    let m := c.mass * Real.sqrt ξ
    trialPrescribedBlock A c β 2 2 (boostedRestPair P a) (boostedRestPair P l) subleadingScalarSpin j =
      subleadingExitKernel A c m l a j +
        if allScalar j then subleadingElasticRow c A ξ l a else 0 := by
  intro P m
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  have hs : allScalar subleadingScalarSpin := fun _ => rfl
  have hi : ¬ mixedPair subleadingScalarSpin := by simp [mixedPair, subleadingScalarSpin]
  have hP (z : Angle) : boostedRestPair P z = opposite m z.val := boostedRestPair_at_rest hm z
  by_cases hj : allScalar j
  · have hJ : j = subleadingScalarSpin := funext hj
    subst j
    have ht : ¬ tensorPair subleadingScalarSpin := by intro h; exact h 0 rfl
    simpa only [ite_eq_left hs, subleadingExitKernel, ite_eq_right ht, zero_add] using
      subleadingTrial_scalar c A β hξ l a
  · have he : trialPrescribedBlock A c β 2 2 (boostedRestPair P a) (boostedRestPair P l)
        subleadingScalarSpin j = pairKernel A c true (opposite m a.val) (opposite m l.val)
          subleadingScalarSpin j := by
      change pairKernel A c false (boostedRestPair P a) (boostedRestPair P l) subleadingScalarSpin j +
          trialPairCorrection A c β (boostedRestPair P a) (boostedRestPair P l) subleadingScalarSpin j = _
      rw [hP, hP]
      simp only [trialPairCorrection, hi, false_and, and_false, ite_false, add_zero, pairKernel]
    rw [he, ite_eq_right hj, add_zero]
    by_cases ht : tensorPair j
    · simp only [subleadingExitKernel, ite_eq_left ht]
    · have hmix : mixedPair j := by
        simp only [tensorPair_iff, not_and_or, not_not] at ht
        have hn : ¬ (j 0 = sc ∧ j 1 = sc) := by
          rintro ⟨h0,h1⟩
          exact hj (fun k => by fin_cases k; exacts [h0,h1])
        rcases ht with h0 | h1
        · exact Or.inl ⟨h0, fun h1 => hn ⟨h0,h1⟩⟩
        · exact Or.inr ⟨fun h0 => hn ⟨h0,h1⟩, h1⟩
      have htotal : total (opposite m a.val) = total (opposite m l.val) :=
        (opposite_total m hm a).trans (opposite_total m hm l).symm
      rw [subleadingExitKernel, ite_eq_right ht, ← map_eq_zero_iff _ (starRingEnd ℂ).injective,
        ← pairKernel_adjoint A c true _ _ _ _ htotal]
      exact pairKernel_mixed_to_unmixed A c true _ _ _ _ hmix hi

end QG.Scalar.Scattering
