import QG.Scalar.Scattering.Collision.Mixed.MixedMeasuredKernel
import QG.Scalar.Scattering.Collision.Angular.MixedChartAction

/-! The external tensor slots for the measured diagonal and both bare exits. -/

noncomputable section
open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private screen_opposite_basis_linear from QG.Scalar.Scattering.Collision.Angular.PairScreen
open private measurable_trialMixedRestAngularKernel trialMixedRestAngularKernel_locally_bounded
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing

private theorem screen_tree_rest_input (c : Constants) {m : ℝ} (hm : 0 < m)
    (u : Angle) {s : ℕ} (q : Shell s) (j : Spins s) (w : ℂ) :
    Screen u.val (Sum.elim (fun i : Hel =>
      w * treeEntry c (boostedRestPair (m, 0) u) q ![sc, .inl i] j) 0) := by
  classical
  rw [boostedRestPair_at_rest hm]
  let p := opposite m u.val
  let modes (i : Hel) : PairIndex 2 s → Mode :=
    Sum.elim (fun l => basisMode (p l) (![sc, .inl i] l))
      (fun l => basisMode (q l) (j l))
  obtain ⟨L, hL⟩ := tree_multilinear c (signedLegs p q)
  let J := L.toLinearMap (modes (0,0)) (Sum.inl 1)
  have he (i : Hel) : treeEntry c p q ![sc, .inl i] j =
      J (basisMode (p 1) (.inl i)) := by
    unfold treeEntry
    rw [hL]
    change L (modes i) =
      L (Function.update (modes (0,0)) (.inl 1) (basisMode (p 1) (.inl i)))
    congr 1
    funext l
    rcases l with l | l
    · fin_cases l <;> simp [modes]
    · simp [modes]
  change Screen u.val (Sum.elim (fun i : Hel => w * treeEntry c p q ![sc, .inl i] j) 0)
  simpa only [he, LinearMap.smul_apply, smul_eq_mul] using
    screen_opposite_basis_linear m hm u (w • J)

private theorem screen_tree_rest_output (c : Constants) {m : ℝ} (hm : 0 < m)
    (v : Angle) (p : Shell 2) (i : Spins 2) (w : ℂ) :
    Screen v.val (Sum.elim (fun j : Hel =>
      w * treeEntry c p (boostedRestPair (m, 0) v) i ![sc, .inl j]) 0) := by
  classical
  rw [boostedRestPair_at_rest hm]
  let q := opposite m v.val
  let modes (j : Hel) : PairIndex 2 2 → Mode :=
    Sum.elim (fun l => basisMode (p l) (i l))
      (fun l => basisMode (q l) (![sc, .inl j] l))
  obtain ⟨L, hL⟩ := tree_multilinear c (signedLegs p q)
  let J := L.toLinearMap (modes (0,0)) (Sum.inr 1)
  have he (j : Hel) : treeEntry c p q i ![sc, .inl j] =
      J (basisMode (q 1) (.inl j)) := by
    unfold treeEntry
    rw [hL]
    change L (modes j) =
      L (Function.update (modes (0,0)) (.inr 1) (basisMode (q 1) (.inl j)))
    congr 1
    funext l
    rcases l with l | l
    · simp [modes]
    · fin_cases l <;> simp [modes]
  change Screen v.val (Sum.elim (fun j : Hel => w * treeEntry c p q i ![sc, .inl j]) 0)
  simpa only [he, LinearMap.smul_apply, smul_eq_mul] using
    screen_opposite_basis_linear m hm v (w • J)

/-- The rest total associated to any positive mass. -/
def measuredRestTotal (m : ℝ) (hm : 0 < m) : futureCone :=
  ⟨(m,0), by simpa [futureCone] using hm⟩

private theorem trialMixedRestAngularKernel_tree (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (P : futureCone) (v u : Angle) (i j : Hel) :
    let t := c.G * invariantMass P ^ 2 / c.hbar
    let b := ⟪u.val, v.val⟫_ℝ
    trialMixedRestAngularKernel A c β P v u i j =
      ((pairChargeMultiplier A t b + β t * A.bump b : ℝ) : ℂ) *
      treeEntry c (boostedRestPair P u) (boostedRestPair P v) ![sc, .inl j] ![sc, .inl i] := by
  have hm (a : Hel) : mixedPair ![sc, Sum.inl a] := by simp [mixedPair, sc]
  have hl (a : Hel) : lead ![sc, Sum.inl a] = 0 := by simp [lead, sc]
  have hb : pairCos (boostedRestPair P u) (boostedRestPair P v)
      ![sc, Sum.inl j] ![sc, Sum.inl i] = ⟪u.val, v.val⟫_ℝ := by
    rw [pairCos_boostedRestPair P P.property, hl, hl, ite_eq_left rfl, ite_eq_left rfl]
  simp only [trialMixedRestAngularKernel, trialPrescribedBlock, Pi.add_apply, mul_add]
  rw [show 2 * pairKernel A c false (boostedRestPair P u) (boostedRestPair P v)
      ![sc, Sum.inl j] ![sc, Sum.inl i] = boostedOrderedSG c A false P v u i j from rfl,
    boostedOrderedSG_charge c A P.property]
  simp only [trialPairCorrection, hm, and_self, ite_true, total_boostedRestPair _ P.property,
    hb, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem angularScreens_trialMixedRestAngularKernel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) {m : ℝ} (hm : 0 < m) :
    AngularScreens (trialMixedRestAngularKernel A c β (measuredRestTotal m hm)) := by
  intro v u i j
  let P := measuredRestTotal m hm
  let t := c.G * invariantMass P ^ 2 / c.hbar
  let b := ⟪u.val, v.val⟫_ℝ
  let w : ℂ := ((pairChargeMultiplier A t b + β t * A.bump b : ℝ) : ℂ)
  change Screen v.val (Sum.elim (fun a => trialMixedRestAngularKernel A c β P v u a j) 0) ∧
    Screen u.val (Sum.elim (trialMixedRestAngularKernel A c β P v u i) 0)
  have he (a b : Hel) :
      trialMixedRestAngularKernel A c β P v u a b =
        w * treeEntry c (boostedRestPair P u) (boostedRestPair P v) ![sc, .inl b] ![sc, .inl a] :=
    trialMixedRestAngularKernel_tree A c β P v u a b
  constructor
  · simp_rw [he]
    exact screen_tree_rest_output c hm v (boostedRestPair P u) ![sc, .inl j] w
  · rw [show trialMixedRestAngularKernel A c β P v u i = fun a =>
        w * treeEntry c (boostedRestPair P u) (boostedRestPair P v)
          ![sc, .inl a] ![sc, .inl i] from funext (he i)]
    exact screen_tree_rest_input c hm u (boostedRestPair P v) ![sc, .inl i] w

theorem angularScreens_trialMixedRestAngularSeries (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) {m : ℝ} (hm : 0 < m) :
    AngularScreens (angularSeries (trialMixedRestAngularKernel A c β (measuredRestTotal m hm))) := by
  let P := measuredRestTotal m hm
  obtain ⟨C, _, hC⟩ := trialMixedRestAngularKernel_locally_bounded A c β hβ P
  exact screen_angularSeries (angularScreens_trialMixedRestAngularKernel A c β hm)
    (measurable_trialMixedRestAngularKernel A c β hβ P) ⟨C, hC.self_of_nhds⟩

theorem screen_ordinaryMixedRestEntry (A : CollisionData) (c : Constants) (n : ℕ)
    {m : ℝ} (hm : 0 < m) (u : Angle) (v : OrdinaryRestIndex n) :
    Screen u.val (Sum.elim (fun i => ordinaryMixedRestEntry A c n (m,0) (u,i) v) 0) := by
  classical
  let p := boostedRestPair (m,0) u
  let q := restShellAt ((m,0), v.1)
  by_cases hn : 5 ≤ 2+(2+n)
  · have he (i : Hel) : ordinaryMixedRestEntry A c n (m,0) (u,i) v =
        ((invariantMass (m,0) ^ n : ℝ) * ordinaryWindow A c p q /
          Real.sqrt ((2+n).factorial * (2 : ℕ).factorial : ℝ) : ℝ) *
          treeEntry c p q ![sc, .inl i] v.2 := by
      simp only [ordinaryMixedRestEntry, higherOrdinaryBlock, hn, mem_univ, and_self, ite_true,
        ordinaryBlock, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, p, q]
      ring
    simp_rw [he]
    exact screen_tree_rest_input c hm u q v.2 _
  · simp only [ordinaryMixedRestEntry, higherOrdinaryBlock, hn, false_and, ite_false,
      Pi.zero_apply, smul_zero]
    exact Boson.screen_zero _

theorem screen_markedRestKernel (A : CollisionData) (c : Constants)
    {m : ℝ} (hm : 0 < m) (u : Angle) (v : MarkedRestIndex) :
    Screen u.val (Sum.elim (fun i => markedRestKernel A c (m,0) (u,i) v) 0) := by
  classical
  let p := boostedRestPair (m,0) u
  let q := restShellAt ((m,0), v.1)
  have hi (i : Hel) : ¬ allScalar ![sc, Sum.inl i] := by
    intro h
    simpa [sc] using h 1
  let F (a : Fin 3) (i : Hel) := addedMarkSlot A c p q a ![sc, .inl i] v.2
  have hsum (i : Hel) : markedRestKernel A c (m,0) (u,i) v = ∑ a, F a i :=
    marked_true_sub_false_eq_sum_addedMarkSlot A c p q _ _
  simp_rw [hsum]
  have he : (Sum.elim (fun i => ∑ a, F a i) 0 : Fibre) =
      ∑ a, Sum.elim (F a) 0 := by
    funext i
    cases i <;> simp [Finset.sum_apply]
  rw [he]
  refine Finset.sum_induction _ (Screen u.val) (fun _ _ => Boson.screen_add)
    (Boson.screen_zero _) (fun a _ => ?_)
  dsimp only [F]
  unfold addedMarkSlot
  rcases hv : v.2 a with _ | _
  · simp only [hi, false_and, ite_false]
    have he (i : Hel) : (markedWindow A c p q a : ℂ) * treeEntry c p q ![sc, .inl i] v.2 /
        Real.sqrt 12 = ((markedWindow A c p q a : ℂ) / Real.sqrt 12) *
          treeEntry c p q ![sc, .inl i] v.2 := by ring
    simp_rw [he]
    exact screen_tree_rest_input c hm u q v.2 _
  · exact Boson.screen_zero _

end QG.Scalar.Scattering
