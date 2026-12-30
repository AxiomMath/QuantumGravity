import QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumn
import QG.Scalar.Scattering.Collision.Generators.OrdinaryTransfer
import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth

/-! Pointwise continuity in the common future timelike total. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical ContDiff ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

private abbrev I₅ := PairIndex 2 3

private theorem atRest_unit_future : ((1 : ℝ), (0 : Space3)) ∈ futureCone := by
  change ‖(0 : Space3)‖ < 1
  simp

private def markedUnitPair (u : Angle) : RestShapes 0 :=
  ⟨boostedRestPair (1, 0) u, total_boostedRestPair _ atRest_unit_future u⟩

private theorem boostedRestPair_eq_restShellAt (P : Four) (u : Angle) :
    boostedRestPair P u = restShellAt (P, markedUnitPair u) := by
  let m := invariantMass P
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  funext j
  change (boostTo P (nullVec (opposite m u.val j))).2 =
    (boostTo P (m • nullVec (boostedRestPair (1, 0) u j))).2
  rw [boostedRestPair_at_rest (by norm_num : (0 : ℝ) < 1)]
  have hs : opposite m u.val j = m • opposite 1 u.val j := by
    fin_cases j <;> simp [opposite, smul_smul] <;> ring_nf
  rw [hs, show nullVec (m • opposite 1 u.val j) = m • nullVec (opposite 1 u.val j) from
    Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm]) rfl]

private theorem restShellAt_rest (n : ℕ) {P : Four} (hP : P ∈ futureCone)
    (q : RestShapes n) :
    (fun l => (rest P (nullVec (restShellAt (P, q) l))).2) = invariantMass P • q.val := by
  funext l
  rw [show restShellAt (P, q) = shellAt q.val (invariantMass P) P from rfl,
    nullVec_shellAt q.val (invariantMass_pos_of_future P hP).le P hP, rest_boostTo P hP]
  rfl

private theorem restShellAt_momentumMap (n : ℕ) {P : Four} (hP : P ∈ futureCone)
    (q : RestShapes n) :
    restShellAt (P, q) = momentumMap (pairBoost P hP) ∘ (invariantMass P • q.val) := by
  funext l
  change (boostTo P (invariantMass P • nullVec (q.val l))).2 =
    (boostTo P (nullVec (invariantMass P • q.val l))).2
  rw [show nullVec (invariantMass P • q.val l) = invariantMass P • nullVec (q.val l) from
    Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg (invariantMass_pos_of_future P hP).le]) rfl]

private def UnitRegular (p : Shell 2) (q : Shell 3) : Prop :=
  (∀ l, p l ≠ 0) ∧ (∀ l, q l ≠ 0) ∧
    ∀ X : Finset I₅, X.card = 2 → squareMass (signedLegs p q) X ≠ 0

private theorem unitRegular_of_markedRadialWindow_ne_zero (A : CollisionData) (c : Constants)
    (p : RestShapes 0) (q : RestShapes 1) (a : Fin 3) {m : ℝ} (hm : 0 < m)
    (hn : markedRadialWindow A c p.val q.val a m ≠ 0) : UnitRegular p.val q.val := by
  rw [← markedWindow_rest_dilate A c p.val q.val a (restShapes_total p) hm] at hn
  have hp : total (m • p.val) = (m, 0) := by rw [total_smul _ hm.le, restShapes_total]; simp
  have hq : total (m • q.val) = (m, 0) := by rw [total_smul _ hm.le, restShapes_total]; simp
  have hmass : 0 < invariantMass (total (m • p.val)) := by
    rw [hp, invariantMass_rest m hm.le]
    exact hm
  have h := markedWindow_rest_regular A c (m • p.val) (m • q.val) a (hp.trans hq.symm) hmass hn
  dsimp only at h
  simp only [hp, rest_at_rest m hm, show ∀ w : Space3, (nullVec w).2 = w from fun _ => rfl] at h
  obtain ⟨hin, hout, hpair⟩ := h
  refine ⟨fun l hl => hin l ?_, fun l hl => hout l ?_, fun X hX hzero => hpair X hX ?_⟩
  · simp [hl]
  · simp [hl]
  · rw [signedLegs_smul _ hm.le, squareMass_smul, hzero, mul_zero]

private theorem markedWindow_chart_eq (A : CollisionData) (c : Constants)
    (p : RestShapes 0) (q : RestShapes 1) (a : Fin 3) {P : Four} (hP : P ∈ futureCone) :
    markedWindow A c (restShellAt (P, p)) (restShellAt (P, q)) a =
      markedRadialWindow A c p.val q.val a (invariantMass P) := by
  have htotal : total (restShellAt (P, p)) = P := total_restShellAt hP
  have hm := invariantMass_pos_of_future P hP
  have he := markedWindow_eq_rest A c (restShellAt (P, p)) (restShellAt (P, q)) a
    (show 0 < invariantMass (total (restShellAt (P, p))) by rwa [htotal])
  dsimp only at he
  rw [htotal, restShellAt_rest 0 hP p, restShellAt_rest 1 hP q] at he
  exact he.trans (markedWindow_rest_dilate A c p.val q.val a (restShapes_total p) hm)

set_option maxHeartbeats 350000 in
private theorem continuousAt_markedRestShellSlot (A : CollisionData) (c : Constants)
    (p : RestShapes 0) (q : RestShapes 1) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => addedMarkSlot A c (restShellAt (Q, p)) (restShellAt (Q, q)) a i j) P := by
  let g (Q : Four) := addedMarkSlot A c (restShellAt (Q, p)) (restShellAt (Q, q)) a i j
  have hFuture : ∀ᶠ Q in 𝓝 P, Q ∈ futureCone := isOpen_futureCone.mem_nhds hP
  by_cases hreg : UnitRegular p.val q.val
  · have hp (l : Fin 2) : restShellAt (P, p) l ≠ 0 := by
      intro hz
      have hh := congrFun (restShellAt_rest 0 hP p) l
      rw [hz, show (rest P (nullVec (0 : Space3))).2 = 0 by simp [rest, boostTo, nullVec]] at hh
      exact (smul_ne_zero (invariantMass_pos_of_future P hP).ne' (hreg.1 l)) hh.symm
    have hq (l : Fin 3) : restShellAt (P, q) l ≠ 0 := by
      intro hz
      have hh := congrFun (restShellAt_rest 1 hP q) l
      rw [hz, show (rest P (nullVec (0 : Space3))).2 = 0 by simp [rest, boostTo, nullVec]] at hh
      exact (smul_ne_zero (invariantMass_pos_of_future P hP).ne' (hreg.2.1 l)) hh.symm
    let k := signedLegs (restShellAt (P, p)) (restShellAt (P, q))
    have hpair (X : Finset I₅) (hX : X.card = 2) : squareMass k X ≠ 0 := by
      have hm := invariantMass_pos_of_future P hP
      dsimp only [k]
      rw [restShellAt_momentumMap 0 hP p, restShellAt_momentumMap 1 hP q,
        ordinary_signedLegs_momentumMap, squareMass_lorentz, signedLegs_smul _ hm.le, squareMass_smul]
      exact mul_ne_zero (pow_ne_zero _ hm.ne') (hreg.2.2 X hX)
    have hint (X : Finset I₅) (hX : X ∈ internal I₅) : squareMass k X ≠ 0 := by
      by_cases hc : X.card = 2
      · exact hpair X hc
      have hcard : Fintype.card I₅ = 5 := by decide
      have hcp : Xᶜ.card = 2 := by
        have h := (Finset.mem_filter.mp hX).2
        rw [Finset.card_compl]
        omega
      have hs : ∑ l, k l = 0 := by
        change ∑ l, signedLegs (restShellAt (P, p)) (restShellAt (P, q)) l = 0
        rw [signedLegs_sum_eq,
          (total_restShellAt (z := (P, p)) hP), (total_restShellAt (z := (P, q)) hP), sub_self]
      have hh : ∑ l ∈ Xᶜ, k l = -(∑ l ∈ X, k l) := by
        apply eq_neg_of_add_eq_zero_left
        rw [Finset.sum_compl_add_sum, hs]
      have he : squareMass k Xᶜ = squareMass k X := by
        simp only [squareMass, hh, minkowski, Prod.fst_neg, Prod.snd_neg, inner_neg_left,
          inner_neg_right, mul_neg, neg_mul, neg_neg]
      exact he ▸ hpair Xᶜ hcp
    have hep : Continuous (fun Q : Four => (Q, p)) := continuous_id.prodMk continuous_const
    have heq : Continuous (fun Q : Four => (Q, q)) := continuous_id.prodMk continuous_const
    have hpC : ContinuousAt (fun Q => restShellAt (Q, p)) P :=
      (continuousAt_restShellAt (n := 0) (z := (P, p)) hP).comp_of_eq
        (hep.continuousAt (x := P)) rfl
    have hqC : ContinuousAt (fun Q => restShellAt (Q, q)) P :=
      (continuousAt_restShellAt (n := 1) (z := (P, q)) hP).comp_of_eq
        (heq.continuousAt (x := P)) rfl
    let z₀ : Shell 2 × Shell 3 := (restShellAt (P, p), restShellAt (P, q))
    have ht₀ : ContinuousAt (fun z : Shell 2 × Shell 3 => treeEntry c z.1 z.2 i j) z₀ :=
      (smooth_treeEntry c i j z₀ hp hq hint).continuousAt
    let Z (Q : Four) : Shell 2 × Shell 3 := (restShellAt (Q, p), restShellAt (Q, q))
    have hZ : Tendsto Z (𝓝 P) (𝓝 z₀) := hpC.prodMk hqC
    have hTree := ht₀.tendsto.comp hZ
    have ht : ContinuousAt (fun Q => treeEntry c (restShellAt (Q, p)) (restShellAt (Q, q)) i j) P := by
      exact hTree
    have hmC : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
    have hcut₀ : ContinuousAt (markedRadialWindow A c p.val q.val a) (invariantMass P) :=
      (contDiffAt_markedRadialWindow A c p.val q.val a 0
        (invariantMass_pos_of_future P hP)).continuousAt
    have hcut : ContinuousAt (fun Q : Four => markedRadialWindow A c p.val q.val a (invariantMass Q)) P :=
      hcut₀.comp_of_eq (hmC.continuousAt (x := P)) rfl
    have hw : ContinuousAt (fun Q => markedWindow A c (restShellAt (Q, p)) (restShellAt (Q, q)) a) P := by
      apply hcut.congr
      filter_upwards [hFuture] with Q hQ
      exact (markedWindow_chart_eq A c p q a hQ).symm
    by_cases hs : allScalar i ∧ (∀ b ≠ a, j b = sc)
    · cases hj : j a <;> simp only [addedMarkSlot, hj, ite_eq_left hs, continuousAt_const]
    cases hj : j a with
    | inr t => simp only [addedMarkSlot, hj, continuousAt_const]
    | inl t =>
      simp only [addedMarkSlot, hj, ite_eq_right hs]
      exact ((Complex.continuous_ofReal.continuousAt.comp hw).mul ht).div_const _
  · have hg : ∀ Q ∈ futureCone, g Q = 0 := by
      intro Q hQ
      apply addedMarkSlot_eq_zero_of_window_zero
      rw [markedWindow_chart_eq A c p q a hQ]
      by_contra hn
      exact hreg (unitRegular_of_markedRadialWindow_ne_zero A c p q a
        (invariantMass_pos_of_future Q hQ) hn)
    apply (continuousAt_const (y := (0 : ℂ))).congr
    exact hFuture.mono fun Q hQ => (hg Q hQ).symm

/-- Each exact marked rest coefficient is continuous in the positive total
for every fixed incoming angle and outgoing unit-rest shape. -/
theorem continuousAt_markedRestKernel (A : CollisionData) (c : Constants)
    (u : AngularIndex) (v : MarkedRestIndex) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => markedRestKernel A c Q u v) P := by
  simp only [markedRestKernel, boostedRestPair_eq_restShellAt,
    marked_true_sub_false_eq_sum_addedMarkSlot]
  simp only [Fin.sum_univ_three]
  exact ((continuousAt_markedRestShellSlot A c _ _ 0 _ _ hP).add
    (continuousAt_markedRestShellSlot A c _ _ 1 _ _ hP)).add
    (continuousAt_markedRestShellSlot A c _ _ 2 _ _ hP)

end QG.Scalar.Scattering
