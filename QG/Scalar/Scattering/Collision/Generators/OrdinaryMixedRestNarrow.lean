import QG.Scalar.Scattering.Collision.Occupation.MarkedRestContinuity
import QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestColumn

/-! Ordinary column continuity in the physical four-total chart. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

open private ordinaryUnitPair restShellAt_ordinaryUnitPair
  from QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestColumn
open private restShellAt_rest restShellAt_momentumMap from QG.Scalar.Scattering.Collision.Occupation.MarkedRestContinuity

private theorem restShellAt_leg_iff_ne_zero (n : ℕ) (p : RestShapes n) {P : Four}
    (hP : P ∈ futureCone) (i : Fin (2+n)) : restShellAt (P,p) i ≠ 0 ↔ p.val i ≠ 0 := by
  constructor
  · intro h hp
    apply h
    change (boostTo P (invariantMass P • nullVec (p.val i))).2 = 0
    simp [hp, nullVec, boostTo]
  · intro hp h
    have hp' := congrFun (restShellAt_rest n hP p) i
    rw [h, show (rest P (nullVec (0 : Space3))).2 = 0 by simp [rest, boostTo, nullVec]] at hp'
    exact (smul_ne_zero (invariantMass_pos_of_future P hP).ne' hp) hp'.symm

private theorem ordinary_rest_squareMass_eq {a b : ℕ} (p : RestShapes a) (q : RestShapes b)
    {P : Four} (hP : P ∈ futureCone) (D : Finset (PairIndex (2+a) (2+b))) :
    squareMass (signedLegs (restShellAt (P,p)) (restShellAt (P,q))) D =
      invariantMass P ^ 2 * squareMass (signedLegs p.val q.val) D := by
  have hm := invariantMass_pos_of_future P hP
  rw [restShellAt_momentumMap a hP p, restShellAt_momentumMap b hP q,
    ordinary_signedLegs_momentumMap, squareMass_lorentz, signedLegs_smul _ hm.le, squareMass_smul]

private theorem continuousAt_ordinaryWindow_rest (A : CollisionData) (c : Constants)
    {a b : ℕ} (p : RestShapes a) (q : RestShapes b) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => ordinaryWindow A c (restShellAt (Q,p)) (restShellAt (Q,q))) P := by
  let z (Q : Four) := c.vertex * invariantMass Q
  let w (D : Finset (PairIndex (2+a) (2+b))) := |squareMass (signedLegs p.val q.val) D|
  have hz : Continuous z := by unfold z invariantMass minkowski; fun_prop
  have hz₀ : 0 < z P := mul_pos (vertex_pos c) (invariantMass_pos_of_future P hP)
  have hl : ContinuousAt (fun Q => 1 + Real.log (1/z Q)) P :=
    continuousAt_const.add ((continuousAt_const.div hz.continuousAt hz₀.ne').log
      (div_ne_zero one_ne_zero hz₀.ne'))
  have hc : Continuous A.χ := (A.smooth 0).continuous
  have hζ : ContinuousAt (fun Q => A.zeta (z Q / A.R (2+a+(2+b)))) P :=
    continuousAt_const.sub (hc.continuousAt.comp (continuousAt_const.mul (hz.continuousAt.div_const _)))
  have hprod : ContinuousAt (fun Q => ∏ D ∈ internal (PairIndex (2+a) (2+b)),
      A.χ ((1 + Real.log (1/z Q)) * w D)) P :=
    tendsto_finsetProd _ fun D _ => hc.continuousAt.comp (hl.mul continuousAt_const)
  apply (hζ.mul hprod).congr
  filter_upwards [isOpen_futureCone.mem_nhds hP] with Q hQ
  have ht : total (restShellAt (Q,p)) = Q := total_restShellAt (z := (Q,p)) hQ
  have hm := invariantMass_pos_of_future Q hQ
  unfold ordinaryWindow
  simp only [ht]
  symm
  change A.zeta (z Q / A.R (2+a+(2+b))) *
      (∏ D ∈ internal (PairIndex (2+a) (2+b)), A.χ ((1 + Real.log (1/z Q)) *
        |squareMass (signedLegs (restShellAt (Q,p)) (restShellAt (Q,q))) D| /
          invariantMass Q ^ 2)) = _
  congr 1
  apply Finset.prod_congr rfl
  intro D _
  rw [ordinary_rest_squareMass_eq p q hQ, abs_mul, abs_of_nonneg (sq_nonneg (invariantMass Q))]
  dsimp only [w]
  field_simp [hm.ne']

/-- The ordinary coefficient of each exact incoming angle and outgoing
shape is continuous at every future-timelike total. Singular unit-rest
shapes have zero ordinary window throughout the chart. -/
theorem continuousAt_ordinaryMixedRestEntry (A : CollisionData) (c : Constants)
    (n : ℕ) (u : AngularIndex) (v : OrdinaryRestIndex n) {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => ordinaryMixedRestEntry A c n Q u v) P := by
  let p := ordinaryUnitPair u.1
  let q := v.1
  by_cases hd : 5 ≤ 2+(2+n)
  · simp only [ordinaryMixedRestEntry, higherOrdinaryBlock, hd, mem_univ, and_self, ite_true]
    simp_rw [← restShellAt_ordinaryUnitPair]
    change ContinuousAt (fun Q => invariantMass Q^n •
      ordinaryBlock A c (restShellAt (Q,p)) (restShellAt (Q,q)) ![sc, Sum.inl u.2] v.2) P
    have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
    refine (hm.continuousAt.pow n).smul ?_
    by_cases hreg : (∀ i, p.val i ≠ 0) ∧ (∀ j, q.val j ≠ 0) ∧
        ∀ D ∈ internal (PairIndex 2 (2+n)), squareMass (signedLegs p.val q.val) D ≠ 0
    · have hp : ContinuousAt (fun Q : Four => restShellAt (Q,p)) P :=
        (continuousAt_restShellAt (z := (P,p)) hP).comp_of_eq
          (continuous_id.prodMk continuous_const).continuousAt rfl
      have hq : ContinuousAt (fun Q : Four => restShellAt (Q,q)) P :=
        (continuousAt_restShellAt (z := (P,q)) hP).comp_of_eq
          (continuous_id.prodMk continuous_const).continuousAt rfl
      have hh (D) (hD : D ∈ internal (PairIndex 2 (2+n))) :
          squareMass (signedLegs (restShellAt (P,p)) (restShellAt (P,q))) D ≠ 0 := by
        rw [ordinary_rest_squareMass_eq p q hP]
        exact mul_ne_zero (pow_ne_zero _ (invariantMass_pos_of_future P hP).ne') (hreg.2.2 D hD)
      have ht : ContinuousAt (fun z : Shell 2 × Shell (2+n) =>
          treeEntry c z.1 z.2 ![sc, Sum.inl u.2] v.2) (restShellAt (P,p), restShellAt (P,q)) :=
        (smooth_treeEntry c ![sc, Sum.inl u.2] v.2 (restShellAt (P,p), restShellAt (P,q))
        (fun i => (restShellAt_leg_iff_ne_zero 0 p hP i).mpr (hreg.1 i))
        (fun j => (restShellAt_leg_iff_ne_zero n q hP j).mpr (hreg.2.1 j)) hh).continuousAt
      unfold ordinaryBlock
      exact ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_ordinaryWindow_rest A c p q hP)).mul
        (ht.comp_of_eq (hp.prodMk hq) rfl)).div_const _
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [isOpen_futureCone.mem_nhds hP] with Q hQ
      have hwin : ordinaryWindow A c (restShellAt (Q,p)) (restShellAt (Q,q)) = 0 := by
        by_contra hw
        obtain ⟨hp,hq⟩ := ordinaryWindow_legs_ne_zero A c (by decide : 2 ≤ 2)
          (by omega : 2 ≤ 2+n) _ _ hw
        refine hreg ⟨fun i => (restShellAt_leg_iff_ne_zero 0 p hQ i).mp (hp i),
          fun j => (restShellAt_leg_iff_ne_zero n q hQ j).mp (hq j), ?_⟩
        intro D hD hzero
        have hs := abs_pos.mp (ordinaryWindow_transfer_pos A c _ _ hw D hD).2.1
        rw [ordinary_rest_squareMass_eq p q hQ, hzero, mul_zero] at hs
        exact hs rfl
      simp [ordinaryBlock, hwin]
  · simp only [ordinaryMixedRestEntry, higherOrdinaryBlock, hd, false_and,
      ite_false, Pi.zero_apply, smul_zero, continuousAt_const]

end QG.Scalar.Scattering
