import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic
import QG.Scalar.Scattering.Collision.Generators.BlockMeasurable
import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth

/-! Ordinary block continuity under the common-total transport. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_eq_momentumMap continuousAt_shellAt_invariantMass
  treeRegular_momentumMap_smul from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic

private theorem invariantMass_total_shellAt {r : ℕ} (p : Shell r) {P : Four}
    (hP : P ∈ futureCone) :
    invariantMass (total (shellAt p (invariantMass P) P)) =
      invariantMass P * invariantMass (total p) := by
  let L := pairBoost P hP
  rw [shellAt_eq_momentumMap p hP, ordinary_total_momentumMap, total_smul _
    (invariantMass_pos_of_future P hP).le]
  change invariantMass (L.L (invariantMass P • total p)) = _
  have h (k : Four) : invariantMass (L.L k) = invariantMass k := by
    unfold invariantMass
    rw [L.metric]
  rw [h, invariantMass_smul _ (invariantMass_pos_of_future P hP).le]

private theorem squareMass_shellAt {r s : ℕ} (p : Shell r) (q : Shell s) {P : Four}
    (hP : P ∈ futureCone) (D : Finset (PairIndex r s)) :
    squareMass (signedLegs (shellAt p (invariantMass P) P) (shellAt q (invariantMass P) P)) D =
      invariantMass P ^ 2 * squareMass (signedLegs p q) D := by
  rw [shellAt_eq_momentumMap p hP, shellAt_eq_momentumMap q hP,
    ordinary_signedLegs_momentumMap, squareMass_lorentz,
    signedLegs_smul _ (invariantMass_pos_of_future P hP).le, squareMass_smul]

private theorem shellAt_leg_ne_zero_iff {r : ℕ} (p : Shell r) {P : Four}
    (hP : P ∈ futureCone) (l : Fin r) :
    shellAt p (invariantMass P) P l ≠ 0 ↔ p l ≠ 0 := by
  let L := pairBoost P hP
  rw [shellAt_eq_momentumMap p hP]
  change momentumMap L (invariantMass P • p l) ≠ 0 ↔ p l ≠ 0
  constructor
  · intro hn hz
    apply hn
    rw [hz, smul_zero, momentumMap_zero]
  · intro hp hn
    rw [← momentumMap_zero L] at hn
    exact (smul_ne_zero (invariantMass_pos_of_future P hP).ne' hp) (momentumMap_injective L hn)

private theorem continuousAt_ordinaryWindow_shellAt (A : CollisionData) (c : Constants)
    {r s : ℕ} (p : Shell r) (q : Shell s) (hp : total p ∈ futureCone)
    {P : Four} (hP : P ∈ futureCone) :
    ContinuousAt (fun Q => ordinaryWindow A c (shellAt p (invariantMass Q) Q)
      (shellAt q (invariantMass Q) Q)) P := by
  let z (Q : Four) := c.vertex * (invariantMass Q * invariantMass (total p))
  let w (D : Finset (PairIndex r s)) :=
    |squareMass (signedLegs p q) D| / invariantMass (total p) ^ 2
  have hz : Continuous z := by unfold z invariantMass minkowski; fun_prop
  have hz₀ : 0 < z P := mul_pos (vertex_pos c)
    (mul_pos (invariantMass_pos_of_future P hP) (invariantMass_pos_of_future _ hp))
  have hl : ContinuousAt (fun Q => 1 + Real.log (1 / z Q)) P :=
    continuousAt_const.add ((continuousAt_const.div hz.continuousAt hz₀.ne').log
      (div_ne_zero one_ne_zero hz₀.ne'))
  have hc : Continuous A.χ := (A.smooth 0).continuous
  have hζ : ContinuousAt (fun Q => A.zeta (z Q / A.R (r+s))) P :=
    continuousAt_const.sub (hc.continuousAt.comp (continuousAt_const.mul (hz.continuousAt.div_const _)))
  have hprod : ContinuousAt (fun Q => ∏ D ∈ internal (PairIndex r s),
      A.χ ((1 + Real.log (1 / z Q)) * w D)) P :=
    tendsto_finsetProd _ fun D _ => hc.continuousAt.comp (hl.mul continuousAt_const)
  apply (hζ.mul hprod).congr
  filter_upwards [isOpen_futureCone.mem_nhds hP] with Q hQ
  unfold ordinaryWindow
  simp only [invariantMass_total_shellAt p hQ]
  symm
  change A.zeta (z Q / A.R (r+s)) *
    (∏ D ∈ internal (PairIndex r s), A.χ ((1 + Real.log (1 / z Q)) *
      |squareMass (signedLegs (shellAt p (invariantMass Q) Q)
        (shellAt q (invariantMass Q) Q)) D| /
      (invariantMass Q * invariantMass (total p)) ^ 2)) = _
  congr 1
  apply Finset.prod_congr rfl
  intro D _
  rw [squareMass_shellAt p q hQ, abs_mul, abs_of_nonneg (sq_nonneg (invariantMass Q))]
  dsimp only [w]
  field_simp [(invariantMass_pos_of_future Q hQ).ne', (invariantMass_pos_of_future _ hp).ne']

/-- At a fixed common rest shape, each exact ordinary coefficient depends continuously
on the full future total. The active total may differ from the full total. -/
theorem continuousAt_ordinaryBlock_shellAt (A : CollisionData) (c : Constants)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) {p : Shell r} {q : Shell s}
    (hp : total p ∈ futureCone) (he : total p = total q) {P : Four} (hP : P ∈ futureCone)
    (i : Spins r) (j : Spins s) :
    ContinuousAt (fun Q => ordinaryBlock A c (shellAt p (invariantMass Q) Q)
      (shellAt q (invariantMass Q) Q) i j) P := by
  by_cases hreg : (p,q) ∈ treeRegular r s
  · have htr : (shellAt p (invariantMass P) P, shellAt q (invariantMass P) P) ∈
        treeRegular r s := by
      rw [shellAt_eq_momentumMap p hP, shellAt_eq_momentumMap q hP]
      exact treeRegular_momentumMap_smul _ (invariantMass_pos_of_future P hP) hreg
    have ht := (smooth_treeEntry c i j _ htr.1.1 htr.2.1.1 htr.2.2).continuousAt
    have hq := (continuousAt_shellAt_invariantMass p hP).prodMk
      (continuousAt_shellAt_invariantMass q hP)
    unfold ordinaryBlock
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_ordinaryWindow_shellAt A c p q hp hP)).mul (ht.comp_of_eq hq rfl)).div_const _
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [isOpen_futureCone.mem_nhds hP] with Q hQ
    let p' := shellAt p (invariantMass Q) Q
    let q' := shellAt q (invariantMass Q) Q
    have hwin : ordinaryWindow A c p' q' = 0 := by
      by_contra hw
      obtain ⟨hlegs, hlegs'⟩ := ordinaryWindow_legs_ne_zero A c hr hs p' q' hw
      refine hreg ⟨⟨fun l => (shellAt_leg_ne_zero_iff p hQ l).mp (hlegs l),
        invariantMass_pos_of_future _ hp⟩, ⟨fun l => (shellAt_leg_ne_zero_iff q hQ l).mp (hlegs' l),
        invariantMass_pos_of_future _ (he ▸ hp)⟩, ?_⟩
      intro D hD hz
      have h := abs_pos.mp (ordinaryWindow_transfer_pos A c p' q' hw D hD).2.1
      apply h
      change squareMass (signedLegs (shellAt p (invariantMass Q) Q) (shellAt q (invariantMass Q) Q)) D = 0
      rw [squareMass_shellAt p q hQ, hz, mul_zero]
    change 0 = ordinaryBlock A c p' q' i j
    simp [ordinaryBlock, hwin]

end QG.Scalar.Scattering
