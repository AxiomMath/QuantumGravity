import QG.Scalar.Scattering.Delay.DelayPulseGraph
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
import QG.Cosmology.Canonical.ParticleLaw
import QG.Canonical.FactorBounds

/-! The physical pulse preserves every number projection and the shifted
energy graphs. The joint bounds compose in the order of the radial factors. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.DS

variable {H : Hilbert} {h : ℝ} {F : Fock H h} {U V : Unitary H H}

/-- Joint power bounds compose with the same intermediate order for the
number and energy graphs of the first map. -/
theorem jointPowers_trans (hU : jointPowers F U) (hV : jointPowers F V) :
    jointPowers F (U.trans V) := by
  intro p hp
  obtain ⟨q, C, hq, hC, hV'⟩ := hV p hp
  obtain ⟨r, D, hr, hD, hU'⟩ := hU q hq
  refine ⟨r, C * D, hr, mul_pos hC hD, fun v n e hn he => ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hU' v n e hn he
  obtain ⟨a', b', ha', hb', hab'⟩ := hV' (U v) a b ha hb
  exact ⟨a', b', ha', hb', hab'.trans
    ((mul_le_mul_of_nonneg_left hab hC.le).trans_eq (mul_assoc _ _ _).symm)⟩

/-- The four graph controls of the particle law compose, with the factors
reversed for the inverse. -/
theorem graphs_trans
    (hU : GraphControl F.energy U ∧ GraphControl F.energy U.symm ∧
      jointPowers F U ∧ jointPowers F U.symm)
    (hV : GraphControl F.energy V ∧ GraphControl F.energy V.symm ∧
      jointPowers F V ∧ jointPowers F V.symm) :
    GraphControl F.energy (U.trans V) ∧ GraphControl F.energy (U.trans V).symm ∧
      jointPowers F (U.trans V) ∧ jointPowers F (U.trans V).symm :=
  ⟨Canonical.graphControl_trans hU.1 hV.1, Canonical.graphControl_trans hV.2.1 hU.2.1,
    jointPowers_trans hU.2.2.1 hV.2.2.1, jointPowers_trans hV.2.2.2 hU.2.2.2⟩

end QG.Scalar.Scattering

namespace QG.Scalar.Scattering

open ScalarModel QG.Spectral Canonical.RadialDelay Canonical.LogMass

open private Piece P correction correction_support correction_summable
  from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private delayPulsePiece delayPulsePiece_unitary delayPulsePiece_support
  from QG.Scalar.Scattering.Delay.DelayPulseAssembly
open private activeMeshGenerator activeMeshGenerator_skew activeMeshGenerator_support
  from QG.Scalar.Scattering.Delay.DelayPhysicalPulse
open private delayPhysicalPulse_graphBound from QG.Scalar.Scattering.Delay.DelayPulseGraph
open private ratioBound ratioBound_nonneg from QG.Scalar.Scattering.Delay.DelayMeshGraph

variable {c : Constants} {x : Realized c} {M : UpperMesh}

private theorem delayPiece_number_left (d : Design c M) (i : Piece)
    {s : Set ℝ} (hs : MeasurableSet s) :
    x.F.number.P s * P d i = if (i.1 : ℝ) ∈ s then P d i else 0 := by
  let N := x.F.number
  let Q := N.P ({(i.1 : ℝ)} : Set ℝ)
  have hQ : Q * P d i = P d i := by
    apply ContinuousLinearMap.ext
    intro v
    exact delayPna_numberProjection x d i.1 i.2 v
  have hprod : N.P s * Q = if (i.1 : ℝ) ∈ s then Q else 0 := by
    change N.P s * N.P ({(i.1 : ℝ)} : Set ℝ) = _
    rw [← N.inter _ _ hs (measurableSet_singleton _)]
    by_cases hi : (i.1 : ℝ) ∈ s
    · rw [inter_singleton_of_mem hi, ite_eq_left hi]
    · rw [inter_singleton_eq_empty.mpr hi, jointEvent_empty, ite_eq_right hi]
  calc
    _ = (N.P s * Q) * P d i := by rw [mul_assoc, hQ]
    _ = _ := by rw [hprod]; split_ifs <;> simp only [hQ, zero_mul]

private theorem delayCorrection_number_commute (d : Design c M) (U : Piece → Op x.H)
    (hP : ∀ i, P (x := x) d i * U i = U i * P d i ∧ (1 - P d i) * U i = 1 - P d i)
    (i : Piece) {s : Set ℝ} (hs : MeasurableSet s) :
    Commute (correction U i) (x.F.number.P s) := by
  let Q := x.F.number.P s
  have hl : Q * P d i = if (i.1 : ℝ) ∈ s then P d i else 0 := delayPiece_number_left d i hs
  have hQstar : star Q = Q := (x.F.number.symm s hs).star_eq
  have hPstar : star (P (x := x) d i) = P d i := (delayPna_selfAdjoint x d i.1 i.2).star_eq
  have hr : P d i * Q = if (i.1 : ℝ) ∈ s then P d i else 0 := by
    calc
      P d i * Q = star (Q * P d i) := by rw [star_mul, hPstar, hQstar]
      _ = _ := by rw [hl]; split_ifs <;> simp only [hPstar, star_zero]
  have h := correction_support d U hP i
  calc
    correction U i * Q = correction U i * (P d i * Q) := by rw [← mul_assoc, h.2]
    _ = if (i.1 : ℝ) ∈ s then correction U i else 0 := by
      rw [hr]
      split_ifs <;> simp only [h.2, mul_zero]
    _ = Q * (P d i * correction U i) := by
      rw [← mul_assoc, hl]
      split_ifs <;> simp only [h.1, zero_mul]
    _ = Q * correction U i := by rw [h.1]

private theorem delayPhysicalPulse_numberTransport (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) :
    Transported x.F.number x.F.number (delayPhysicalPulse p A d ϑ) := by
  let X := activeMeshGenerator p A d ϑ
  let V := delayPulsePiece p A d ϑ X false
  let hV := delayPulsePiece_unitary p A d ϑ X (activeMeshGenerator_skew p A d ϑ) false
  let hP := delayPulsePiece_support p A d ϑ X (activeMeshGenerator_support p A d ϑ) false
  intro s hs v
  let Q := x.F.number.P s
  change delayMeshIsometry d V hV hP (Q v) = Q (delayMeshIsometry d V hV hP v)
  rw [delayMeshIsometry_apply, delayMeshIsometry_apply, map_add,
    Q.map_tsum (correction_summable d V hV hP v)]
  exact congrArg (Q v + ·) (tsum_congr fun i =>
    DFunLike.congr_fun (delayCorrection_number_commute d V hP i hs).eq v)

private theorem delayPhysicalPulse_energyBound (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (inverse : Bool) :
    let U := if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ
    ∀ q ≥ (0 : ℝ), ∃ C > 0, ∀ v w, Graph (x.F.energy.power q) v w →
      x.F.energy.graphBound q (U v) (C * ‖w‖) := by
  intro U q hq
  by_cases hq' : 0 < q
  · let C := (2 : ℝ)^q * (2 + ratioBound d q * (2 * ratioBound d (-q)))
    have hC : 0 < C := by
      dsimp only [C]
      positivity [ratioBound_nonneg d q, ratioBound_nonneg d (-q)]
    exact ⟨C, hC, fun _ _ hw => delayPhysicalPulse_graphBound p A d ϑ inverse q hq' hw⟩
  · have hzero : q = 0 := le_antisymm (le_of_not_gt hq') hq
    subst q
    refine ⟨1, zero_lt_one, fun v w hw => ⟨U v, (powerZero _ _ _).mpr rfl, ?_⟩⟩
    rw [U.norm_map, ← (powerZero _ _ _).mp hw, one_mul]

/-- Exact number transport and a bound at each fixed energy order give the
one-way controls required by the particle law at that same joint order. -/
theorem graphControl_jointPowers_of_numberTransport {H : Hilbert} {h : ℝ} {F : Fock H h}
    (U : Unitary H H) (hN : Transported F.number F.number U)
    (hE : ∀ q ≥ (0 : ℝ), ∃ C > 0, ∀ v w, Graph (F.energy.power q) v w →
      F.energy.graphBound q (U v) (C * ‖w‖)) :
    GraphControl F.energy U ∧ Canonical.DS.jointPowers F U := by
  constructor
  · intro p hp
    obtain ⟨C, hC, hU⟩ := hE p hp
    exact ⟨p, C, hp, hC, fun v => hU _ _ ⟨v.property, rfl⟩⟩
  · intro p hp
    obtain ⟨C, hC, hU⟩ := hE p hp
    refine ⟨p, 1 + C, hp, by positivity, fun v n e hn he => ?_⟩
    obtain ⟨w, hw, hwn⟩ := hU v e he
    refine ⟨U n, w, (transportPower hN p v n).mp hn, hw, ?_⟩
    rw [U.norm_map, add_mul, one_mul]
    exact (add_le_add_right hwn _).trans (add_le_add
      (le_add_of_nonneg_right (norm_nonneg e))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg n)) hC.le))

/-- The prescribed canonical pulse and its inverse have graph control and
joint power bounds with the same input and output order. -/
theorem delayCanonicalPulse_graphs (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) :
    GraphControl x.F.energy (delayCanonicalPulse p A d ϑ).apply ∧
      GraphControl x.F.energy (delayCanonicalPulse p A d ϑ).apply.symm ∧
      Canonical.DS.jointPowers x.F (delayCanonicalPulse p A d ϑ).apply ∧
      Canonical.DS.jointPowers x.F (delayCanonicalPulse p A d ϑ).apply.symm := by
  rw [delayCanonicalPulse_apply]
  have hn := delayPhysicalPulse_numberTransport p A d ϑ
  obtain ⟨he, hj⟩ := graphControl_jointPowers_of_numberTransport _ hn
    (delayPhysicalPulse_energyBound p A d ϑ false)
  obtain ⟨he', hj'⟩ := graphControl_jointPowers_of_numberTransport _ (transportSymm hn)
    (delayPhysicalPulse_energyBound p A d ϑ true)
  exact ⟨he, he', hj, hj'⟩

end QG.Scalar.Scattering
