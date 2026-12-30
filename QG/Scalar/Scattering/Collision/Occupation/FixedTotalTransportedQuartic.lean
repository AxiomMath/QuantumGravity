import QG.Scalar.Scattering.Collision.Occupation.FixedTotalPairInvariantAngle
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairContinuity
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalActiveSupport
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestWaveContinuity
import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen

/-! Continuity of the actual quartic entries on the common occupation fibre. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass Canonical.ActiveBands

open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private continuousAt_boost_fixed from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestWaveContinuity

private theorem treeRegular_momentumMap_smul {r s : ℕ} (L : Lorentz) {m : ℝ} (hm : 0 < m)
    {p : Shell r} {q : Shell s} (h : (p,q) ∈ treeRegular r s) :
    (momentumMap L ∘ (m • p), momentumMap L ∘ (m • q)) ∈ treeRegular r s := by
  have hmass {k : ℕ} {v : Shell k} (hv : massShell v) :
      massShell (momentumMap L ∘ (m • v)) := by
    refine ⟨?_, ?_⟩
    · intro l hz
      change momentumMap L (m • v l) = 0 at hz
      rw [← momentumMap_zero L] at hz
      exact (smul_ne_zero hm.ne' (hv.1 l)) (momentumMap_injective L hz)
    · rw [ordinary_total_momentumMap, total_smul _ hm.le, show
      invariantMass (L.L (m • total v)) = invariantMass (m • total v) from by
        unfold invariantMass
        rw [L.metric], invariantMass_smul _ hm.le]
      exact mul_pos hm hv.2
  refine ⟨hmass h.1, hmass h.2.1, fun D hD => ?_⟩
  rw [ordinary_signedLegs_momentumMap, squareMass_lorentz, signedLegs_smul _ hm.le, squareMass_smul]
  exact mul_ne_zero (pow_ne_zero _ hm.ne') (h.2.2 D hD)

private theorem treeRegular_of_offPairPoles {p q : Shell 2} (hP : total p ∈ futureCone)
    (hPQ : total p = total q) (hpole : OffPairPoles 2 2 p q) :
    (p,q) ∈ treeRegular 2 2 := by
  let P := total p
  let m := invariantMass P
  let L := pairBoost P hP
  obtain ⟨a, ha⟩ := pair_has_restAngle p hP
  obtain ⟨b, hb⟩ := pair_has_restAngle q (hPQ ▸ hP)
  have hb' : q = boostedRestPair P b := by simpa only [← hPQ] using hb
  have hd := hpole (fun _ => sc) (fun _ => sc)
  rw [ha, hb', pairDistance_boostedRestPair P hP a b] at hd
  have hab : 0 < pairFraction a b := pos_of_mul_pos_right hd (by norm_num)
  have h := treeRegular_momentumMap_smul L (by norm_num : (0 : ℝ) < 1)
    (opposite_regular m (invariantMass_pos_of_future P hP) a b hab)
  rw [ha, hb']
  change (momentumMap L ∘ opposite m a.val, momentumMap L ∘ opposite m b.val) ∈ treeRegular 2 2
  simpa only [one_smul] using h

private theorem continuousAt_shellAt_invariantMass {r : ℕ} (p : Shell r) {P : Four}
    (hP : P ∈ futureCone) : ContinuousAt (fun Q => shellAt p (invariantMass Q) Q) P := by
  have hm : Continuous invariantMass := by unfold invariantMass minkowski; fun_prop
  apply continuousAt_pi.mpr
  intro l
  simp only [shellAt, boostTo_smul, Prod.smul_snd]
  exact hm.continuousAt.smul (continuousAt_boost_fixed (nullVec (p l)) hP).snd

private theorem shellAt_eq_momentumMap {r : ℕ} (p : Shell r) {Q : Four} (hQ : Q ∈ futureCone) :
    shellAt p (invariantMass Q) Q = momentumMap (pairBoost Q hQ) ∘ (invariantMass Q • p) := by
  funext l
  have hm := (invariantMass_pos_of_future Q hQ).le
  change (boostTo Q (invariantMass Q • nullVec (p l))).2 =
    (boostTo Q (nullVec (invariantMass Q • p l))).2
  rw [show nullVec (invariantMass Q • p l) = invariantMass Q • nullVec (p l) from
    Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hm]) rfl]

/-- The common global dilation and boost preserves the active quartic angle
and gives continuity away from the two pair poles. The active total can differ
from the full total. -/
theorem continuousAt_trialPair_shellAt (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Ioi 0)) {p q : Shell 2} (hp : total p ∈ futureCone)
    (he : total p = total q) (hpole : OffPairPoles 2 2 p q)
    {P : Four} (hP : P ∈ futureCone) (i j : Spins 2) :
    ContinuousAt (fun Q => trialPrescribedBlock A c β 2 2
      (shellAt p (invariantMass Q) Q) (shellAt q (invariantMass Q) Q) i j) P := by
  refine continuousAt_trialPair_of_pairCos A c β hβ
    ((continuousAt_shellAt_invariantMass p hP).prodMk (continuousAt_shellAt_invariantMass q hP))
    ?_ i j (x := pairCos p q i j) ?_ ?_
  · rw [shellAt_eq_momentumMap p hP, shellAt_eq_momentumMap q hP]
    exact treeRegular_momentumMap_smul _ (invariantMass_pos_of_future P hP)
      (treeRegular_of_offPairPoles hp he hpole)
  · filter_upwards [isOpen_futureCone.mem_nhds hP] with Q hQ
    rw [shellAt_eq_momentumMap p hQ, shellAt_eq_momentumMap q hQ]
    exact pairCos_momentumMap_smul _ (invariantMass_pos_of_future Q hQ) p q hp he i j
  · have hd := hpole i j
    change 0 < 1 - pairCos p q i j ^ 2 at hd
    nlinarith only [hd]

/-- Continuity of all transported quartic spin entries for almost every
configuration in the exact conserving measure with shared spectators. -/
theorem ae_continuousAt_trialPair_spectator (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Ioi 0)) (n : ℕ) :
    ∀ᵐ z ∂fixedTotalSpectatorMeasure 0 0 n (1,0), ∀ P ∈ futureCone, ∀ i j : Spins 2,
      ContinuousAt (fun Q => trialPrescribedBlock A c β 2 2
        (shellAt (spectatorActiveShell 0 n z.1) (invariantMass Q) Q)
        (shellAt (spectatorActiveShell 0 n z.2) (invariantMass Q) Q) i j) P := by
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_future 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_active_total 0 0 n (1,0),
    ae_fixedTotalSpectatorMeasure_pair_offPoles n (1,0)] with z hp he hd
  exact fun P hP i j => continuousAt_trialPair_shellAt A c β hβ hp he hd (P := P) hP i j


end QG.Scalar.Scattering
