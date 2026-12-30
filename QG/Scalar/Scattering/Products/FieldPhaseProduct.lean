import QG.Scalar.Scattering.Products.FieldGroupFlight
import QG.Scalar.Scattering.Products.FieldPhaseJoin
import QG.Scalar.Scattering.Products.FieldProduct

/-! A finite product of spatially dated non-vacuum columns has one
positive group per factor. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

private theorem fieldPhaseOn_vac {H : Hilbert} (S : Sectors H) (c : Constants)
    (P : (k : ℕ) → SignedPhasePartition k → Prop) (hEmpty : P 0 ∅) (k : ℕ) :
    FieldPhaseOn c (P k) (fun _ => S.wave k S.vac) := by
  classical
  cases k with
  | zero =>
    let f (p : SignedPhasePartition 0) : Sector 0 :=
      if p = ∅ then S.wave 0 S.vac else 0
    refine ⟨f, ?_, ?_, ?_⟩
    · intro p spin
      by_cases hp : p = ∅
      · simpa only [f, hp, ite_true] using (S.valid 0 S.vac).1 spin
      · simp [f, hp]
    · intro p hp
      have hne : p ≠ ∅ := fun he => hp (he.symm ▸ hEmpty)
      simp [f, hne]
    · intro t
      apply Eventually.of_forall
      intro q
      funext spin
      unfold signedPhaseSector
      rw [Finset.sum_eq_single ∅]
      · simp [f, signedPhaseFactor, signedPhaseEnergy, cis]
      · intro p _ hp
        simp [f, hp]
      · simp
  | succ k =>
    have hVac : orderedCount S 0 S.vac = S.vac := by
      rw [← orderedPower_zero S 0, orderedCount_power]
    refine (FieldPhaseOn.zero c (P (k+1))).congr fun _ => ?_
    change (0 : Sector (k+1)) =ᵐ[volume] S.wave (k+1) S.vac
    have hw := orderedCount_wave_other S (Nat.succ_ne_zero k) S.vac
    rw [hVac] at hw
    exact hw.symm

/-- The dated product inherits any support closed under relabeling and
appending one admitted occupation per selected factor. -/
theorem fieldProduct_phaseOn {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {r n : ℕ} {v : Fin n → x.H.E}
    (hv : ∀ i, v i ∈ orderedLow S r) (h0 : ∀ i, x.F.wave 0 (v i) =ᵐ[volume] 0)
    {P : ℕ → (k : ℕ) → SignedPhasePartition k → Prop} (hEmpty : P 0 0 ∅)
    (hAttach : ∀ g i j, 0 < j → j ≤ r → ∀ p,
      P g i p → P (g+1) (i+j) (signedPhaseAttachChanged p ∅ false j))
    (hRelabel : ∀ g k p σ, P g k p → P g k (signedPhaseRelabel σ p))
    (A : Finset (Fin n)) (k : ℕ) :
    FieldPhaseOn c (P A.card k)
      (fun t => x.F.wave k (fieldProduct S r (fun i => fieldFlight x t (v i)) A)) := by
  classical
  induction A using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.card_empty, fieldProduct_empty, hF]
    exact fieldPhaseOn_vac S c (P 0) hEmpty k
  | @insert i A hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    refine (fieldJoin_phaseOn S hF (r * A.card) r ih (h0 i)
      (hAttach A.card) (hRelabel (A.card+1)) k).congr fun t => ?_
    exact EventuallyEq.of_eq (congrArg (x.F.wave k)
      (fieldProduct_insert S r (fun j => fieldFlight_low S hF t (hv j)) hi).symm)

/-- Each occupation of the dated product has the positive phase count
given by the cardinality of the selected labels. -/
theorem fieldProduct_phase {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {r n : ℕ} {v : Fin n → x.H.E}
    (hv : ∀ i, v i ∈ orderedLow S r) (h0 : ∀ i, x.F.wave 0 (v i) =ᵐ[volume] 0)
    (A : Finset (Fin n)) (k : ℕ) :
    FieldPhase c A.card (fun t => x.F.wave k (fieldProduct S r (fun i => fieldFlight x t (v i)) A)) :=
  fieldProduct_phaseOn S hF hv h0 (P := fun g _ => FieldBlocks g) FieldBlocks.empty
    (fun _ _ _ hj _ _ hp => hp.append hj) (fun _ _ _ σ hp => hp.relabel σ) A k

end QG.Scalar.Scattering
