import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedPhaseSector
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianPhase

/-! The split-pair Fourier phase on the exact changed-leg Cartesian chart. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellFrame
open private spectatorPhaseGroupEmbedding disjoint_spectator_changed from
  QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedPhaseSector
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre

private def splitPairGroup {s : ℕ} (g : Finset (Fin s)) (negative : Bool) (i : Fin 2) :
    Finset (Fin (s+2)) × Bool :=
  (insert (Fin.natAddEmb s i) (g.map (Fin.castAddEmb 2)), negative)

private theorem splitPairGroup_not_mem_spectators {s : ℕ} (p : SignedPhasePartition s)
    (g : Finset (Fin s)) (negative : Bool) (i : Fin 2) :
    splitPairGroup g negative i ∉ p.map (spectatorPhaseGroupEmbedding s 2) := by
  intro h
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
  have hi : Fin.natAddEmb s i ∈ Finset.univ.map (Fin.natAddEmb s) :=
    Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hm : Fin.natAddEmb s i ∈ (splitPairGroup g negative i).1 := Finset.mem_insert_self ..
  rw [← ha] at hm
  exact (Finset.disjoint_left.mp (disjoint_spectator_changed a.1)) hm hi

private theorem splitPairGroup_ne {s : ℕ} (g₁ g₂ : Finset (Fin s)) (ε η : Bool) :
    splitPairGroup g₁ ε 0 ≠ splitPairGroup g₂ η 1 := by
  intro h
  have hm : Fin.natAddEmb s (0 : Fin 2) ∈ (splitPairGroup g₁ ε 0).1 := Finset.mem_insert_self ..
  rw [h] at hm
  rcases Finset.mem_insert.mp hm with hr | hi
  · exact (by decide : (0 : Fin 2) ≠ 1) ((Fin.natAddEmb s).injective hr)
  · exact (Finset.disjoint_left.mp (disjoint_spectator_changed g₂)) hi
      (Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩)

/-- Give each of the last two legs its own signed group and keep the other
groups of frozen labels. Relabelling puts any selected pair in these slots. -/
def signedPhaseAttachSplitPair {s : ℕ} (p : SignedPhasePartition s) (g₁ g₂ : Finset (Fin s))
    (ε η : Bool) : SignedPhasePartition (s+2) :=
  insert (splitPairGroup g₁ ε 0)
    (insert (splitPairGroup g₂ η 1) (p.map (spectatorPhaseGroupEmbedding s 2)))

private theorem splitPairGroup_norm {s : ℕ} (c : Constants) (g : Finset (Fin s))
    (negative : Bool) (i : Fin 2) (v : Shell s) (k : Shell 2) :
    ‖∑ l ∈ (splitPairGroup g negative i).1, c.hbar • Fin.append v k l‖ =
      c.hbar * ‖k i + ∑ l ∈ g, v l‖ := by
  have hn : Fin.natAddEmb s i ∉ g.map (Fin.castAddEmb 2) := by
    intro h
    exact (Finset.disjoint_left.mp (disjoint_spectator_changed g)) h
      (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  change ‖∑ l ∈ insert (Fin.natAddEmb s i) (g.map (Fin.castAddEmb 2)),
    c.hbar • Fin.append v k l‖ = _
  rw [Finset.sum_insert hn, Finset.sum_map]
  simp only [Fin.castAddEmb_apply, Fin.append_left,
    show Fin.natAddEmb s i = Fin.natAdd s i by rfl, Fin.append_right,
    ← Finset.smul_sum, ← smul_add, norm_smul, Real.norm_of_nonneg c.quantum.le]

private theorem signedPhaseFactor_splitPair (c : Constants) {s : ℕ}
    (p : SignedPhasePartition s) (g₁ g₂ : Finset (Fin s)) (ε η : Bool)
    (t : ℝ) (v : Shell s) (P q : Space3) :
    signedPhaseFactor c (signedPhaseAttachSplitPair p g₁ g₂ ε η) t (Fin.append v ![q,P-q]) =
      cis (-(t * (signedPhaseEnergy c p v / c.hbar +
        splitPairEnergy ε η (∑ l ∈ g₁, v l) (P + ∑ l ∈ g₂, v l) q))) := by
  have h₁ : splitPairGroup g₁ ε 0 ∉ insert (splitPairGroup g₂ η 1)
      (p.map (spectatorPhaseGroupEmbedding s 2)) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨splitPairGroup_ne g₁ g₂ ε η, splitPairGroup_not_mem_spectators p g₁ ε 0⟩
  unfold signedPhaseFactor signedPhaseAttachSplitPair signedPhaseEnergy
  rw [Finset.sum_insert h₁, Finset.sum_insert (splitPairGroup_not_mem_spectators p g₂ η 1),
    Finset.sum_map, splitPairGroup_norm, splitPairGroup_norm]
  have hg : (∑ x ∈ p, (if (spectatorPhaseGroupEmbedding s 2 x).2 then (-1 : ℝ) else 1) *
      ‖∑ i ∈ (spectatorPhaseGroupEmbedding s 2 x).1, c.hbar • Fin.append v ![q,P-q] i‖) =
      signedPhaseEnergy c p v := by
    refine Finset.sum_congr rfl fun x _ => ?_
    change (if x.2 then (-1 : ℝ) else 1) *
      ‖∑ i ∈ x.1.map (Fin.castAddEmb 2), c.hbar • Fin.append v ![q,P-q] i‖ = _
    rw [Finset.sum_map]
    simp only [Fin.castAddEmb_apply, Fin.append_left]
  rw [hg]
  change cis (-(t / c.hbar) *
    ((if ε then (-1 : ℝ) else 1) * (c.hbar * ‖q + ∑ l ∈ g₁, v l‖) +
      ((if η then (-1 : ℝ) else 1) * (c.hbar * ‖P-q + ∑ l ∈ g₂, v l‖) +
        signedPhaseEnergy c p v))) =
    cis (-(t * (signedPhaseEnergy c p v / c.hbar +
      splitPairEnergy ε η (∑ l ∈ g₁, v l) (P + ∑ l ∈ g₂, v l) q)))
  rw [show P-q + ∑ l ∈ g₂, v l = P + (∑ l ∈ g₂, v l) - q by abel]
  congr 1
  unfold splitPairEnergy
  field_simp [c.quantum.ne']
  ring

/-- The two-group phase is exactly the input to the compact split-pair test
after imposing the same physical spatial-total constraint as the Wick row. -/
theorem signedPhaseFactor_cartesianSplitPair (c : Constants) {s : ℕ}
    (p : SignedPhasePartition s) (g₁ g₂ : Finset (Fin s)) (ε η : Bool)
    (t : ℝ) (v : Shell s) (P q : Space3) :
    signedPhaseFactor c (signedPhaseAttachSplitPair p g₁ g₂ ε η) t (atSpatial c P (Fin.snoc v q)) =
      cis (-(t * (signedPhaseEnergy c p v / c.hbar +
        splitPairEnergy ε η (∑ l ∈ g₁, v l) (trialPairTotal c P v + ∑ l ∈ g₂, v l) q))) := by
  have hvec : atSpatial c P (Fin.snoc v q) = Fin.append v ![q,trialPairTotal c P v-q] := by
    rw [atSpatial_eq_snoc, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, trialPairTotal, sub_add_eq_sub_sub]
    rw [show (![q, c.hbar⁻¹ • P - (∑ x, v x) - q] : Shell 2) =
      Fin.snoc ![q] (c.hbar⁻¹ • P - (∑ x, v x) - q) by
      funext i; fin_cases i <;> rfl, Fin.append_snoc, Fin.append_right_eq_snoc]
    rfl
  rw [hvec, signedPhaseFactor_splitPair]

end QG.Scalar.Scattering
