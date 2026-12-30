import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.SoftLimits.Packets.SharedLeg
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoost
import QG.Scalar.Scattering.SoftLimits.Packets.Hard

/-! Shared spectators on compact hard supports force a positive mass floor
when the active spatial totals agree and the active masses are comparable. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel

private theorem lateSharedMass_null_energy {m : ℕ} (k : Shell m)
    (hk : invariantMass (total k) = 0) : (total k).1 = ‖(total k).2‖ := by
  have htriangle : ‖(total k).2‖ ≤ (total k).1 := by
    simpa only [total, Prod.snd_sum, Prod.fst_sum, nullVec] using (norm_sum_le Finset.univ k)
  exact (le_of_not_gt fun ht => (invariantMass_pos_of_future _ ht).ne' hk).antisymm htriangle

private theorem lateSharedMass_append_parts {m n : ℕ} (u : Shell (m+n)) :
    Fin.append (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j)) = u := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- The floor is uniform over both permuted hard supports and all shared
spectator momenta, for a fixed mass comparison factor. -/
theorem late_shared_mass {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hn : 0 < n)
    {P : Set (Shell (r+n))} {Q : Set (Shell (s+n))} (h : Hard P Q) (C : ℝ) :
    ∃ δ > (0 : ℝ), ∀ (k : Shell r) (l : Shell s) (z : Shell n),
      Fin.append k z ∈ permutedShellSet P → Fin.append l z ∈ permutedShellSet Q →
      (total k).2 = (total l).2 →
      invariantMass (total k) ≤ C * invariantMass (total l) →
      invariantMass (total l) ≤ C * invariantMass (total k) →
      δ ≤ invariantMass (total k) ∧ δ ≤ invariantMass (total l) := by
  let X := Shell (r+n) × Shell (s+n)
  let left (x : X) : Shell r := fun i => x.1 (Fin.castAdd n i)
  let right (x : X) : Shell s := fun i => x.2 (Fin.castAdd n i)
  let specL (x : X) : Shell n := fun j => x.1 (Fin.natAdd r j)
  let specR (x : X) : Shell n := fun j => x.2 (Fin.natAdd s j)
  let mL (x : X) := invariantMass (total (left x))
  let mR (x : X) := invariantMass (total (right x))
  let T : Set X := {x | specL x = specR x ∧ (total (left x)).2 = (total (right x)).2 ∧
    mL x ≤ C * mR x ∧ mR x ≤ C * mL x}
  let S := (permutedShellSet P ×ˢ permutedShellSet Q) ∩ T
  have hleft : Continuous left :=
    continuous_pi fun i => (continuous_apply (Fin.castAdd n i)).comp continuous_fst
  have hright : Continuous right :=
    continuous_pi fun i => (continuous_apply (Fin.castAdd n i)).comp continuous_snd
  have hspecL : Continuous specL :=
    continuous_pi fun j => (continuous_apply (Fin.natAdd r j)).comp continuous_fst
  have hspecR : Continuous specR :=
    continuous_pi fun j => (continuous_apply (Fin.natAdd s j)).comp continuous_snd
  have htotal (m : ℕ) : Continuous (total (n := m)) := by
    unfold total nullVec
    fun_prop
  have hmass : Continuous invariantMass := by
    unfold invariantMass minkowski
    fun_prop
  have hmL := hmass.comp ((htotal r).comp hleft)
  have hmR := hmass.comp ((htotal s).comp hright)
  have hT : IsClosed T :=
    (isClosed_eq hspecL hspecR).inter
      ((isClosed_eq (continuous_snd.comp ((htotal r).comp hleft))
        (continuous_snd.comp ((htotal s).comp hright))).inter
          ((isClosed_le hmL (continuous_const.mul hmR)).inter
            (isClosed_le hmR (continuous_const.mul hmL))))
  obtain ⟨hP, hQ, _⟩ := hard_permutedShellSet h
  have hS : IsCompact S := (hP.prod hQ).inter_right hT
  have hpositive (x : X) (hx : x ∈ S) : 0 < min (mL x) (mR x) := by
    rcases hx with ⟨⟨hp, hq⟩, hspec, hspatial, hcompL, hcompR⟩
    have hp' : Fin.append (left x) (specL x) ∈ permutedShellSet P := by
      simpa only [left, specL, lateSharedMass_append_parts] using hp
    have hq' : Fin.append (right x) (specL x) ∈ permutedShellSet Q := by
      rw [hspec]
      simpa only [right, specR, lateSharedMass_append_parts] using hq
    have hnull (hL : mL x = 0) (hR : mR x = 0) : False := by
      have htime : (total (left x)).1 = (total (right x)).1 := by
        rw [lateSharedMass_null_energy (left x) hL, lateSharedMass_null_energy (right x) hR, hspatial]
      obtain ⟨σ, hσ⟩ := hp'
      obtain ⟨τ, hτ⟩ := hq'
      exact shared_spectator_excluded hr hs hn h (left x) (right x) (specL x)
        (Prod.ext htime hspatial) σ τ hσ hτ
    have hL : 0 ≤ mL x := Real.sqrt_nonneg _
    have hR : 0 ≤ mR x := Real.sqrt_nonneg _
    refine lt_min (lt_of_le_of_ne hL fun hzero => ?_) (lt_of_le_of_ne hR fun hzero => ?_)
    · exact hnull hzero.symm (le_antisymm (by simpa only [hzero.symm, mul_zero] using hcompR) hR)
    · exact hnull (le_antisymm (by simpa only [hzero.symm, mul_zero] using hcompL) hL) hzero.symm
  have hfloor : ∃ δ > (0 : ℝ), ∀ x ∈ S, δ ≤ min (mL x) (mR x) := by
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hne (hmL.min hmR).continuousOn
      exact ⟨min (mL x) (mR x), hpositive x hx, fun _ hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => (hne ⟨x, hx⟩).elim⟩
  obtain ⟨δ, hδ, hbound⟩ := hfloor
  refine ⟨δ, hδ, fun k l z hp hq hspatial hcompL hcompR => ?_⟩
  have hx : (Fin.append k z, Fin.append l z) ∈ S := by
    refine ⟨⟨hp, hq⟩, ?_⟩
    change specL _ = specR _ ∧ (total (left _)).2 = (total (right _)).2 ∧
      mL _ ≤ C * mR _ ∧ mR _ ≤ C * mL _
    simpa only [left, right, specL, specR, mL, mR, Fin.append_left, Fin.append_right, true_and]
      using And.intro hspatial (And.intro hcompL hcompR)
  exact le_min_iff.mp (by
    simpa only [mL, mR, left, right, Fin.append_left] using hbound _ hx)

private theorem lateSharedMass_smul_append {m n : ℕ} (a : ℝ) (k : Shell m) (z : Shell n) :
    a • Fin.append k z = Fin.append (a • k) (a • z) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.smul_apply, Fin.append_left]
  · simp only [Pi.smul_apply, Fin.append_right]

/-- A single undilated floor gives the scaled floor at every positive dilation. -/
theorem late_shared_mass_dilate {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (hn : 0 < n)
    {P : Set (Shell (r+n))} {Q : Set (Shell (s+n))} (h : Hard P Q) (C : ℝ) :
    ∃ δ > (0 : ℝ), ∀ (a : ℝ), 0 < a → ∀ (k : Shell r) (l : Shell s) (z : Shell n),
      Fin.append k z ∈ (fun p => a • p) '' permutedShellSet P →
      Fin.append l z ∈ (fun q => a • q) '' permutedShellSet Q →
      (total k).2 = (total l).2 →
      invariantMass (total k) ≤ C * invariantMass (total l) →
      invariantMass (total l) ≤ C * invariantMass (total k) →
      a * δ ≤ invariantMass (total k) ∧ a * δ ≤ invariantMass (total l) := by
  obtain ⟨δ, hδ, hfloor⟩ := late_shared_mass hr hs hn h C
  refine ⟨δ, hδ, ?_⟩
  intro a ha k l z hp hq hspatial hcompL hcompR
  have hainv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hmem {m : ℕ} {S : Set (Shell m)} {u : Shell m}
      (hu : u ∈ (fun p => a • p) '' S) : a⁻¹ • u ∈ S := by
    rcases hu with ⟨p, hp, rfl⟩
    simpa only [inv_smul_smul₀ ha.ne'] using hp
  have hmass {m : ℕ} (u : Shell m) :
      invariantMass (total (a⁻¹ • u)) = a⁻¹ * invariantMass (total u) := by
    rw [total_smul _ hainv, invariantMass_smul _ hainv]
  have hcompare {m m' : ℕ} {p : Shell m} {q : Shell m'}
      (h : invariantMass (total p) ≤ C * invariantMass (total q)) :
      invariantMass (total (a⁻¹ • p)) ≤ C * invariantMass (total (a⁻¹ • q)) := by
    simpa only [hmass, mul_left_comm C a⁻¹] using mul_le_mul_of_nonneg_left h hainv
  obtain ⟨hL, hR⟩ := hfloor (a⁻¹ • k) (a⁻¹ • l) (a⁻¹ • z)
    (lateSharedMass_smul_append a⁻¹ k z ▸ hmem hp)
    (lateSharedMass_smul_append a⁻¹ l z ▸ hmem hq)
    (by simp only [total_smul _ hainv, Prod.smul_snd, hspatial])
    (hcompare hcompL) (hcompare hcompR)
  rw [hmass, ← div_eq_inv_mul, le_div_iff₀ ha] at hL hR
  simpa only [mul_comm δ a] using And.intro hL hR

end QG.Scalar.Scattering
