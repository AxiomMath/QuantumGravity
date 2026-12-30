import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInstalled

/-! Combine the fixed stored-index position graphs in the original full
multiplicity and angular coefficient space. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalStoredInteriorBlocks

open QG.Canonical.BodyPlacement (InteriorGraph Supported)
open StoredPartnerColumns (count count_cases)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open PhysicalFillingWindowTransfer (restore_supported)
open PhysicalFillingRestored (integrable_of_energy)
open PhysicalMaskedFillingCutGraph (length_pos)
open PhysicalHighBodyPositionGraph (test_zero test_of_graph graph_of_tests)
open private sum_supported fixed_off from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyInterior

variable {c : Constants} {x : Realized c} {d n : ℕ} {ι : Type} [Fintype ι]

/-- Pay the angular cardinality while keeping the full coherent unit ball.
Every fixed-index block occupies just its original total particle number. -/
theorem interior_of_blocks (v : Fin d → ι → x.H.E) (odd : ι → Bool)
    {E R shift ε δ : ℝ} (hε : 0 ≤ ε) (l : ℕ)
    (hSupport : ∀ j i, Supported x (v j i) (fun m k _ =>
      m = n+8+count (odd i) ∧ Body.energy c k ≤ E))
    (hBlock : ∀ i, InteriorGraph x (fun j => v j i) R shift ε 0)
    (hRate : (1+(n+15:ℕ):ℝ)^l * ((Fintype.card ι : ℝ)*ε) ≤ δ/2) :
    InteriorGraph x (fun k =>
      let j := (Fintype.equivFin (Fin d × ι)).symm k
      v j.1 j.2) R shift δ l := by
  intro X hX a ha
  let e := (Fintype.equivFin (Fin d × ι)).symm
  let co (j : Fin d) (i : ι) := a (e.symm (j,i))
  let u (i : ι) := ∑ j, co j i • v j i
  let g (i : ι) := restore x 0 X (u i)
  let S : Finset ℕ := {n+8+6,n+8+7}
  have hEq : (∑ k, a k • v (e k).1 (e k).2) = ∑ i, u i := by
    have h := e.sum_comp (fun ji => co ji.1 ji.2 • v ji.1 ji.2)
    simp only [co, Prod.mk.eta, Equiv.symm_apply_apply] at h
    rw [h, Fintype.sum_prod_type, Finset.sum_comm]
  have hCoTotal : (∑ i, ∑ j, ‖co j i‖^2) ≤ 1 := by
    have h := e.sum_comp (fun ji => ‖co ji.1 ji.2‖^2)
    simp only [co, Prod.mk.eta, Equiv.symm_apply_apply, Fintype.sum_prod_type] at h
    rw [Finset.sum_comm, ← h]
    exact ha
  have hCo (i : ι) : (∑ j, ‖co j i‖^2) ≤ 1 :=
    (Finset.single_le_sum (f := fun i => ∑ j, ‖co j i‖^2)
      (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg ‖co k j‖) (Finset.mem_univ i)).trans hCoTotal
  have hG (i : ι) : Supported x (g i) (fun m k _ =>
      m = n+8+count (odd i) ∧ Body.energy c k ≤ E) :=
    restore_supported x (sum_supported (co · i) (fun j => hSupport j i)) X
  have hTotal : Supported x (∑ i, g i) (fun m k _ => m ∈ S ∧ Body.energy c k ≤ E) := by
    have hEach (i : ι) : Supported x (g i) (fun m k _ => m ∈ S ∧ Body.energy c k ≤ E) := by
      intro m
      refine (hG i m).mono fun _ hk σ h => ⟨?_, (hk σ h).2⟩
      rw [(hk σ h).1]
      rcases count_cases (odd i) with h6 | h7
      · simp [S, h6]
      · simp [S, h7]
    simpa only [one_smul] using sum_supported (fun _ : ι => (1 : ℂ)) hEach
  have hTest (m : ℕ) (i : ι) : ‖test x (length_pos x) R m (g i)‖ ≤ ε := by
    by_cases hm : m = n+8+count (odd i)
    · subst m
      have hInt := integrable_of_energy x ((hG i (n+8+count (odd i))).mono fun _ hk σ h => (hk σ h).2)
      exact test_of_graph (by omega) R hε hInt
        (by simpa only [g, u, PhysicalFillingExterior.exteriorShell, Nat.mul_zero, pow_zero, one_mul]
          using hBlock i X hX (co · i) (hCo i))
    · rw [test_zero R (fixed_off (hG i) m hm), norm_zero]
      exact hε
  have hMass (m : ℕ) (hm : m ∈ S) :
      (1+(m:ℝ))^l * ‖test x (length_pos x) R m (∑ i, g i)‖ ≤ δ/2 := by
    have hm' : m ≤ n+15 := by simp [S] at hm; omega
    rw [map_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
    refine le_trans ?_ hRate
    have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hTest m i
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hSum
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show 1+m ≤ 1+(n+15) by omega)) l) hSum (by positivity) (by positivity)
  change ∃ z, _ ∧ _
  rw [hEq, map_sum]
  refine graph_of_tests S l hTotal ?_
  calc
    _ ≤ ∑ _m ∈ S, ENNReal.ofReal ((δ/2)^2) := by
      exact Finset.sum_le_sum fun m hm =>
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (hMass m hm) _)
    _ = ENNReal.ofReal (2*(δ/2)^2) := by
      have hcard : S.card = 2 := by simp [S]
      simp only [Finset.sum_const, hcard, two_nsmul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), two_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg δ])

end QG.Scalar.Microscopic.PhysicalStoredInteriorBlocks
