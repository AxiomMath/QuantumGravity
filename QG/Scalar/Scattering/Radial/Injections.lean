import QG.Canonical.Scattering
import QG.Boson.Sectors

/-! Symmetric packet sections and their single-occupation embeddings. -/

noncomputable section
open Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem ordered_symmetrize {n : ℕ} {u : Sector n} (hu : Ordered u) :
    SymmetricSector (symmetrize u) := by
  classical
  refine ⟨fun i => ?_, fun σ => ?_, ?_⟩
  · have hsum : MemLp (fun k => ∑ σ : Equiv.Perm (Fin n), u (k ∘ σ) (i ∘ σ)) 2 volume :=
      memLp_finsetSum Finset.univ fun σ _ =>
        (hu.1 (i ∘ σ)).comp_measurePreserving (Boson.shell_perm_preserving σ)
    simpa only [symmetrize, div_eq_mul_inv] using hsum.mul_const (↑n.factorial : ℂ)⁻¹
  · apply Eventually.of_forall
    intro k i
    unfold symmetrize
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ : Equiv.Perm (Fin n) => u (k ∘ τ) (i ∘ τ))
  · have hscreen : ∀ᵐ k ∂volume, ∀ σ : Equiv.Perm (Fin n), ∀ i j,
        Screen (k j) (fun a => u (k ∘ σ) (Function.update i j a ∘ σ)) := by
      apply ae_all_iff.mpr
      intro σ
      filter_upwards [(Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hu.2] with k hk i j
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, Function.update_comp_equiv] using
        hk (i ∘ σ) (σ.symm j)
    filter_upwards [hscreen] with k hk i j
    let f : Equiv.Perm (Fin n) → Fibre :=
      fun σ a => u (k ∘ σ) (Function.update i j a ∘ σ)
    have hsum : Screen (k j) (∑ σ, f σ) :=
      Finset.sum_induction f (Screen (k j)) (fun _ _ => Boson.screen_add)
        (Boson.screen_zero _) (fun σ _ => hk σ i j)
    have hscaled := Boson.screen_smul (↑n.factorial : ℂ)⁻¹ hsum
    change Screen (k j) (fun a => (↑n.factorial : ℂ)⁻¹ • (∑ σ, f σ) a) at hscaled
    simpa only [Finset.sum_apply, smul_eq_mul, ← div_eq_inv_mul, f, symmetrize] using hscaled

private def singleOccupation {n : ℕ} (f : Sector n) (m : ℕ) : Sector m :=
  if h : n = m then h ▸ f else 0

private theorem symmetricSector_zero (n : ℕ) : SymmetricSector (0 : Sector n) :=
  ⟨fun _ => MemLp.zero', fun _ => Eventually.of_forall fun _ _ => rfl,
    Eventually.of_forall fun k _ j => Boson.screen_zero (k j)⟩

private theorem exists_singleOccupation {c : Constants} (x : Realized c) {n : ℕ} {f : Sector n}
    (hf : SymmetricSector f) :
    ∃ v : x.H.E, (x.F.wave n v =ᵐ[volume] f) ∧
      ∀ m, n ≠ m → x.F.wave m v =ᵐ[volume] 0 := by
  have hvalid (m : ℕ) : SymmetricSector (singleOccupation f m) := by
    by_cases h : n = m
    · subst m
      simpa [singleOccupation] using hf
    · simpa only [singleOccupation, dite_eq_right h] using symmetricSector_zero m
  have hsum : Summable (fun m => (sectorInner (singleOccupation f m) (singleOccupation f m)).re) := by
    apply summable_of_ne_finset_zero (s := {n})
    intro m hm
    have h : n ≠ m := by simpa [ne_comm] using hm
    simp [singleOccupation, h, sectorInner]
  obtain ⟨v, hv⟩ := x.F.full (singleOccupation f) hvalid hsum
  refine ⟨v, ?_, fun m h => ?_⟩
  · simpa [singleOccupation] using hv n
  · simpa only [singleOccupation, dite_eq_right h] using hv m

/-- The packet embedding on the given Fock representation with the supplied coarea measures. -/
def packetsOfConservation {c : Constants} (x : Realized c)
    (μ : ∀ r s, Measure (Shell r × Shell s))
    (hμ : ∀ r s, 2 ≤ r → 2 ≤ s → Conservation (μ r s)) : Packets x := by
  classical
  refine
    { inject := fun n u =>
        if h : Ordered (cartesian c u) then (exists_singleOccupation x (ordered_symmetrize h)).choose
        else 0
      same := ?_
      others := ?_
      measure := μ
      coarea := hμ }
  · intro n u h
    rw [dite_eq_left h]
    exact (exists_singleOccupation x (ordered_symmetrize h)).choose_spec.1
  · intro n u h m hm
    rw [dite_eq_left h]
    exact (exists_singleOccupation x (ordered_symmetrize h)).choose_spec.2 m hm


end QG.Scalar.Scattering
