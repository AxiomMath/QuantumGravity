import QG.Scalar.Scattering.Shifts.SoftShiftRegion

/-! A neighbourhood of the hard legs and their spatial total.
Additional soft legs are absorbed by the zero in softLegs. -/

noncomputable section
open Set Metric TopologicalSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {m : ℕ} {P : Set (Shell 2)} {δ η : ℝ}

def softMarkNear (P : Set (Shell 2)) (δ : ℝ) (q : Shell m) : Prop :=
  ∃ p ∈ P, dist (total q).2 (total p).2 < δ ∧ dist (softLegs q) (softLegs p) < δ

theorem softMarkNear.mono {q : Shell m} (h : softMarkNear P δ q) (hle : δ ≤ η) :
    softMarkNear P η q := by
  obtain ⟨p,hp,h₁,h₂⟩ := h
  exact ⟨p,hp,h₁.trans_le hle,h₂.trans_le hle⟩

theorem softMarkNear_perm (σ : Equiv.Perm (Fin m)) (q : Shell m) :
    softMarkNear P δ (q ∘ σ) ↔ softMarkNear P δ q := by
  simp only [softMarkNear,total_perm,softLegs_perm]

theorem isOpen_softMarkNear : IsOpen {q : Shell m | softMarkNear P δ q} := by
  let tag (q : Shell m) := ((total q).2,softLegs q)
  have hc : Continuous tag := by
    refine Continuous.prodMk ?_ softLegs_continuous
    unfold total nullVec
    fun_prop
  have he : {q : Shell m | softMarkNear P δ q} =
      tag ⁻¹' thickening δ ((fun p => ((total p).2,softLegs p)) '' P) := by
    ext q
    simp only [mem_ofPred_eq,mem_preimage,mem_thickening_iff,mem_image,tag,
      Prod.dist_eq,softMarkNear,exists_exists_and_eq_and,max_lt_iff]
  rw [he]
  exact isOpen_thickening.preimage hc

end QG.Scalar.Scattering
