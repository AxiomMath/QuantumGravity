import QG.Scalar.Measurements.Laboratory.LabelSelector
import QG.Scalar.Measurements.Laboratory.LabelSection
import QG.Scalar.Measurements.Laboratory.LabelMeasurable
import QG.Scalar.Measurements.Laboratory.LabelMass

/-! Forty scalar labels on the ordinary Fock space. Reconstruct the
low Fock vector from the joint sector slices after the count cutoff. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open private QG.Scalar.Laboratory.splitHigh_pull from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem momentum_read (v : x.H.E)
    (hzero : ∀ m, j^2 < m → ∀ᵐ p : Forty ∂volume, splitHigh x j v p m =ᵐ[volume] 0) :
    ∃ u : Forty → x.H.E, Integrable u ∧ MemLp u 2 volume ∧
      ∀ m, ∀ᵐ p : Forty ∂volume, x.F.wave m (u p) =ᵐ[volume] splitHigh x j v p m := by
  have hTail : ∀ᵐ p : Forty ∂volume, ∀ m, j^2 < m → splitHigh x j v p m =ᵐ[volume] 0 := by
    apply ae_all_iff.mpr
    intro m
    by_cases hm : j^2 < m
    · exact (hzero m hm).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hm h).elim
  have hFull : ∀ᵐ p : Forty ∂volume,
      ∃ z, ∀ m, x.F.wave m z =ᵐ[volume] splitHigh x j v p m := by
    filter_upwards [hTail, ae_all_iff.mpr (splitHigh_valid x j v)] with p hp hf
    apply x.F.full _ hf
    refine summable_of_ne_finset_zero (s := Finset.range (j^2+1)) fun m hm => ?_
    simp only [Finset.mem_range, not_lt] at hm
    have hz := hp m (by omega)
    rw [Boson.sectorInner_congr hz hz]
    simp [sectorInner]
  let u (p : Forty) := if h : ∃ z, ∀ m, x.F.wave m z =ᵐ[volume] splitHigh x j v p m then
      h.choose else 0
  have hRead (m : ℕ) : ∀ᵐ p : Forty ∂volume, x.F.wave m (u p) =ᵐ[volume] splitHigh x j v p m := by
    filter_upwards [hFull] with p hp
    dsimp only [u]
    rw [dite_eq_left hp]
    exact hp.choose_spec m
  have hJoint := splitHigh_joint x j v
  have hMeas := splitHigh_measurable v u hRead hJoint
  obtain ⟨hInt,hLp⟩ := splitHigh_mass v u hRead hJoint hzero hMeas
  exact ⟨u,hInt,hLp,hRead⟩

/-- The exact selector, normalization and all sector reads precede the
choice of the finite-fibre projection and of any apparatus. -/
theorem exists_labels (x : Realized c) (j : ℕ) : Nonempty (Labels x j) := by
  obtain ⟨U,hU⟩ := exists_labelSelector x j
  have hZero (v : x.H.E) (m : ℕ) (hm : j^2 < m) :
      ∀ᵐ p : Forty ∂volume, splitHigh x j (U v) p m =ᵐ[volume] 0 := by
    filter_upwards [QG.Scalar.Laboratory.splitHigh_pull (hU (40+m) v)] with p hp
    filter_upwards [hp] with k hk
    funext a
    have h (i : Spins (40+m)) : ¬ multiplier c j (Fin.append p k) i := by
      rintro ⟨_,_,_,_,_,hCount,_⟩
      omega
    simp [splitHigh, hk, h]
  choose u hu using fun v => momentum_read (U v) (hZero v)
  exact ⟨⟨U,hU,u,hu⟩⟩

def ordinaryLabels (x : Realized c) (j : ℕ) : Labels x j :=
  Classical.choice (exists_labels x j)

end QG.Scalar.Measurements.Laboratory
