import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A single smooth cutoff for every field on the compact wave cone. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Extend all smooth fields in the open patch by the same cutoff, which is
locally one at each point of the closed wave cone. -/
theorem stationWavePatch {b l : ℝ} {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω)
    (hs : ∀ p : ℝ × ℝ, l ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → p ∈ Ω) :
    ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ p : ℝ × ℝ, l ≤ p.1 → p.1+p.2 ≤ b → 0 ≤ p.2 → χ =ᶠ[𝓝 p] (fun _ => 1)) ∧
      ∀ q : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ q Ω →
        ContDiff ℝ ∞ (fun p => χ p * q p) ∧ HasCompactSupport (fun p => χ p * q p) := by
  let K : Set (ℝ × ℝ) := {p | l ≤ p.1 ∧ p.1+p.2 ≤ b ∧ 0 ≤ p.2}
  have hClosed : IsClosed K := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
      (isClosed_le continuous_const continuous_snd))
  have hCompact : IsCompact K := by
    apply (isCompact_Icc (a := l) (b := b) |>.prod
      (isCompact_Icc (a := (0:ℝ)) (b := b-l))).of_isClosed_subset hClosed
    intro p hp
    obtain ⟨hl,hb,hx⟩ := hp
    exact ⟨⟨hl,le_trans (le_add_of_nonneg_right hx) hb⟩,⟨hx,by linarith⟩⟩
  have hIn : K ⊆ Ω := fun p hp => hs p hp.1 hp.2.1 hp.2.2
  obtain ⟨L,hL,hKL,hLΩ⟩ := exists_compact_between hCompact ho hIn
  obtain ⟨L',hL',hLL',hL'Ω⟩ := exists_compact_between hL ho hLΩ
  obtain ⟨χ,hχ,_,hSupp,hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hL.isClosed hLL'
  have hSub : tsupport χ ⊆ L' := by
    change closure (Function.support χ) ⊆ L'
    rw [hSupp]
    exact closure_minimal interior_subset hL'.isClosed
  have hχCompact : HasCompactSupport χ := hL'.of_isClosed_subset (isClosed_tsupport χ) hSub
  have hχΩ : tsupport χ ⊆ Ω := hSub.trans hL'Ω
  refine ⟨χ,hχ,hχCompact,hχΩ,?_,?_⟩
  · intro p hl hb hx
    exact (isOpen_interior.eventually_mem (hKL ⟨hl,hb,hx⟩)).mono fun r hr =>
      (hOne r).mp (interior_subset hr)
  · intro q hq
    refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_,hχCompact.mul_right⟩
    by_cases hp : p ∈ Ω
    · exact hχ.contDiffAt.mul (hq.contDiffAt (ho.mem_nhds hp))
    · have hχZero : χ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hχΩ h))
      have hZero : (fun r => χ r * q r) =ᶠ[𝓝 p] (fun _ => 0) := hχZero.mono fun r hr => by
        change χ r = 0 at hr
        simp [hr]
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq hZero

end QG.Scalar.Measurements.Stations
