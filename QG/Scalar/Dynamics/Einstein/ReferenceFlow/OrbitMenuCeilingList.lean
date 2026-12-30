import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitMenuCeiling

/-! A single laboratory menu for all incident banks at one ceiling.
Only dyads with frequency at most the ceiling can occur. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering QG.Scalar.Laboratory Radiation Geometry.Dirichlet
open Canonical.CellRegion (scale)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

private abbrev E := ↥freeSpace

/-- For each laboratory ceiling N, take the finite union over subsets
of the allowed dyads. Only the interaction at N needs uniform jets.
The incident bank can come from a different physical scale. -/
theorem orbit_menu_ceiling_list (c : Constants) {r D : ℝ}
    (hr : 0 < r) (hUnit : r ≤ 1) (hD : 0 ≤ D) (hSmall : D*r ≤ 1/2)
    (F : ∀ {N : ℝ}, 0 < N → Finset ℕ → E → ℝ) :
    ∃ G : ℕ → Set RealFrameAmbient → Set RealFrameAmbient,
      (∀ n H, TotallyBounded H → TotallyBounded (G n H)) ∧
      ∀ (N : ℕ) (hN : 1 ≤ (N:ℝ)) (B : Finset ℕ),
        (∀ i ∈ B, scale i ≤ (N:ℝ)) →
      let g := F (zero_lt_one.trans_le hN) B
      OrbitTrackingJets r D g → ∀ H, ∀ p : OrbitMenuArc c r N g H,
        broadLabRead p.L (toAmp c (p.y p.s)) ∈ G N H := by
  classical
  let K (N : ℕ) (H : Set RealFrameAmbient) (B : Finset ℕ) : Set RealFrameAmbient :=
    if hN : 1 ≤ (N:ℝ) then
      let g := F (zero_lt_one.trans_le hN) B
      if OrbitTrackingJets r D g then
        range fun p : OrbitMenuArc c r N g H => broadLabRead p.L (toAmp c (p.y p.s))
      else ∅
    else ∅
  let G (N : ℕ) (H : Set RealFrameAmbient) :=
    ⋃ B ∈ ((Finset.range (N+1)).powerset : Finset (Finset ℕ)), K N H B
  refine ⟨G,?_,?_⟩
  · intro N H hH
    apply (totallyBounded_biUnion (Finset.finite_toSet _)).mpr
    intro B _
    dsimp only [K]
    split
    · rename_i hN
      split
      · exact orbit_menu_ceiling hr hUnit hD hSmall hN (by assumption) hH
      · exact totallyBounded_empty
    · exact totallyBounded_empty
  intro N hN B hScale g jets H p
  have hB : B ∈ (Finset.range (N+1)).powerset := by
    refine Finset.mem_powerset.mpr fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    have hpow : (i:ℝ) ≤ scale i := by
      unfold scale
      exact_mod_cast (show i < 2^i from Nat.lt_two_pow_self).le
    exact_mod_cast hpow.trans (hScale i hi)
  refine mem_iUnion₂.mpr ⟨B,hB,?_⟩
  dsimp only [K]
  rw [dite_eq_left hN,ite_eq_left jets]
  exact mem_range_self p

end QG.Scalar.Dynamics.Einstein
