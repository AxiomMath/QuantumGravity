import QG.Scalar.Scattering.Trees.Vertices.FastFiveCut
import QG.Scalar.Scattering.Radial.FastRadialSupport
import QG.Scalar.Scattering.SoftLimits.Marks.FastBalancedEntry

/-! A single column with bounded invariant mass cuts both sides of the
conserving integral. The other column may have passed through the full
principal value in the log mass. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical.ActiveBands Canonical.RadialForms

variable {c : Constants} {x : Realized c} (p : Packets x) {δ E : ℝ}

def FastMassBound {n : ℕ} (E : ℝ) (u : Sector n) : Prop :=
  ∀ k i, u k i ≠ 0 → invariantMass (total k) ≤ E

theorem FastMassBound.labTimed {n : ℕ} {u : Sector n}
    (h : FastMassBound E u) (t : ℝ) : FastMassBound E (labTimedSector t u) :=
  fun k i hne => h k i (fun hz => hne (by simp only [labTimedSector, hz, mul_zero]))

private theorem fastFive_congr {u : Sector 2} {v : Sector 3}
    (hu : Canonical.ScalarPair u) (hv : FastTensorTriple δ v)
    (hm : FastMassBound E u ∨ FastMassBound E v)
    (K L : KernelRS 2 3) (h : ∀ k l, invariantMass (total k) ∈ Ioc 0 E →
      (∀ a, δ ≤ markedRho k l a) → ∀ i j, allScalar i → (∀ a, j a ≠ sc) →
      K k l i j = L k l i j) :
    contraction K u v =ᵐ[p.measure 2 3] contraction L u v := by
  filter_upwards [(p.coarea 2 3 le_rfl (by decide)).1] with z hz
  unfold contraction
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : u z.1 i = 0
  · simp only [hi, mul_zero]
  by_cases hj : v z.2 j = 0
  · simp only [hj, map_zero, zero_mul]
  have hE : invariantMass (total z.1) ≤ E := by
    rcases hm with h₁ | h₂
    · exact h₁ z.1 i hi
    · rw [hz.2.2]
      exact h₂ z.2 j hj
  obtain ⟨ht, hf⟩ := hv z.2 j hj
  have hρ (a : Fin 3) : δ ≤ markedRho z.1 z.2 a := by
    rw [markedRho, hz.2.2]
    exact hf a
  rw [h _ _ ⟨hz.1.2,hE⟩ hρ i j (by_contra fun hn => hi (hu z.1 i hn)) ht]

/-- The mass-compensated Schur price on the actual conserving law. -/
theorem exists_fastFive_entry_price (hδ : 0 < δ) (hd : δ ≤ 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : CollisionData) (E : ℝ), 0 ≤ E →
      ∀ (u : Sector 2) (v : Sector 3), Canonical.ScalarPair u → FastTensorTriple δ v →
      (FastMassBound E u ∨ FastMassBound E v) →
      (∀ i, MemLp (fun k => cartesian c u k i) 2 volume) →
      (∀ i, MemLp (fun k => cartesian c v k i) 2 volume) →
      readable p (ordinaryBlock A c) u v ∧ ‖entry p (ordinaryBlock A c) u v‖ ≤
        C * E^3 * normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨C,hC,hprice⟩ := exists_balanced_entry_price p 0 1
  obtain ⟨K,hK,hbound⟩ := exists_fastFiveCut_bound c hδ hd
  refine ⟨C * K, mul_nonneg hC hK, fun A E hE u v hu hv hm hL hR => ?_⟩
  have he := fastFive_congr p hu hv hm (ordinaryBlock A c) (fastFiveCut A c δ E)
    (fun k l hk hl i j hi hj => (ite_eq_left ⟨hi,hj,hk.2,hl⟩).symm)
  have hpt := hbound A E hE
  obtain ⟨hi,hb⟩ := hprice (fastFiveCut A c δ E) (K * E^3) (by positivity)
    (measurable_fastFiveCut A c δ E)
    (fun k l h i j => by simpa only [Nat.zero_add, pow_one] using hpt k l h i j)
    u v hL hR
  refine ⟨Integrable.congr hi he.symm, ?_⟩
  unfold entry
  rw [integral_congr_ae he, mul_assoc C K]
  exact hb

/-- At low mass all the positive angular bands vanish even when the
other column is a radial transform with a different width in each band. -/
theorem fastFive_band_entry (A : CollisionData) (hδ : 0 < δ) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ {u : Sector 2} {v : Sector 3},
      Canonical.ScalarPair u → FastTensorTriple δ v →
      (FastMassBound m₀ u ∨ FastMassBound m₀ v) →
      entry p (prescribedBlock A c true 2 3) u v = entry p (ordinaryBlock A c) u v ∧
      ∀ d n, entry p (block d A c n 2 3) u v =
        if n = 0 then entry p (ordinaryBlock A c) u v else 0 := by
  obtain ⟨m₀,hm,h⟩ := fastFive_bands A c hδ
  refine ⟨m₀, hm, fun {u} {v} hu hv hE => ⟨?_, ?_⟩⟩
  · exact integral_congr_ae (fastFive_congr p hu hv hE _ _
      fun k l hk hl i j _ hj => (h k l hk hl i j hj).1)
  intro d n
  split
  · next hn =>
    subst n
    exact integral_congr_ae (fastFive_congr p hu hv hE _ _
      fun k l hk hl i j _ hj => (h k l hk hl i j hj).2 d 0)
  · next hn =>
    have he := fastFive_congr p hu hv hE (block d A c n 2 3) 0
      (fun k l hk hl i j _ hj => by
        rw [(h k l hk hl i j hj).2, ite_eq_right hn]
        rfl)
    unfold entry
    rw [integral_congr_ae he]
    simp [contraction]

end QG.Scalar.Scattering
