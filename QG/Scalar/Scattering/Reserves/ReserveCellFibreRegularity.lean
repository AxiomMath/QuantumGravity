import QG.Scalar.Scattering.Reserves.ReserveSpatialPair
import QG.Scalar.Scattering.Reserves.ReserveSupport

/-! The reserve fibre columns have the canonical cell support and L² regularity. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open Canonical.CellFrame (fibrePair atSpatial)
open private reserve_transport_support from QG.Scalar.Scattering.Reserves.ReserveSupport
open private ae_reserveSpatialEmbedding_integral_sq ae_reserveSpatialEmbedding_aestronglyMeasurable spinSq
  from QG.Scalar.Scattering.Reserves.ReserveSpatialPair

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n l : ℕ}

/-- The normalized representative vanishes outside the cell in all of its
Cartesian occupations. The support conclusion is pointwise. -/
theorem reserveSpatialFibreColumn_cellSupport (p : Profile c M ϑ j) (u : ShapeField (2+n))
    (P : Space3) (q : Shell l) (hq : energy c (atSpatial c P q) ∉ M.cell j) :
    reserveSpatialFibreColumn p u P l q = 0 := by
  by_cases h : l+1 = 2+n
  · have hcast {a b : ℕ} (e : a = b) (k : Shell a) :
        energy c (e ▸ k : Shell b) = energy c k := by subst b; rfl
    have hn : transportedProfile p u (c.hbar • spatialShell c P h q) = 0 := by
      by_contra hn
      have he := (reserve_transport_support p u _ hn).1
      apply hq
      rwa [← hcast h (atSpatial c P q), energy, freeTotal_eq_total]
    funext i
    simp only [reserveSpatialFibreColumn, dite_eq_left h, reserveSpatialEmbedding, cartesian,
      hn, Pi.zero_apply, zero_div, mul_zero]
  · funext i
    simp [reserveSpatialFibreColumn, h]

/-- Conditional on rest L² regularity, every component of the physical
Cartesian fibre is square integrable and the diagonal pairings sum. -/
theorem ae_reserveSpatialFibreColumn_squareIntegrable (p : Profile c M ϑ j)
    (h : l+1 = 2+n) (u : ShapeField (2+n))
    (hu : ∀ i, Measurable (fun z : Space3 × Shell (2+n) => u z.1 z.2 i))
    (hs : ∀ P q, SpinScreened q (u P q)) :
    ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      (∀ i, MemLp (fun q => u P q i) 2 (occupationRestMeasure n)) →
      (∀ k i, MemLp (fun q => reserveSpatialFibreColumn p u P k q i) 2 volume) ∧
      Summable (fun k => fibrePair (reserveSpatialFibreColumn p u P) (reserveSpatialFibreColumn p u P) k) := by
  filter_upwards [ae_reserveSpatialEmbedding_integral_sq p h u hu hs,
    ae_reserveSpatialEmbedding_aestronglyMeasurable p h u hu] with P hSq hMe hP hU
  have hi := (hSq hP hU).1
  have hm (i : Spins (2+n)) : MemLp (fun q => reserveSpatialEmbedding p h u P q i) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (hMe i)]
    refine hi.mono' ((hMe i).norm.pow 2) (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (f := fun i => ‖reserveSpatialEmbedding p h u P q i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  constructor
  · intro k i
    by_cases hk : k = l
    · subst k
      simpa only [reserveSpatialFibreColumn, dite_eq_left h] using hm (h ▸ i)
    · have hn : k+1 ≠ 2+n := by omega
      simp [reserveSpatialFibreColumn, hn]
  · apply summable_of_ne_finset_zero (s := {l})
    intro k hk
    have hn : k+1 ≠ 2+n := fun he => hk (Finset.mem_singleton.mpr (by omega))
    simp [fibrePair, reserveSpatialFibreColumn, hn]

end QG.Scalar.Scattering
