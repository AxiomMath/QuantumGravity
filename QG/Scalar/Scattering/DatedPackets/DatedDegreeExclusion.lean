import QG.Scalar.Scattering.DatedPackets.DatedColourTerm
import QG.Scalar.Scattering.DatedPackets.DatedFlightCut
import QG.Scalar.Scattering.Clustering.FastConversionPhysical
import QG.Scalar.Scattering.Radial.RadialSingleWaves

/-! Occupation exclusions for the dated colour and lower coefficients. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition Canonical RadialDelay

/-- Degrees adding to two leave the occupations from two and three with opposite parity. -/
theorem DatedDegree.opposite {H : Hilbert} {S : Sectors H} {i j : ℕ} {u v : H.E}
    (hu : DatedDegree S 2 i u) (hv : DatedDegree S 3 j v) (hij : i+j = 2) :
    ⟪v,u⟫_ℂ = 0 := by
  rw [← orderedLow_sum S hv.low, ← orderedLow_sum S hu.low, sum_inner]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases hmn : m = n
  · subst m
    by_cases hnu : orderedCount S n u = 0
    · rw [hnu, inner_zero_right]
    have hnv : orderedCount S n v = 0 := by
      by_contra hnv
      have hpu := (hu n hnu).2.2.2
      have hpv := (hv n hnv).2.2.2
      omega
    rw [hnv, inner_zero_left]
  · exact orderedCount_orthogonal S hmn v u

/-- One cubic operation from count at least two leaves only the adjacent counts. -/
theorem DatedDegree.first {H : Hilbert} {S : Sectors H} {n : ℕ} {u : H.E}
    (hu : DatedDegree S n 1 u) (hn : 2 ≤ n) :
    u = orderedCount S (n-1) u + orderedCount S (n+1) u := by
  calc
    u = ∑ k ∈ Finset.range (n+1+1), orderedCount S k u := (orderedLow_sum S hu.low).symm
    _ = ∑ k ∈ ({n-1, n+1} : Finset ℕ), orderedCount S k u := by
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      · intro k _ hk
        by_contra hne
        obtain ⟨_, hUpper, hLower, hParity⟩ := hu k hne
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        omega
    _ = _ := Finset.sum_pair (by omega : n-1 ≠ n+1)

open private datedFlight_radial from QG.Scalar.Scattering.DatedPackets.DatedFlightCut
open private dated_free_inner from QG.Scalar.Scattering.Collision.Generators.FullDatedEnds
open private lowerClock_free_finiteCount from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

/-- At arbitrary independent dates the lower action pairs counts one and three to zero. -/
theorem RadialRegistration.Calibrated.lower_one_three
    {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {f : Factors x} {W : Windows} {start : ℝ}
    (h : RadialRegistration.Calibrated p A f W start) (R : RadialProduct.Data p A f)
    {E : ℝ} (hE : E < c.mass * R.M.B) {u v : x.H.E}
    (he : boundedEnergy x E u) (he' : boundedEnergy x E v)
    (hu : x.F.number.P {1} u = u) (hv : x.F.number.P {3} v = v)
    (t s : ℝ) :
    ⟪datedLower R.low s v, datedLower R.low t u⟫_ℂ = 0 := by
  have hLower (a : ℝ) (z : x.H.E) (hz : boundedEnergy x E z) :
      datedLower R.low a z = x.F.free (-a) (f.radial (x.F.free a z)) :=
    (datedFlight_radial R hE a z hz).symm
  have huSharp : x.F.number.P {((1 : ℕ) : ℝ)} u = u := by simpa only [Nat.cast_one] using hu
  have hFixed (a : ℝ) : f.radial (x.F.free a u) = x.F.free a u :=
    radial_low h.generator h.ends (lowerClock_free_finiteCount a (fastSharp_finite huSharp))
  have hCancel (a : ℝ) : x.F.free (-a) (x.F.free a u) = u := by
    simpa only [neg_neg] using delay_free_cancel x (-a) u
  rw [hLower s v he', hLower t u he, hFixed t, hCancel t]
  calc
    _ = ⟪f.radial (x.F.free s v), x.F.free s u⟫_ℂ := by
      simpa only [hCancel s] using
        dated_free_inner (-s) (x.F.free s u) (f.radial (x.F.free s v))
    _ = ⟪x.F.free s v, x.F.free s u⟫_ℂ := by
      conv_lhs => rw [← hFixed s, f.radial.inner_map_map]
    _ = ⟪v,u⟫_ℂ := dated_free_inner s u v
    _ = 0 := by
      have hDisjoint : Disjoint ({3} : Set ℝ) {1} := Set.disjoint_singleton.mpr (by norm_num)
      have hZero : x.F.number.P {3} (x.F.number.P {1} u) = 0 := by
        rw [← mul_apply_eq_comp, ← x.F.number.inter _ _ (measurableSet_singleton _)
          (measurableSet_singleton _), Set.disjoint_iff_inter_eq_empty.mp hDisjoint]
        exact (lawZero x.F.number MeasurableSet.empty u).mp measure_empty
      calc
        _ = ⟪x.F.number.P {3} v, x.F.number.P {1} u⟫_ℂ := by rw [hv, hu]
        _ = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_right,
            (x.F.number.symm _ (measurableSet_singleton _)).adjoint_eq, hZero, inner_zero_right]

end QG.Scalar.Scattering
