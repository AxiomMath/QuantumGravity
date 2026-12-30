import QG.Scalar.Scattering.PhaseSpace.CollisionBoostMarked
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostLift

/-! Pullback of every prescribed collision block and hence of the closed
generator. The polar exception belongs only to the quartic and has zero
conserving measure, simultaneously for all spin tests. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.ActiveBands

variable {r s : ℕ} {L : Lorentz} {p : Shell r} {q : Shell s}

private theorem KernelBoostAt.add {M N : KernelRS r s} (hM : KernelBoostAt M L p q)
    (hN : KernelBoostAt N L p q) : KernelBoostAt (M+N) L p q := by
  intro i j
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (hM i j) (hN i j)

private theorem KernelBoostAt.reverse {M : KernelRS s r} (hM : KernelBoostAt M L q p) :
    KernelBoostAt (fun p q i j => conj (M q p j i)) L p q := by
  intro i j
  dsimp only
  rw [hM j i]
  simp only [map_mul, map_sum, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem conditional_ordinary_boost (A : CollisionData) (c : Constants) (full : Bool)
    (L : Lorentz) (p : Shell r) (q : Shell s) (hr : 2 ≤ r) (hs : 2 ≤ s) (hc : total p = total q) :
    KernelBoostAt (if full then ordinaryBlock A c else 0) L p q := by
  cases full
  · simp [KernelBoostAt]
  · exact ordinaryBlock_boost A c L p q hr hs hc

theorem prescribedBlock_boost (A : CollisionData) (c : Constants) (full : Bool) (L : Lorentz)
    (p : Shell r) (q : Shell s) (hr : 2 ≤ r) (hs : 2 ≤ s) (hp : massShell p) (hq : massShell q)
    (hc : total p = total q) (hreg : OffPairPoles r s p q) :
    KernelBoostAt (prescribedBlock A c full r s) L p q := by
  have ho := conditional_ordinary_boost A c full L p q hr hs hc
  obtain ⟨r,rfl⟩ : ∃ n, r = n + 2 := ⟨r-2,by omega⟩
  obtain ⟨s,rfl⟩ : ∃ n, s = n + 2 := ⟨s-2,by omega⟩
  rcases r with _ | (_ | r) <;> rcases s with _ | (_ | s)
  · exact pairKernel_boost A c full L p q (ordinary_total_future_of_mass_pos p hp.2) hc hreg
  · exact (marked_boost A c full L p q hp hq hc).add ho
  · exact ho
  · have hm := (marked_boost A c full L q p hq hp hc.symm).reverse
    cases full <;> exact hm.add ho
  all_goals exact ho

variable {c : Constants} {x : Realized c}

/-- Full Lorentz covariance on the graph domain including all spectator
occupations. The same proof covers the original, unadjusted comparison. -/
theorem generator_boost {p : Packets x} {A : CollisionData} {full : Bool}
    (g : GeneratorLaw p A full) (hi : CollisionLiftIntegrable p (prescribedBlock A c full))
    (L : Lorentz) : ∀ u v, Graph x.K.operator u v →
      Graph x.K.operator (x.F.boost L u) (x.F.boost L v) := by
  apply generator_boost_of_kernel g hi L
  intro r s hr hs
  filter_upwards [(p.coarea r s hr hs).1, activeBands_offPairPoles p r s hr hs]
    with z hz hreg
  exact prescribedBlock_boost A c full L z.1 z.2 hr hs hz.1 hz.2.1 hz.2.2 hreg

end QG.Scalar.Scattering
