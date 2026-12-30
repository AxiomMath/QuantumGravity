import QG.Scalar.Scattering.Products.OrderedUniform

/-! Uniform convergence of sesquilinear pairings on compact ordered packets. -/

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel

/-- A simultaneous bound extends convergence from annular product pairs to
uniform convergence on both compact packet sets. -/
theorem ordered_pair_uniform {ι : Type} {c : Constants} {r s : ℕ}
    (l : Filter ι) [l.IsCountablyGenerated] (F : ι → Sector r → Sector s → ℂ)
    (hl : ∀ t v u u', Ordered (cartesian c u) → Ordered (cartesian c u') → ∀ a : ℂ,
      F t (a • u + u') v = a • F t u v + F t u' v)
    (hr : ∀ t u v v', Ordered (cartesian c v) → Ordered (cartesian c v') → ∀ a : ℂ,
      F t u (a • v + v') = conj a • F t u v + F t u v')
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ t u v, Ordered (cartesian c u) → Ordered (cartesian c v) →
      ‖F t u v‖ ≤ C * normSector (cartesian c u) * normSector (cartesian c v))
    (hp : ∀ g : Fin r → Amp, ∀ h : Fin s → Amp,
      (∀ i, Annular (g i)) → (∀ j, Annular (h j)) →
      Tendsto (fun t => F t (invariant c (productLabel g)) (invariant c (productLabel h))) l (𝓝 0))
    {U : Set (Sector r)} {V : Set (Sector s)} (hU : PacketCompact c U) (hV : PacketCompact c V)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t in l, ∀ u ∈ U, ∀ v ∈ V, ‖F t u v‖ < ε := by
  obtain ⟨C, hC, hBound⟩ := hb
  have hLeft (h : Fin s → Amp) (hh : ∀ j, Annular (h j)) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ t in l, ∀ u ∈ U, ‖F t u (invariant c (productLabel h))‖ < δ := by
    let v := invariant c (productLabel h)
    have hv : Ordered (cartesian c v) := ordered_productPacket c (fun j => (hh j).1)
    obtain ⟨B, hB, hSingleton⟩ := ordered_compact_bound (ordered_compact_singleton hv)
    have hNorm : normSector (cartesian c v) ≤ B := hSingleton v (Set.mem_singleton _)
    have hLeftBound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in l, ∀ w ∈ ({v} : Set (Sector s)),
        ∀ u, Ordered (cartesian c u) → ‖F t u w‖ ≤ K * normSector (cartesian c u) := by
      refine ⟨C * B, mul_pos hC hB, Eventually.of_forall fun t w hw u hu => ?_⟩
      rw [Set.mem_singleton_iff.mp hw]
      calc
        _ ≤ C * normSector (cartesian c u) * normSector (cartesian c v) :=
          hBound t u v hu hv
        _ = (C * normSector (cartesian c v)) * normSector (cartesian c u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm hC.le)
          (Real.sqrt_nonneg _)
    have hProducts (g : Fin r → Amp) (hg : ∀ i, Annular (g i)) (η : ℝ) (hη : 0 < η) :
        ∀ᶠ t in l, ∀ w ∈ ({v} : Set (Sector s)), ‖F t (invariant c (productLabel g)) w‖ < η := by
      have hLimit := tendsto_zero_iff_norm_tendsto_zero.mp (hp g h hg hh)
      filter_upwards [hLimit.eventually_lt_const hη] with t ht w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact ht
    have hUniform := ordered_uniform l ({v} : Set (Sector s)) (fun t w u => F t u w) (RingHom.id ℂ)
      (Eventually.of_forall fun t w _ => hl t w) hLeftBound hProducts hU δ hδ
    exact hUniform.mono fun _ ht => ht v (Set.mem_singleton _)
  obtain ⟨A, hA, hCompact⟩ := ordered_compact_bound hU
  have hRightBound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in l, ∀ u ∈ U, ∀ v,
      Ordered (cartesian c v) → ‖F t u v‖ ≤ K * normSector (cartesian c v) := by
    refine ⟨C * A, mul_pos hC hA, Eventually.of_forall fun t u hu v hv => ?_⟩
    exact (hBound t u v (hU.1 u hu) hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCompact u hu) hC.le)
        (Real.sqrt_nonneg _))
  exact ordered_uniform l U F (starRingEnd ℂ) (Eventually.of_forall fun t u _ => hr t u)
    hRightBound hLeft hV ε hε

end QG.Scalar.Scattering
