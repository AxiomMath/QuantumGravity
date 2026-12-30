import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReadColumn

/-! The ordered physical clock-particle count separates the even and odd
polygon columns after symmetrization and at each common total count. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalPolygonBranchSupport

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView QG.Scalar.Microscopic.PhysicalPolygonRead
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonPackedColumn

open private allPermuted from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

private theorem clockCard_perm (c : Constants) (R : ℝ) {N : ℕ}
    (p : Shell N) (σ : Spins N) (π : Equiv.Perm (Fin N)) :
    (clockParticles c R (p ∘ π) (σ ∘ π)).card = (clockParticles c R p σ).card := by
  have h :
      (clockParticles c R (p ∘ π) (σ ∘ π)).map π.toEmbedding = clockParticles c R p σ := by
    ext j
    simp only [Finset.mem_map, clockParticles, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      exact ⟨π.symm j, by simpa only [Equiv.apply_symm_apply] using hj, π.apply_symm_apply j⟩
  rw [← h, Finset.card_map]

private theorem symmetricCarrier_clockCard (c : Constants) (R : ℝ) {d n : ℕ}
    {admitted : Shell (d+n) → Spins (d+n) → Prop} {f : Sector (d+n)}
    (hf : OrderedCarrier admitted f)
    (hc : ∀ p σ, admitted p σ → (clockParticles c R p σ).card = d) :
    ∀ᵐ p ∂volume, ∀ σ, symmetricCarrier f p σ ≠ 0 → (clockParticles c R p σ).card = d := by
  filter_upwards [allPermuted hf] with p hp σ hn
  obtain ⟨π,hπ⟩ : ∃ π : Equiv.Perm (Fin (d+n)), f (p ∘ π) (σ ∘ π) ≠ 0 := by
    by_contra h
    push Not at h
    exact hn (by simp [symmetricCarrier, symmetrize, h])
  rw [← clockCard_perm c R p σ π]
  exact hc _ _ ((hp π).1 _ hπ)

private theorem shiftedSectors_clockCard (c : Constants) (R : ℝ) {d : ℕ}
    {f : ∀ n, Sector (d+n)}
    (hf : ∀ n, ∀ᵐ p ∂volume, ∀ σ, f n p σ ≠ 0 → (clockParticles c R p σ).card = d)
    (N : ℕ) :
    ∀ᵐ p ∂volume, ∀ σ, shiftedSectors f N p σ ≠ 0 → (clockParticles c R p σ).card = d := by
  unfold shiftedSectors
  by_cases hN : d ≤ N
  · simp only [hN, dite_eq_left]
    have he (M N : ℕ) (e : M = N) (u : Sector M)
        (hu : ∀ᵐ p ∂volume, ∀ σ, u p σ ≠ 0 → (clockParticles c R p σ).card = d) :
        ∀ᵐ p ∂volume, ∀ σ, (cast (congrArg Sector e) u) p σ ≠ 0 →
          (clockParticles c R p σ).card = d := by
      cases e
      exact hu
    exact he _ _ (Nat.add_sub_of_le hN) _ (hf (N-d))
  · simp [hN]

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
  (A : Chart s μ shape) {c : Constants} (x : Realized c)
  (z : QG.ScalarModel.BH.IdleLaw.Slot) {K : Hilbert}
  (V : K.E → PhysicalPolygonRead.Base → x.H.E)

theorem branch_separation (R : ℝ)
    (admitted : ∀ odd n, Shell (16 + scalarCount odd + n) → Spins (16 + scalarCount odd + n) → Prop)
    (hOrdered : ∀ odd n u, OrderedCarrier (admitted odd n)
      (fun q σ => orderedRaw A c odd n (polygonCoefficient A c odd n z (V u) σ) q))
    (hTag : ∀ odd n p σ, admitted odd n p σ →
      (clockParticles c R p σ).card = 16 + scalarCount odd)
    (u : K.E) (N : ℕ) : ∀ᵐ p ∂volume, ∀ σ,
    shiftedSectors (branch A x z V false u) N p σ = 0 ∨
      shiftedSectors (branch A x z V true u) N p σ = 0 := by
  have hc (odd : Bool) :=
    shiftedSectors_clockCard c R (f := branch A x z V odd u)
      (fun n => symmetricCarrier_clockCard c R (hOrdered odd n u) (hTag odd n)) N
  filter_upwards [hc false, hc true] with p he ho σ
  by_cases hz : shiftedSectors (branch A x z V false u) N p σ = 0
  · exact Or.inl hz
  · refine Or.inr ?_
    by_contra hj
    have h := (he σ hz).symm.trans (ho σ hj)
    norm_num [scalarCount] at h

end QG.Scalar.Microscopic.PhysicalPolygonBranchSupport
