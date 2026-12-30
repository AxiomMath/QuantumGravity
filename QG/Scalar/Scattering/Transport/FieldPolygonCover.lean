import QG.Scalar.Scattering.Transport.FieldCutBose
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction

/-! Ordered polygon tests determine the scalar cut test on occupied waves. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding (orderedImage orderedImage_measurable)
open private occupied_orderedCover from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction

set_option autoImplicit false

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}

private def fieldPolygonCoverPatch (A : Canonical.PolygonView.Chart s μ shape)
    (c : Constants) {k : ℕ} (odd : Bool) (n : ℕ) (hk : 16 + scalarCount odd + n = k)
    (π : Equiv.Perm (Fin k)) : Set (Shell k) :=
  (fun q => (q ∘ π) ∘ Fin.cast hk) ⁻¹' orderedImage A c odd n

/-- Ordered polygon tests on both parities and all residual spins give the test
for any spin component of a bounded occupied sequence. -/
theorem FieldCutTest.of_polygon_cover (A : Canonical.PolygonView.Chart s μ shape)
    {c : Constants} (x : Realized c) (v : ℕ → x.H.E) {g : ℕ}
    (hBound : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C)
    (hSupport : ∀ j k, ∀ᵐ q ∂volume, ∀ σ, x.F.wave k (v j) q σ ≠ 0 → Occupied A c q σ)
    (hTest : ∀ (odd : Bool) (n : ℕ) (σ : Spins n) (τ : Fin 16 → Axis × Axis),
      FieldCutTest c g (fun j => (orderedImage A c odd n).indicator
        (fun q => x.F.wave (16 + scalarCount odd + n) (v j) q (insertSpins odd τ σ))))
    (k : ℕ) (σ : Spins k) : FieldCutTest c g (fun j q => x.F.wave k (v j) q σ) := by
  have hPatch {N : ℕ} (σ' : Spins N) (odd : Bool) (n : ℕ)
      (hN : 16 + scalarCount odd + n = N) (π : Equiv.Perm (Fin N))
      (hSpin : ∃ (j : Spins n) (τ : Fin 16 → Axis × Axis),
        (σ' ∘ π) ∘ Fin.cast hN = insertSpins odd τ j) :
      FieldCutTest c g (fun j => (fieldPolygonCoverPatch A c odd n hN π).indicator
        (fun q => x.F.wave N (v j) q σ')) := by
    subst N
    obtain ⟨j, τ, hj⟩ := hSpin
    change σ' ∘ π = insertSpins odd τ j at hj
    refine ((hTest odd n j τ).relabel π).congr fun t => ?_
    filter_upwards [(x.F.valid _ (v t)).2.1 π] with q hSymm
    change (orderedImage A c odd n).indicator
        (fun p => x.F.wave _ (v t) p (insertSpins odd τ j)) (q ∘ π) =
      (fieldPolygonCoverPatch A c odd n rfl π).indicator (fun p => x.F.wave _ (v t) p σ') q
    by_cases hq : q ∈ fieldPolygonCoverPatch A c odd n rfl π
    · rw [indicator_of_mem (show q ∘ π ∈ orderedImage A c odd n from hq), indicator_of_mem hq,
        ← hj, hSymm σ']
    · rw [indicator_of_notMem (show q ∘ π ∉ orderedImage A c odd n from hq), indicator_of_notMem hq]
  let I := Σ odd : Bool, Σ n : ℕ, {π : Equiv.Perm (Fin k) //
    ∃ hk : 16 + scalarCount odd + n = k, ∃ (j : Spins n) (τ : Fin 16 → Axis × Axis),
      (σ ∘ π) ∘ Fin.cast hk = insertSpins odd τ j}
  let D (i : I) : Set (Shell k) :=
    fieldPolygonCoverPatch A c i.1 i.2.1 i.2.2.property.choose i.2.2.val
  have hD (i : I) : MeasurableSet (D i) :=
    (orderedImage_measurable A c i.1 i.2.1).preimage
      (Measurable.of_eval fun l => measurable_pi_apply (i.2.2.val (Fin.cast i.2.2.property.choose l)))
  refine FieldCutTest.of_cover D hD (fun j => (x.F.valid k (v j)).1 σ)
    (fieldCut_bound hBound σ) ?_ ?_
  · intro t
    filter_upwards [hSupport t k] with q hq hNonzero
    obtain ⟨odd, n, hk, π, hMem, j, τ, hSpin⟩ := occupied_orderedCover A (hq σ hNonzero)
    exact ⟨⟨odd, n, ⟨π, hk, j, τ, hSpin⟩⟩, hMem⟩
  · intro i
    exact hPatch σ i.1 i.2.1 i.2.2.property.choose i.2.2.val i.2.2.property.choose_spec

end QG.Scalar.Scattering
