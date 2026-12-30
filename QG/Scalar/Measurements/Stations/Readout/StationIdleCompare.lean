import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates
import QG.Scalar.Measurements.Stations.Recovery.StationCompletePure
import QG.Scalar.Measurements.Stations.Readout.StationIdleSection

/-! A comparison on one countable idle controls the complete channel error. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Recognition QG.Witness
open private sectionIso sectionIso_apply from QG.Scalar.Measurements.Stations.Readout.StationIdleSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem stationCountableIdle : ∃ I : Hilbert, ∃ b : ℕ → I.E, Orthonormal ℂ b :=
  ⟨StationCountRegister ℕ, stationCountBasis ℕ, (stationCountBasis ℕ).orthonormal⟩

/-- A uniform operator bound for the branch tests on the fixed split bounds complete error. -/
theorem stationIdleCompare {G H I Y K : Hilbert} {ι : Type} [Fintype ι]
    (J : Split H I Y) (b : ℕ → I.E) (hb : Orthonormal ℂ b)
    (y : I.E) (hy : ‖y‖ = 1) (V : Iso G H)
    (C : ι → Channel H K) (T : ι → Op Y →L[ℂ] Op Y)
    (hl : ∀ r A B, T r (J.right.pull A * B) = J.right.pull A * T r B)
    (hr : ∀ r A B, T r (B * J.right.pull A) = T r B * J.right.pull A)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ E : ι → Op Y, (∀ r, ‖E r‖ ≤ 1) → ‖∑ r, T r (E r)‖ ≤ δ)
    {Φ Ψ : Pull G K} (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ)
    (he : ∀ X : Op K, ∀ u v : G.E,
      ⟪u,Φ X v⟫_ℂ - ⟪u,Ψ X v⟫_ℂ =
        ∑ r, ⟪J.pair (V u) y,T r (J.left.pull ((C r).pull X)) (J.pair (V v) y)⟫_ℂ) :
    ErrorLE Φ Ψ δ := by
  apply stationCompletePure hΦ hΨ hδ
  intro n _ A hA v hv
  let bₙ : Fin n → I.E := b ∘ Fin.val
  have hbₙ : Orthonormal ℂ bₙ := hb.comp Fin.val Fin.val_injective
  let w : Fin n → H.E := V ∘ v
  let z := ∑ i, J.pair (w i) (bₙ i)
  let E (r : ι) : Op Y :=
    ∑ i, ∑ j, J.left.pull ((C r).pull (A i j)) * J.right.pull (outer (bₙ i) (bₙ j))
  have hE (r : ι) : ‖E r‖ ≤ 1 := stationIdleSection_norm J bₙ hbₙ (C r) A hA
  have hz : ‖z‖ ^ 2 = 1 := by
    let u : Idle H (Fin n) := ⟨w, Memℓp.all _⟩
    change ‖∑ i, J.pair (u i) (bₙ i)‖ ^ 2 = 1
    rw [← sectionIso_apply J bₙ hbₙ u, LinearIsometry.norm_map,
      ← (idleSquare u).tsum_eq, tsum_fintype]
    change (∑ i, ‖V (v i)‖ ^ 2) = 1
    simpa only [V.norm_map] using hv
  have hRead (r : ι) : ⟪z, T r (E r) z⟫_ℂ =
      ∑ i, ∑ j, ⟪J.pair (w i) y,T r (J.left.pull ((C r).pull (A i j))) (J.pair (w j) y)⟫_ℂ :=
    (stationIdleSection_read J bₙ hbₙ y hy (T r) (hl r) (hr r)
      (fun i j => (C r).pull (A i j)) w).2
  have hDiff : (∑ i, ∑ j, ⟪v i, Φ (A i j) (v j)⟫_ℂ) -
      (∑ i, ∑ j, ⟪v i, Ψ (A i j) (v j)⟫_ℂ) = ⟪z, (∑ r, T r (E r)) z⟫_ℂ := by
    simp only [← Finset.sum_sub_distrib, he, sum_apply, inner_sum, hRead, w, Function.comp_apply]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  rw [hDiff]
  simpa only [hz, mul_one] using diagonalBound (h E hE) z

end QG.Scalar.Measurements.Stations
