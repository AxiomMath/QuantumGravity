import QG.Scalar.Measurements.Survey.Estimation.StationKernelTail
import QG.Scalar.Measurements.Stations.Recovery.StationBandErasure

/-! Scalar compression of the low terms in an expansion around replacement kernels. -/

noncomputable section
open scoped Classical BigOperators InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationRows QG.Recognition
open QG.Scalar.Records (op_ext_ket)

set_option autoImplicit false

private def stationKernelErasureMatrix {ι : Type} [Fintype ι]
    (M : ι → ι → ℂ) : Op (Register ι) :=
  ∑ i, ∑ j, M i j • mu i j

private theorem stationKernelErasureMatrix_entry {ι : Type} [Fintype ι]
    (M : ι → ι → ℂ) (i j : ι) :
    ⟪ket i, stationKernelErasureMatrix M (ket j)⟫_ℂ = M i j := by
  rw [register_ket_inner, stationKernelErasureMatrix, register_matrix_apply, Finset.sum_eq_single j]
  · rw [register_ket_apply, ite_eq_left rfl, mul_one]
  · intro j' _ hj
    rw [register_ket_apply, ite_eq_right hj, mul_zero]
  · simp

/-- Under the outer code, only the amplified upper tail can carry message dependence. -/
theorem stationKernelErasure {N : ℕ} {k : Scale N} {C₅ : Encoder} (E : Code k C₅)
    {β : Type} [Fintype β] (g h : Fin k.s → StationBandBits k → StationBandBits k → β → β → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hOne : δ ≤ 1)
    (hh : ∀ j, StationKernelBound (h j) 1)
    (hd : ∀ j, StationKernelBound (fun a b y z => g j a b y z - h j a b y z) δ)
    (hRep : ∀ j y z, ∃ c : ℂ, ∀ a b, h j a b y z = if a = b then c else 0) :
    let e := stationBandBits k
    ∃ R : (Fin k.s → β) → (Fin k.s → β) → Op (Logical k),
      StationKernelBound (fun (a b : Fin k.s → StationBandBits k) y z =>
        ⟪ket (e.symm a), R y z (ket (e.symm b))⟫_ℂ) (2^k.s * δ^(k.s/80+1)) ∧
      ∀ y z : Fin k.s → β, ∀ A : Op (Logical k),
        (∀ i j : k.Places → Shares.String k.s, ⟪ket i, A (ket j)⟫_ℂ =
          ∏ l, g l (e i l) (e j l) (y l) (z l)) →
        ∃ c : ℂ, isometry (tensorRegisterIso E.outer) (A - R y z) = c • (1 : Op k.Message) := by
  let e := stationBandBits k
  obtain ⟨K, hK, hProduct⟩ := stationKernelTail g h hδ hOne hh hd (k.s / 80)
  let R (y z : Fin k.s → β) : Op (Logical k) :=
    stationKernelErasureMatrix (fun i j => K (e i) (e j) y z)
  have hR (i j : k.Places → Shares.String k.s) (y z : Fin k.s → β) :
      ⟪ket i, R y z (ket j)⟫_ℂ = K (e i) (e j) y z :=
    stationKernelErasureMatrix_entry _ _ _
  refine ⟨R, ?_, ?_⟩
  · have hEntries :
        (fun (a b : Fin k.s → StationBandBits k) (y z : Fin k.s → β) =>
          ⟪ket (e.symm a), R y z (ket (e.symm b))⟫_ℂ) = K := by
      funext a b y z
      rw [hR, e.apply_symm_apply, e.apply_symm_apply]
    change StationKernelBound (fun a b y z => ⟪ket (e.symm a), R y z (ket (e.symm b))⟫_ℂ) _
    rw [hEntries]
    exact @hK
  · intro y z A hA
    let low := Finset.univ.filter (fun S : Finset (Fin k.s) => S.card ≤ k.s / 80)
    let term (S : Finset (Fin k.s)) (i j : k.Places → Shares.String k.s) :=
      ∏ l, stationKernelTerm g h S l (e i l) (e j l) (y l) (z l)
    let X (S : ↥low) : Op (Logical k) := stationKernelErasureMatrix (term S.val)
    have hX (S : ↥low) (i j : k.Places → Shares.String k.s) :
        ⟪ket i, X S (ket j)⟫_ℂ = term S.val i j :=
      stationKernelErasureMatrix_entry _ _ _
    have hDecomposition : A - R y z = ∑ S, X S := by
      apply op_ext_ket (ι := k.Places → Shares.String k.s)
      intro i j
      rw [sub_apply, inner_sub_right, hA, hR, hProduct]
      simp only [sum_apply, inner_sum, hX]
      change K (e i) (e j) y z + (∑ S ∈ low, term S i j) - K (e i) (e j) y z =
        ∑ S : ↥low, term S.val i j
      rw [add_sub_cancel_left, Finset.sum_coe_sort low (fun S => term S i j)]
    have hScalar (S : ↥low) :
        ∃ c : ℂ, sandwich (tensorRegisterIso E.outer).toContinuousLinearMap (X S) =
          c • (1 : Op k.Message) := by
      refine stationBandErasure_prod E S.val (Finset.mem_filter.mp S.property).2 (X S)
        (fun l a b => stationKernelTerm g h S.val l a b (y l) (z l)) (hX S) ?_
      intro l hl
      obtain ⟨c, hc⟩ := hRep l (y l) (z l)
      exact ⟨c, fun a b => by rw [stationKernelTerm, ite_eq_right hl, hc]⟩
    choose c hc using hScalar
    refine ⟨∑ S, c S, ?_⟩
    change sandwich (tensorRegisterIso E.outer).toContinuousLinearMap (A - R y z) = _
    rw [hDecomposition, map_sum]
    simp only [hc, Finset.sum_smul]

end QG.Scalar.Measurements.Stations
