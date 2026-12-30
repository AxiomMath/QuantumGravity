import QG.Scalar.Measurements.NullFaces.Operators.FaceMatrixAccess
import QG.Scalar.Measurements.Stations.QuantumFields.StationChoiReturn

/-! Transfer both orders of compressed access from one finite register,
uniformly on the full operator ball. -/

noncomputable section

open Filter QG.ScalarModel QG.Scalar.Laboratory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {H : Hilbert} {α : Type} {n : ℕ}

/-- A normal matrix approximation on the prescribed input isometry.
The output lives in the generated interior algebra, even for tests
specified only by commutation with exterior letters. -/
def StationFiniteCP (I : Iso (Dits n) H) (M N : Algebra H) (ε : ℝ) : Prop :=
  ∃ (m : ℕ) (_ : Nonempty (Fin m)) (A : Channel (Dits m) H)
    (B : Channel H (Dits m)), Accessible M B.pull ∧
    ∀ (i j : Fin n) (T : Op H), T ∈ N → ‖T‖ ≤ 1 →
      ‖⟪I (ket i), (B.pull (A.pull T) - T) (I (ket j))⟫_ℂ‖ ≤ ε

/-- Apply the two physical limits on one iterated filter. The final
statement is independent of the Choi approximation index, so it holds
on the original filter, including for families of dates. -/
theorem stationCompressionAccess (l : Filter α) (I : Iso (Dits n) H)
    (Z S : Set (Unitary H H)) (N : α → Algebra H)
    (hComm : generated (unitaryOp '' Z) ⊆ commutant (unitaryOp '' S))
    (hN : ∀ᶠ t in l, generated (N t) = N t)
    (hZ : ∀ U ∈ Z, ∃ U' : α → Unitary H H,
      (∀ᶠ t in l, unitaryOp (U' t) ∈ N t) ∧ ∀ v, Tendsto (fun t => U' t v) l (𝓝 (U v)))
    (hS : ∀ U ∈ S, ∃ U' : α → Unitary H H,
      (∀ᶠ t in l, unitaryOp (U' t) ∈ commutant (N t)) ∧
      ∀ v, Tendsto (fun t => U' t v) l (𝓝 (U v)))
    {ε δ : ℝ} (hδ : ε < δ)
    (hCP : StationFiniteCP I (generated (unitaryOp '' Z)) (commutant (unitaryOp '' S)) ε) :
    ∀ᶠ t in l, CompressedFaceAccess I (commutant (unitaryOp '' S)) (N t) δ ∧
      CompressedFaceAccess I (N t) (commutant (unitaryOp '' S)) δ := by
  obtain ⟨m, hm, A, B, hB, hApprox⟩ := hCP
  obtain ⟨B', hAccess, hLimit⟩ :=
    stationChoiReturn l Z N hZ (fun i => I (ket i)) hm.some B hB
  have hPhys : Tendsto (fun t : ℕ × α => t.2) (stationChoiFilter l) l := by
    intro E hE
    exact eventually_bind.mpr (.of_forall fun _ => eventually_map.mpr hE)
  have hBoth := compressedFaceAccess_both_of_matrix_limits I S
    (fun t : ℕ × α => N t.2) A B B' hδ (fun T => hComm (hB T)) hApprox
    (l := stationChoiFilter l) (by
      intro U hU
      obtain ⟨U', hU', h⟩ := hS U hU
      exact ⟨fun t => U' t.2, hPhys.eventually hU', fun v => (h v).comp hPhys⟩)
    (by
      filter_upwards [hPhys.eventually hN, hAccess] with t ht h
      rwa [ht] at h) hLimit
  obtain ⟨j, hj⟩ := (eventually_bind.mp hBoth).exists
  exact eventually_map.mp hj

end QG.Scalar.Measurements.Stations
