import QG.Scalar.Measurements.Stations.Recovery.FiveCode
import QG.Scalar.Measurements.Stations.Recovery.OuterCodeDistance
import QG.Scalar.Measurements.Stations.Recovery.OuterCodeSelection
import QG.Scalar.Measurements.Stations.Recovery.StationCodeTensor

/-! The station code with the literal ket-coordinate encoding law. -/

noncomputable section

open Filter
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

private def placeEncoder {s n : ℕ} (V : Iso (Register (Shares.String n)) (Register (Shares.String s))) :
    Iso (Register (Shares.String n)) (Register (Fin s → Shares.String 5)) :=
  (tensorRegisterIso (η := Fin s) fiveEncoder).comp V

private theorem placeEncoder_entry {s n : ℕ}
    (V : Iso (Register (Shares.String n)) (Register (Shares.String s)))
    (a : Shares.String n) (b : Fin s → Shares.String 5) :
    placeEncoder V (ket a) b = ∑ u : Shares.String s, V (ket a) u * ∏ l, fiveEncoder (ket (u l)) (b l) := by
  change tensorRegisterIso (η := Fin s) fiveEncoder (V (ket a)) b = _
  rw [register_isometry_entry_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [tensorRegisterIso_ket_entry]

private def stationCurry {N : ℕ} (k : Scale N) : k.Codewords ≃ (k.Places → Fin k.s → Shares.String 5) where
  toFun b j l i := b (j,l,i)
  invFun b i := b i.1 i.2.1 i.2.2
  left_inv _ := rfl
  right_inv _ := rfl

private def stationEncoder {N : ℕ} (k : Scale N)
    (V : Iso (Register (Shares.String (k.s/2))) (Register (Shares.String k.s))) :
    Iso k.Message (Register k.Codewords) := by
  classical
  exact (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (stationCurry k).symm).toLinearIsometry.comp
    (tensorRegisterIso (η := k.Places) (placeEncoder V))

private theorem stationEncoder_given {N : ℕ} (k : Scale N)
    (V : Iso (Register (Shares.String (k.s/2))) (Register (Shares.String k.s)))
    (a : k.Data) (b : k.Codewords) :
    ⟪ket b, stationEncoder k V (ket a)⟫_ℂ =
      ∏ j : k.Places, ∑ u : Shares.String k.s, ⟪ket u, V (ket (a j))⟫_ℂ *
        ∏ l, ⟪ket (fun i => b (j,l,i)), fiveEncoder (ket (u l))⟫_ℂ := by
  classical
  rw [register_ket_inner]
  change tensorRegisterIso (η := k.Places) (placeEncoder V) (ket a) (stationCurry k b) = _
  rw [tensorRegisterIso_ket_entry]
  apply Finset.prod_congr rfl
  intro j _
  rw [placeEncoder_entry]
  apply Finset.sum_congr rfl
  intro u _
  rw [register_ket_inner]
  congr 1
  exact Finset.prod_congr rfl fun l _ => (register_ket_inner _ _).symm

/-- Every scale with at least forty bands admits the canonical station
code over the checked five-qubit witness. -/
theorem stationCode_exists {N : ℕ} (k : Scale N) (hs : 40 ≤ k.s) : Nonempty (Shares.Code k fiveEncoder) := by
  obtain ⟨A,hA⟩ := outerMatrix_exists k.s hs
  let V := outerEncoder A hA
  refine ⟨{ outer := V, distance := ?_, encode := stationEncoder k V, given := stationEncoder_given k V }⟩
  intro p
  dsimp only
  intro hp hSmall
  exact outerEncoder_distance A hA p hp hSmall

/-- The code obligation for every scale on a common tail of band counts. -/
theorem stationCode_eventually : ∀ᶠ s : ℕ in atTop,
    ∀ {N : ℕ} (k : Scale N), k.s = s → Nonempty (Shares.Code k fiveEncoder) := by
  filter_upwards [eventually_ge_atTop (40 : ℕ)] with s hs N k hks
  exact stationCode_exists k (by simpa only [hks] using hs)

/-- One inner witness works for every sufficiently large station code. -/
theorem five_and_outer : ∃ C₅ : Encoder, FiveCode C₅ ∧ ∀ᶠ s : ℕ in atTop,
    ∀ {N : ℕ} (k : Scale N), k.s = s → Nonempty (Shares.Code k C₅) :=
  ⟨fiveEncoder, ⟨fiveEncoder_range, fiveEncoder_two_erasure⟩, stationCode_eventually⟩

end QG.Scalar.Measurements.Stations
