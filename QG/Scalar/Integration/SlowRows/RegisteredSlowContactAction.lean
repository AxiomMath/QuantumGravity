import QG.Scalar.Integration.SlowRows.RegisteredSlowProjectedAction
import QG.Scalar.Integration.SlowRows.RegisteredSlowActions
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactJoin
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactCuts
import QG.Scalar.Integration.SlowRows.RegisteredSlowContactFlight

/-! Both orientations of the normalized contact act on the split
families. The number of spectator particles is unrestricted. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Fields Boson Scattering
open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

theorem slow_contact_actions (c : Constants) (lo hi : ℝ) {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) (a b : WickVertexCubeLabel N)
    (k M : ℕ) (q j i : Fin (wickVertexCubeDimension l)) (Y : Op completedHilbert)
    (hRead :
      let T := slowMiddle (wickVertexCubeColumns C l completedSectors) k M q j i
      let P (m : ℕ) := (slowAnnularCount c lo hi k).P {(m : ℝ)}
      ∀ u v, ⟪u, Y v⟫_ℂ = slowContactForm completedSectors c.hbar T C a b (P (M+3) u) (P M v))
    (hComm : ∀ y, Commute Y (unitaryOp (countSpatial completedSectors c.hbar y))) :
    Y ∈ slowActions c := by
  refine ⟨hComm, fun z d out => ?_⟩
  let L := (d+3)*d+3
  let T := slowMiddle (wickVertexCubeColumns C l completedSectors) k M q j i
  have hCount : ∀ n u, orderedCount completedSectors n u = u →
      orderedCount completedSectors (n+3) (T u) = T u :=
    slowMiddle_orderedCount completedSectors (wickVertexCubeModes C l)
      (fun _ => C.amplitude _) (wickVertexCubeModes_pair C l) k M q j i
  obtain ⟨X, _, hX, hShift, _⟩ := slow_contact_prefix completedSectors c.quantum.ne' T hCount C a b L
  have hL : d + 3 ≤ L := Nat.add_le_add_right (Nat.le_mul_of_pos_left d (by omega : 0 < d+3)) 3
  obtain ⟨hUp, hDown⟩ := slow_contact_prefix_cuts c lo hi k M T Y X C a b hL hX hRead
  obtain ⟨hJoin, hJoin'⟩ := slow_contact_join c C l a b k M q j i L X hX
  obtain ⟨hLow, hLow'⟩ := slow_contact_prefix_low completedSectors c.hbar T X C a b L hX hShift
  obtain ⟨hFlight, hFlight'⟩ := slow_contact_prefix_flight c T X C a b L hX
  rw [slowSigned, map_smulₛₗ, slow_symmetry_add, add_mul]
  exact (slow_projected_action c lo hi k (M+3) M X Y (d := d) le_rfl
    hJoin hLow hFlight hUp z out).add
    (slow_projected_action c lo hi k M (M+3) X.adjoint Y.adjoint (d := d) le_rfl
      hJoin' hLow' hFlight' hDown _ out)

end QG.Scalar.Integration.RegisteredSplitting
