import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredEnergyFlow
import QG.Scalar.Scattering.Collision.Generators.CollisionCharge

/-! The physical energy defect of the original compressed upper generator.
The conserving collision graph leaves only the carrier and compression
commutators. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral Scattering Canonical LogMass RadialDelay UpperClock
open private upperEnergySymbol_borel from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCellEnergy
open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {full : Bool}
variable {M : UpperMesh} {ϑ : Cutoff} {d : Design c M} {width : ℕ → Option ℝ}
variable {V : CellReserve.Data x M ϑ} {Z : Op x.H}

/-- Cell energy intertwines the maximal collision graph, since the
collision commutes with every spectral cut of physical free energy. -/
theorem rareReturn_upper_cellEnergy_collision (g : GeneratorLaw p A full) (i : ℕ)
    {u v : x.H.E} (h : Graph x.K.operator u v) :
    Graph x.K.operator (rareReturnUpperCellEnergy x M i u) (rareReturnUpperCellEnergy x M i v) := by
  let E := rareReturnUpperCellEnergy x M i
  have hComm (t : ℝ) (w : x.H.E) : collision x t (E w) = E (collision x t w) :=
    transportBounded (collision_energy g t) (upperEnergySymbol_borel c M i) w
  have hDeriv := (E.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (collisionUnitary_deriv h 0)
  have hZero (w : x.H.E) : collision x 0 w = w := by
    change x.K.bounded (wave 0) w = w
    rw [waveZero, boundedOne]
  change HasDerivAt (fun t => E (collisionUnitary x t u))
    (E (Complex.I • collision x 0 v)) 0 at hDeriv
  rw [hZero, map_smul] at hDeriv
  rw [show (fun t => E (collisionUnitary x t u)) = (fun t => collision x t (E u)) from
    funext fun t => (hComm t u).symm] at hDeriv
  exact ((stoneOfGroup x.K (fun _ _ => rfl : ∀ t v, collisionUnitary x t v = x.K.bounded (wave t) v)).2 _ _).mp hDeriv

private def upperOnCore (B : Op x.H) (hB : ∀ v ∈ collisionCore x, B v ∈ collisionCore x) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x :=
  (B.toLinearMap.comp (collisionCoreSubmodule x).subtype).codRestrict _
    (fun v => hB v v.property)

set_option maxHeartbeats 800000 in
/-- The commutator of the exact upper generator on the common finite
count and bounded-energy core. All terms have the original collision
domain. Its energy-commuting contribution cancels exactly. -/
theorem rareReturn_upper_cellAction_energy_defect (g : GeneratorLaw p A full)
    (F : CellFrame.Data x M Z) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (i : ℕ) (u : collisionCoreSubmodule x) :
    let E := rareReturnUpperCellEnergy x M i
    let Ec := rareReturnUpperCellEnergyCore x M i
    let D := compress d V F i
    let B := cellRadial (M := M) T i
    let Dc := upperOnCore D (fun _ h => compress_collisionCore F hc i h)
    let Bc := upperOnCore B (fun _ h => cellRadial_collisionCore T i h)
    let K := collisionColumn g (1 : Op x.H) (fun v h => by simpa only [one_apply_eq_self] using h)
    let C := Ec.comp Dc - Dc.comp Ec
    let R := Ec.comp Bc - Bc.comp Ec
    let X := upperCellAction g F hc T i
    E (X u) - X (Ec u) =
      (-(1/4 : ℂ)) •
        ((E * D.adjoint - D.adjoint * E) (B (K (Dc u)) + K (Bc (Dc u))) +
          D.adjoint ((E * B - B * E) (K (Dc u)) + B (K (C u)) +
            K (R (Dc u)) + K (Bc (C u)))) := by
  intro E Ec D B Dc Bc K C R X
  have hK (v : collisionCoreSubmodule x) : E (K v) = K (Ec v) := by
    have hk (w : collisionCoreSubmodule x) : Graph x.K.operator (w : x.H.E) (K w) := by
      simpa only [one_apply_eq_self] using
        (collisionColumn_graph g (1 : Op x.H) (fun s hs => by simpa only [one_apply_eq_self] using hs) w)
    exact graphUnique (rareReturn_upper_cellEnergy_collision (M := M) g i (hk v)) (hk (Ec v))
  have hX (v : collisionCoreSubmodule x) :
      X v = (-(1/4 : ℂ)) • D.adjoint (B (K (Dc v)) + K (Bc (Dc v))) := rfl
  have hC (v : collisionCoreSubmodule x) : C v = Ec (Dc v) - Dc (Ec v) := rfl
  have hR (v : collisionCoreSubmodule x) : R v = Ec (Bc v) - Bc (Ec v) := rfl
  simp only [hX, map_smul, ← smul_sub, sub_apply,
    mul_apply_eq_comp, hC, hR, map_sub, map_add, ← hK]
  congr 1
  abel

end QG.Scalar.Fields
