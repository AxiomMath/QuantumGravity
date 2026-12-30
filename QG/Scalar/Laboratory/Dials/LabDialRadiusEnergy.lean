import QG.Scalar.Laboratory.Dials.ClockFourierInstalled
import QG.Scalar.Laboratory.Dials.LabDialPacketEnergy

/-! The prescribed momentum radius in the original excitation energy cut. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel
open ScalarModel.Lab (Ordinary)
open Canonical.Timing

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {U : Ordinary A} {m r : ℕ}

/-- Every ordinary and reflected row lies in the cap obtained by adding
the prescribed one-particle radius to the chosen sharp stock cap. -/
theorem InstalledDialModes.columns_energyCutoff_at_radius {F : Canonical.Spares.Frame U m}
    (M : InstalledDialModes F r) (B : DialBank x r) (hB : B.f = M.f) {D R : ℝ}
    (hQ : ∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v)
    (hradius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R) :
    ∀ s k v,
      x.F.energy.P (Iic (D + c.hbar * R)) (B.V s k v) = B.V s k v ∧
      x.F.energy.P (Iic (D + c.hbar * R)) (x.θ.boundary.symmetry.mate (B.V s k v)) =
        x.θ.boundary.symmetry.mate (B.V s k v) := by
  intro s k v
  have hZero (z : Space3) (hz : R < ‖z‖) : B.f s k z = 0 := by
    rw [hB]
    exact image_eq_zero_of_notMem_tsupport (fun h => hz.not_ge (hradius s k z h).le)
  have h := labExcite_energyCutoff hZero (hQ v) (B.one s k v)
  exact ⟨h, labEnergyCutoff_mate h⟩

/-- On any bank using the selected mode labels, the ordinary and reflected
rows increase the common sharp stock cap by at most `c.hbar * R`. -/
theorem InstalledDialModes.columnEnergyCutoff_of_radius {F : Canonical.Spares.Frame U m}
    (M : InstalledDialModes F r) (B : DialBank x r) (hB : B.f = M.f) {R : ℝ}
    (hradius : ∀ s k z, z ∈ tsupport (M.f s k) → ‖z‖ < R) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ v, x.F.energy.P (Iic D) (B.Q v) = B.Q v) ∧
      ∀ s k v,
        x.F.energy.P (Iic (D + c.hbar * R)) (B.V s k v) = B.V s k v ∧
        x.F.energy.P (Iic (D + c.hbar * R)) (x.θ.boundary.symmetry.mate (B.V s k v)) =
          x.θ.boundary.symmetry.mate (B.V s k v) := by
  obtain ⟨D, hD, hQ⟩ := labDialBank_stockEnergyCutoff B
  exact ⟨D, hD, hQ, M.columns_energyCutoff_at_radius B hB hQ hradius⟩

end QG.Scalar.Laboratory
