import QG.Boson.Boundary
import QG.Boson.SmoothCut
import QG.Spectral.Forms
import QG.Witness.Core

/-! The field at the cut, its laws on the boundary and the power-core statement used with
the two prescribed maps. -/

noncomputable section
namespace QG.Boson
open ScalarModel Construction

namespace Shear
variable {H : Hilbert} {c : Constants} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

theorem power_core {A : Spectrum H} (ha : PowerScale S c.hbar A) :
    Witness.PowerCore A (fun z => (a.cutField S b).W z S.vac) := by
  intro p hp
  refine ⟨(a.smooth_displaced b ha).mem_power ha.nonnegative p, fun v ε he => ?_⟩
  obtain ⟨w, hw, hd⟩ := a.cut_dense S b (ha.core hp) v ε he
  exact ⟨w, hw, (sq_lt_sq₀ (norm_nonneg _) he.le).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hd)⟩

theorem displaced (z : Label) : (a.cutField S b).W z S.vac ∈ (S.fock c.hbar).energy.root.domain := by
  have ha := S.energyScale c.quantum
  rw [← QG.Spectral.halfPowerDomain ha.nonnegative]
  exact (a.smooth_displaced b ha).mem_power ha.nonnegative _ z

def laws : CutLaws (a.boundary S b) where
  field := a.field S b
  spectral z := (a.stone S b z).1
  vacuum := a.field_vacuum S b
  zero := a.cut_zero S b
  inverse := a.cut_inverse S b
  weyl := a.W_label S b
  strong := a.strong S b
  commutant := a.W_commutant S b
  displaced := a.displaced S b
  dense := a.cut_dense S b (S.energy_root_core c.quantum)

def continuum : Continuum c.hbar :=
  elementaryContinuum (freeOrbit (S.fock c.hbar) c.quantum) (a.laws S b)

end Shear

def laws (c : Constants) : CutLaws (boundary c) :=
  (lateShear c).laws completedSectors whiteBasis

def continuum (c : Constants) : Continuum c.hbar :=
  elementaryContinuum (orbit c) (laws c)

theorem powerCore (c : Constants) :
    Witness.PowerCore (fock c.hbar).energy (fun z => (cut c).W z (fock c.hbar).o) :=
  (lateShear c).power_core completedSectors whiteBasis (completedSectors.energyScale c.quantum)

theorem jointPowerCore (c : Constants) {s : ℝ} (hs : 0 ≤ s) :
    Witness.PowerCore (completedSectors.jointEnergy c.hbar s)
      (fun z => (cut c).W z (fock c.hbar).o) :=
  (lateShear c).power_core completedSectors whiteBasis (completedSectors.jointScale c.quantum hs)

end QG.Boson
