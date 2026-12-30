import QG.Scalar.Dynamics.Radiation.Shares.BroadSquarePrice

/-! The two slabs and two boundary windows in inverse order. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {c : Constants}

set_option quotPrecheck false in
local notation "Sq" => (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors

variable {U V U' V' : Auto} {a b r R S ε δ : ℝ}

private theorem broad_square_chain (h : BroadSquareBand c a b r R ε U V)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (k : ∀ v : completedHilbert.E, (base c).F.energy.P (Icc (a/2) (2*b)) v = v →
      (Sq).P (Iic R) v = v → BroadSquarePrice c S δ U' V' v) :
    ∀ v : completedHilbert.E, (base c).F.energy.P (Icc a b) v = v →
      (Sq).P (Iic r) v = v → BroadSquarePrice c S (3*ε+δ) (U.trans U') (V.trans V') v := by
  intro v hv hSq
  obtain ⟨hU,hP⟩ := h v hv hSq
  apply hP.trans hε hδ
  refine k _ ?_ (outer_projection_of_subset (Sq) measurableSet_Iic measurableSet_Iic Subset.rfl _)
  exact (DFunLike.congr_fun (broad_square_energy_commute measurableSet_Icc R).eq.symm (U v)).trans
    (congrArg ((Sq).P (Iic R)) hU)

/-- Pass the unmasked column through each successive projection.
Only the final difference is needed in the laboratory frame. -/
theorem broad_square_four {U₁ U₂ U₃ U₄ V₁ V₂ V₃ V₄ : Auto} {r₁ r₂ r₃ r₄ : ℝ}
    (hε : 0 ≤ ε) (h₁ : BroadSquareBand c a b r r₁ ε U₁ V₁)
    (h₂ : BroadSquareBand c (a/2) (2*b) r₁ r₂ (13*ε) U₂ V₂)
    (h₃ : BroadSquareBand c (a/2/2) (2*(2*b)) r₂ r₃ ε U₃ V₃)
    (h₄ : BroadSquareBand c (a/2/2/2) (2*(2*(2*b))) r₃ r₄ (13*ε) U₄ V₄)
    (v : completedHilbert.E) (hv : (base c).F.energy.P (Icc a b) v = v)
    (hSq : (Sq).P (Iic r) v = v) :
    ‖((U₁.trans U₂).trans (U₃.trans U₄)) v - ((V₁.trans V₂).trans (V₃.trans V₄)) v‖ ≤
      (58*ε)*‖v‖ := by
  have h : 0 ≤ 13*ε := by positivity
  have hTail := broad_square_chain h₂ h (show 0 ≤ 3*ε+13*ε by positivity)
    (fun _ he hs => h₃.next h₄ hε h he hs)
  have hAll := broad_square_chain h₁ hε (by positivity) hTail v hv hSq
  exact hAll.1.trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
