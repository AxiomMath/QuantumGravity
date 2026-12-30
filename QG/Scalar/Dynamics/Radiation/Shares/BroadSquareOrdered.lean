import QG.Scalar.Integration.LocalTests.RegisteredColourPair
import QG.Scalar.Dynamics.Radiation.Shares.BroadSquareChain
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadInstalledPrice

/-! Comparison of the ordered inverse products on a broad energy band. -/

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

/-- Four disjoint partitions, with eight signed interval evolutions
along each column through the ordered pair. -/
theorem broad_square_ordered {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T T' : Bool → ℕ → Op completedHilbert} {C B a b q ε : ℝ} {U V : Auto}
    (left : Ordered c s visible first stage K near T C B U)
    (right : Ordered c s visible first stage K near T' C B V)
    (hB : 0 < B) (ha : B ≤ a/8) (hb : 0 ≤ b) (hq : 0 < q) (hε : 0 ≤ ε)
    (hRows : ∀ d ∈ Icc (a/8) (8*b), ∀ w ∈ Icc q (128*q), ∀ i : Bool,
      BroadIntervalPrice c s visible first stage (K i) near (T i) (T' i) C d w ε)
    (v : completedHilbert.E) (hv : (base c).F.energy.P (Icc a b) v = v)
    (hSq : (Sq).P (Iic q) v = v) : ‖U.symm v - V.symm v‖ ≤ (58*ε)*‖v‖ := by
  obtain ⟨U₀,U₁,rfl,hU₀,hU₁⟩ := left
  obtain ⟨V₀,V₁,rfl,hV₀,hV₁⟩ := right
  obtain ⟨A,B',E,F,hA,hE,h₁,h₂⟩ := broad_installed_price hU₁ hV₁ hB
    (show B ≤ a/2 by linarith) hb hq hε (fun d hd w hw =>
      hRows d ⟨by linarith only [hB,ha,hd.1],by linarith only [hb,hd.2]⟩
        w ⟨hw.1,by linarith only [hq,hw.2]⟩ true)
  obtain ⟨C',D,G,H,hC,hG,h₃,h₄⟩ := broad_installed_price hU₀ hV₀ hB
    (show B ≤ a/2/2/2 by linarith only [ha]) (show 0 ≤ 2*(2*b) by positivity)
    (show 0 < 16*q by positivity) hε (fun d hd w hw =>
      hRows d ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
        w ⟨by linarith only [hq,hw.1],by linarith only [hw.2]⟩ false)
  rw [LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.symm_trans,hA,hE,hC,hG]
  exact broad_square_four hε h₁ h₂ h₃ h₄ v hv hSq

end QG.Scalar.Dynamics.Radiation
