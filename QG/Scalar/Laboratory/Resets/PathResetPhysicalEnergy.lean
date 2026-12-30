import QG.Scalar.Laboratory.Resets.PathResetUniformCutEnergy
import QG.Scalar.Laboratory.Resets.PathResetPhysicalHead
import QG.Scalar.Laboratory.Resets.PathResetUniformMass
import QG.Scalar.Laboratory.Resets.PathResetCutSandwich

/-! The reached reset marginal pays the physical inverse-scale energy. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Boson Recognition Records
open Geometry.PriorGaussian
open private pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the assigned realization, the very same reset split implements the
native displacement Weyls and bounds the field energy of every reached
angle on the fixed installed packet. The head, memory joins, spectator
type, and bound are selected before the scale. The physical price uses
the registered comparison of the original true and cut energy forms. -/
theorem pathReset_physicalEnergy {c : Constants} {x : Realized c}
    {f : Factors x} (hf : Assigned x f) {l : Layout} {r : ℝ} {Y : Hilbert}
    (w : Field x) (R : Reset l r c) (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hS : x.F = S.fock c.hbar)
    (J : Split x.H pathMemory Y) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ a, ENNReal.ofReal a ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ a, ENNReal.ofReal a ∂x.F.energy.law v)) :
    ∃ (K : Hilbert) (D : Split pathMemory pathMemory (oscillatorSpace (4+4))) (B : ℝ),
      0 ≤ B ∧ D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4) ∧
      (∀ q p u v : Coord 4,
        D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (4+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v))) ∧
      ∀ L : ℝ, 1 ≤ L → ∃ F : Split pathMemory K x.H,
        (∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (displacement w R L a b)) ∧
        ∀ (θ : Paths.Slot → ℝ) (ρ : State x.H),
          Reduced (pullOp (pathPhysicalRotation F J D θ) ∘ J.left.pull) (pathResetStart R J) ρ →
          (inFrame (x.J.symm.trans (x.F.scaling L).symm) ρ).mean x.F.energy ≤ ENNReal.ofReal B ∧
            MeanBound ρ x.D.energy (C₀ * B / L) := by
  obtain ⟨b,m,_,U,K,hspan,he,_,_,hU,hK,hMass⟩ := pathReset_uniformPhysicalMasses R
  obtain ⟨K₀,K₁,F,v,e₀,M,i,C,D,Q,hM,_,hVac,hF,hCv,hCw,hDv,hDw,hQ,hPhysical⟩ :=
    pathReset_physicalHead w R A S e b m hc J hspan
  let V : Unitary (oscillatorSpace m) (oscillatorSpace m) :=
    ((quadraticPhase (-1) M).symm.trans (linearChange e₀)).trans
      (resetCoordinateExchange m (one_ne_zero : (1 : ℝ) ≠ 0))
  let axes := pathSlotIndex.toEmbedding.trans i
  let Rθ (θ : Paths.Slot → ℝ) := resetSelectedHead C V axes (θ ∘ pathSlotIndex)
  obtain ⟨A₁,B₁,hA₁,hB₁,hV,hVi⟩ := resetCoordinateChart_firstNumberGraphs e₀ M hM
  let G := (B₁+1) * (A₁+1)
  let t := -1 / c.hbar
  obtain ⟨p,hp⟩ := pathPacketNumber_graph R
  let B := pathResetUniformCutBound R b m p t G (t ^ 2 * K) U
  have ha := (Boson.freeOrbit (S.fock c.hbar) c.quantum).positive
  have hUniform (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) :=
    pathResetSandwichFinite_uniformCutEnergy S b F v hVac hF J C hCv hCw Q hQ ha he A hL t R p hp Rθ
      (hG := show 0 ≤ G by dsimp only [G]; positivity) (show 0 ≤ t ^ 2 * K by positivity)
      (fun θ {_ _} h => resetSelectedHead_firstNumberGraph C hCv hCw V axes
        (zero_le_one.trans hA₁) (zero_le_one.trans hB₁) hV hVi (θ ∘ pathSlotIndex) h)
      (fun n => let h := hMass A hL hL₁ t n
        ⟨h.2.trans (div_le_self (by positivity) hL₁), h.1.trans (div_le_self hU hL₁)⟩)
  have hB : 0 ≤ B := (hUniform 1 one_pos le_rfl).1
  refine ⟨K₁,D,B,hB,hDv,hDw,fun L hL₁ => ?_⟩
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  obtain ⟨Ephys,hW,hRot⟩ := hPhysical L hL
  refine ⟨Ephys,hW,fun θ ρ hρ => ?_⟩
  have hCut := pathReset_cutMean_of_sandwich hf hL S hS A b m R Ephys J D θ ρ hρ (B := B) (by
    dsimp only
    intro d hd
    rw [hRot θ, hS]
    exact (hUniform L hL hL₁).2 θ d hd.le)
  exact ⟨hCut,physicalMeanBound_of_cut S hS hL hB hC₀ form ρ hCut⟩

end QG.Scalar.Laboratory
