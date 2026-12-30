
import QG.Scalar.Laboratory.Paths.PathUniformCutNumber
import QG.Scalar.Laboratory.Resets.PathResetPhysicalHead
import QG.Scalar.Laboratory.Resets.PathResetUniformMass

/-! Uniform cut number of all returned controls of the exact stored encoding. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Recognition Witness Records Geometry.PriorGaussian
open private pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the same selected head, memory join and stored blank as the
physical reset, the capped number charge is bounded uniformly in both
turn fractions, every logical input path and every positive cap. -/
theorem pathReset_fractionalCutNumberFamily {c : Constants} {x : Realized c}
    {f : Factors x} (hf : Assigned x f) {l : Layout} {r : ℝ} {Y : Hilbert}
    (w : Field x) (R : Reset l r c) (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hS : x.F = S.fock c.hbar)
    (J : Split x.H pathMemory Y) :
    ∃ (K : Hilbert) (D : Split pathMemory pathMemory (oscillatorSpace (4+4))) (B : ℝ),
      0 ≤ B ∧ D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4) ∧
      (∀ q p u v : Coord 4,
        D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v))) ∧
      ∀ L : ℝ, 8 < L → ∃ (F : Split pathMemory K x.H)
        (hF : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) = unitaryOp (displacement w R L a b)),
        let s := pathStored_of_field_split w R F J hF
        ∀ (t : Bool → ℝ) (i : Path) (d : ℝ), 0 < d →
          let T := pullOp x.J.symm (x.F.number.bounded (cost d))
          (∑ a : Path, let M := Canonical.Paths.encoding s t i a
            (s.blank.read (M.adjoint * s.J.left.pull T * M)).re) ≤ B * L ^ 2 := by
  obtain ⟨b,m,_,N,_,hspan,_,_,_,hN,_,hMass⟩ := pathReset_uniformPhysicalMasses R
  obtain ⟨K₀,K₁,F,v,e₀,M,i,C,D,Q,hM,_,hVac,hF,hCv,hCw,hDv,hDw,hQ,hPhysical⟩ :=
    pathReset_physicalHead w R A S e b m hc J hspan
  let V : Unitary (oscillatorSpace m) (oscillatorSpace m) :=
    ((quadraticPhase (-1) M).symm.trans (linearChange e₀)).trans
      (resetCoordinateExchange m (one_ne_zero : (1 : ℝ) ≠ 0))
  let axes := pathSlotIndex.toEmbedding.trans i
  let Rθ := resetSelectedHead C V axes (Canonical.Gate.resetEndpoint ∘ pathSlotIndex)
  obtain ⟨A₁,B₁,hA₁,hB₁,hV,hVi⟩ := resetCoordinateChart_firstNumberGraphs e₀ M hM
  let G := (B₁+1) * (A₁+1)
  let t := -1 / c.hbar
  obtain ⟨p,hp⟩ := pathPacketNumber_graph R
  let B := pathResetCutNumberBound (m := m) R b p t G N
  have hUniform (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) :=
    pathResetLoadedSandwichFinite_uniformCutNumber S b F v hVac hF J C hCv hCw Q hQ
      (fun j => (hspan j).2.2) A hL hL₁ R p hp Rθ (show 0 ≤ G by dsimp [G]; positivity) hN
      (fun {_ _} h => resetSelectedHead_firstNumberGraph C hCv hCw V axes
        (zero_le_one.trans hA₁) (zero_le_one.trans hB₁) hV hVi (Canonical.Gate.resetEndpoint ∘ pathSlotIndex) h)
      (fun n => (hMass A hL hL₁ t n).1.trans (div_le_self hN hL₁))
  have hB : 0 ≤ B := (hUniform 1 one_pos le_rfl).1
  refine ⟨K₁,D,B,hB,hDv,hDw,fun L hL₈ => ?_⟩
  have hL : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  obtain ⟨Ephys,hW,hRot⟩ := hPhysical L hL
  refine ⟨Ephys,hW,?_⟩
  let s := pathStored_of_field_split w R Ephys J hW
  have hCaps := pathReset_loadedNumberCap_of_sandwich hf w R hL S hS A e b m hc
    (fun j => (hspan j).1) Ephys J D hW hDw hDv (B := B) (by
      dsimp only
      intro i d hd
      rw [hRot Canonical.Gate.resetEndpoint, hS]
      exact (hUniform L hL hL₁).2 i d hd.le)
  exact pathEncoding_cutNumber_le_of_loaded s hL₈ hCaps

end QG.Scalar.Laboratory
