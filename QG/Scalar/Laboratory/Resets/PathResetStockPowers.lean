import QG.Scalar.Laboratory.Resets.PathResetUniformPowers
import QG.Scalar.Laboratory.Resets.PathResetDyadicFrame
import QG.Scalar.Laboratory.Resets.PathResetSelectedPowers
import QG.Scalar.Laboratory.Paths.PathOpeningGraph
import QG.Scalar.Laboratory.Paths.PathStoredSplitEquality

/-! All joint moments on the comoving field reduction of the original paid reset. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Recognition Records Witness Oscillator Approximation
open Geometry.PriorGaussian
open private pathSlotIndex from QG.Scalar.Laboratory.Paths.PathPacket
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber

variable {c : Constants} {x : Realized c} {f : Factors x}
    {w : Field x} {l : Layout} {r : ℝ} {R : Reset l r c}

private theorem sameResetStock (P : PathPaidReset w R) {L : ℝ} (p : 8 < L)
    {K : Hilbert} (F : Split pathMemory K x.H)
    (hF : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b)) :
    Reduced P.J₀.left.pull (pathStored_of_field_split w R F P.J₀ hF).blank (P.stock L p) := by
  have heq := pathStored_eq_of_resetWeyls w R (P.F L p) F P.J₀ (P.fieldWeyl L p) hF
  intro Q
  exact (P.reduced L p Q).trans (congrArg
    (fun s : Canonical.Paths.Stored w R L => s.blank.read (s.J.left.pull Q)) heq)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original comoving blank has uniformly bounded joint moments at
every integer order. The adapted dyadic presentation gives the same
stored reset by the physical four-plane Weyls on the fixed join. -/
theorem PathPaidReset.uniformBlankMoments
    (P : PathPaidReset w R) (hf : Assigned x f)
    (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hS : x.F = S.fock c.hbar)
    (d : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (L : ℝ) (p : 8 < L), ScalarModel.moment (S.jointEnergy c.hbar 1)
      (inFrame ((S.scaling L).trans x.J).symm (P.stock L p)) (2 * (d : ℝ)) ≤
        ENNReal.ofReal B := by
  obtain ⟨b₀, band, U, M₀, m, hb, hDim, hU, hM₀, hspan, hhead⟩ := pathReset_dyadicFrame R
  let : FiniteDimensional ℝ M₀ := hDim
  let b := whiteBasisMove b₀ U
  obtain ⟨K₀, K₁, F, v, e₀, M, i, C, D, Q, hM, _, hVac, hF, hCv, hCw, hDv, hDw, hQ, hPhys⟩ :=
    pathReset_physicalHead w R A S e b m hc P.J₀ hspan
  let V : Unitary (oscillatorSpace m) (oscillatorSpace m) :=
    ((quadraticPhase (-1) M).symm.trans (linearChange e₀)).trans
      (resetCoordinateExchange m (one_ne_zero : (1 : ℝ) ≠ 0))
  let axes := pathSlotIndex.toEmbedding.trans i
  let θ := Canonical.Gate.resetEndpoint ∘ pathSlotIndex
  let W := resetSelectedHead C V axes θ
  have hW (q : ℕ) : ∃ G ≥ (0 : ℝ), ∀ {u y},
      Graph (numberOp one_pos (coordinateId (m+4)) q) u y →
        ∃ z, Graph (numberOp one_pos (coordinateId (m+4)) q) (W u) z ∧ ‖z‖ ≤ G * ‖y‖ := by
    obtain ⟨G, hG, hθ⟩ := pathResetSelectedHead_numberPowers C hCv hCw e₀ M hM axes q
    exact ⟨G, hG, hθ θ⟩
  obtain ⟨B, hB, hBound⟩ := pathResetSandwichFinite_uniformPowers S R b₀ band hb U M₀ hU hM₀
    m hhead F v hVac hF P.J₀ C hCv hCw Q hQ (-1 / c.hbar) W hW d
  refine ⟨B, hB, fun L p => ?_⟩
  have hL : 0 < L := by linarith
  obtain ⟨E, he, hRot⟩ := hPhys L hL
  apply pathReset_comovingBlank_moment_le_of_sandwich hf w R S hS A b m hL E P.J₀ D
    he hDw hDv (P.stock L p) (sameResetStock P p E he) d hB
  dsimp only
  intro k
  rw [hRot Canonical.Gate.resetEndpoint]
  exact hBound A hL (by linarith) k

/-- Supply all powers needed by the opening graph on each perturbed path. -/
theorem PathPaidReset.blankMoments_of_assigned
    (P : PathPaidReset w R) (hf : Assigned x f)
    (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hS : x.F = S.fock c.hbar) :
    P.blankMoments S := by
  intro d α hα
  obtain ⟨B, _, hB⟩ := P.uniformBlankMoments hf S A e hc hS d
  filter_upwards [(tendsto_rpow_atTop hα).eventually_ge_atTop B] with L hL p
  exact (hB L p).trans (ENNReal.ofReal_le_ofReal hL)

end QG.Scalar.Laboratory
