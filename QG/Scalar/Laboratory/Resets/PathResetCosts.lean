import QG.Scalar.Laboratory.Resets.PathResetPhysicalEnergy

/-! The physical four-plane reset and its field blank price on one stored family. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Boson Recognition Records Witness
open QG.Canonical

section FixedScale

variable {c : Constants} {x : Realized c} {l : Layout} {r L : ℝ}
    (w : Field x) (R : Reset l r c) {K Y : Hilbert}
    (F : Split pathMemory K x.H) (J₀ : Split x.H pathMemory Y)
    (D : Split pathMemory pathMemory (oscillatorSpace (4+4)))
    (he : ∀ a b, F.left.pull (unitaryOp (pathMemoryWeyl a b)) =
      unitaryOp (displacement w R L a b))
    (hD : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (hDv : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))

include hD hDv in
/-- The actual reached marginals price the canonical all-angle reset and the
field reduction of its exact endpoint blank. -/
theorem pathReset_costs_of_price {B : ℝ}
    (price : ∀ θ ∈ Gate.resetAngles, ∀ ρ : State x.H,
      Reduced (pullOp (pathPhysicalRotation F J₀ D θ) ∘ J₀.left.pull) (pathResetStart R J₀) ρ →
        MeanBound ρ x.D.energy (B/L)) :
    let s := pathStored_of_field_split w R F J₀ he
    Gate.MemoryReset s B ∧
      ∃ stock : State x.H, Reduced J₀.left.pull s.blank stock ∧ MeanBound stock x.D.energy (B/L) := by
  intro s
  let start := pathResetStart R J₀
  let U := pathPhysicalRotation F J₀ D
  let fresh := pathPacketState R
  have hEndpoint : Reduced (pullOp (U Gate.resetEndpoint)) start s.blank :=
    pathPhysicalRotation_endpoint w R F J₀ D he hD hDv
  have hProduct : productState s.J (Gate.resetVacuum x) fresh start := by
    intro P Q
    change Op pathMemory at Q
    change start.read (J₀.left.pull P * J₀.right.pull Q) =
      (Admission.ground x).read P * fresh.read Q
    rw [pathResetStart_reduced R J₀, (pathResetStart_fresh R J₀).2, Recognition.readScale, mul_comm]
  refine ⟨⟨pathStored_regularMemory w R F J₀ he, fresh, start, U, pathPacketState_read R,
    hProduct, fun v => (pathPhysicalRotation_continuous F J₀ D v).continuousOn,
    pathPhysicalRotation_zero F J₀ D, pathPhysicalRotation_fixes w R F J₀ D he,
    pathPhysicalRotation_weyl w R F J₀ D he hD, hEndpoint, ?_⟩, ?_⟩
  · intro θ hθ
    let channel := postChannel (Witness.rotation (U θ)) J₀.left
    obtain ⟨ρ, hρ⟩ := Witness.channelState channel start
    have hReached : Reduced (pullOp (U θ) ∘ J₀.left.pull) start ρ := by
      intro T
      rw [← hρ, postChannel_pull, Witness.rotationPull]
      rfl
    exact ⟨ρ, hReached, price θ hθ ρ hReached⟩
  · obtain ⟨stock, hStock⟩ := Witness.channelState J₀.left s.blank
    have hReduced : Reduced J₀.left.pull s.blank stock := fun T => (hStock T).symm
    have hReached : Reduced (pullOp (U Gate.resetEndpoint) ∘ J₀.left.pull) start stock :=
      fun T => (hReduced T).trans (hEndpoint (J₀.left.pull T))
    have hAngle : Gate.resetEndpoint ∈ Gate.resetAngles := by
      intro i
      change 0 ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ Real.pi / 2
      exact ⟨by positivity, le_rfl⟩
    exact ⟨stock, hReduced, price Gate.resetEndpoint hAngle stock hReached⟩

end FixedScale

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fix the old memory join, the doubled Weyl chart, the field splits and
their endpoint blanks before any wait or error sequence is selected. The two
prices are uniform in the scale and all four rotation angles. -/
theorem pathReset_memory_family {c : Constants} {x : Realized c}
    {f : Factors x} (hf : Assigned x f) {l : Layout} {r : ℝ}
    (w : Field x) (R : Reset l r c) (S : Sectors x.H) (A : Shear c) (e : WhiteBasis)
    (hc : x.θ.boundary = A.boundary S e) (hS : x.F = S.fock c.hbar)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (form : ∀ v : x.H.E, (∫⁻ a, ENNReal.ofReal a ∂x.D.energy.law (x.J v)) ≤
      ENNReal.ofReal C₀ * (∫⁻ a, ENNReal.ofReal a ∂x.F.energy.law v)) :
    ∃ (Y K : Hilbert) (J₀ : Split x.H pathMemory Y)
      (D : Split pathMemory pathMemory (oscillatorSpace (4+4))) (cutBound B : ℝ)
      (F : ∀ L > (8 : ℝ), Split pathMemory K x.H)
      (he : ∀ L p a b, (F L p).left.pull (unitaryOp (pathMemoryWeyl a b)) =
        unitaryOp (displacement w R L a b)),
      0 ≤ cutBound ∧ 0 < B ∧
      (∀ q p u v : Coord 4,
        D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v))) ∧
      D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4) ∧
      let s (L : ℝ) (p : 8 < L) := pathStored_of_field_split w R (F L p) J₀ (he L p)
      ∃ stock : ∀ L > (8 : ℝ), State x.H,
        ∀ L p, Gate.MemoryReset (s L p) B ∧
          Reduced J₀.left.pull (s L p).blank (stock L p) ∧
          MeanBound (stock L p) x.D.energy (B/L) ∧
          ∀ (θ : Paths.Slot → ℝ) (ρ : State x.H),
            Reduced (pullOp (pathPhysicalRotation (F L p) J₀ D θ) ∘ J₀.left.pull)
              (pathResetStart R J₀) ρ →
            (inFrame (x.J.symm.trans (x.F.scaling L).symm) ρ).mean x.F.energy ≤ ENNReal.ofReal cutBound ∧
              MeanBound ρ x.D.energy (B/L) := by
  obtain ⟨Y, ⟨J₀⟩⟩ := Witness.hasSplit x.H pathMemory
  obtain ⟨K, D, cutBound, hCut, hDv, hD, hPhys⟩ := pathReset_physicalEnergy hf w R S A e hc hS J₀ hC₀ form
  have hFamily (L : ℝ) (p : 8 < L) := hPhys L (show 1 ≤ L by linarith)
  choose F he hPrice using hFamily
  let B := 1 + C₀ * cutBound
  have hB : 0 < B := by dsimp [B]; positivity
  have hRaised (L : ℝ) (p : 8 < L) (θ : Paths.Slot → ℝ) (ρ : State x.H)
      (hρ : Reduced (pullOp (pathPhysicalRotation (F L p) J₀ D θ) ∘ J₀.left.pull)
        (pathResetStart R J₀) ρ) : MeanBound ρ x.D.energy (B/L) := by
    have hL : 0 < L := by linarith
    have hMono : C₀ * cutBound / L ≤ B/L :=
      div_le_div_of_nonneg_right (by dsimp [B]; linarith) hL.le
    exact ⟨(hPrice L p θ ρ hρ).2.1.trans (ENNReal.ofReal_le_ofReal hMono), div_nonneg hB.le hL.le⟩
  have hCosts (L : ℝ) (p : 8 < L) :=
    pathReset_costs_of_price w R (F L p) J₀ D (he L p) hD hDv
      (fun θ _ ρ hρ => hRaised L p θ ρ hρ)
  choose stock hStock hStockPrice using fun L p => (hCosts L p).2
  exact ⟨Y, K, J₀, D, cutBound, B, F, he, hCut, hB, hD, hDv, stock,
    fun L p => ⟨(hCosts L p).1, hStock L p, hStockPrice L p,
      fun θ ρ hρ => ⟨(hPrice L p θ ρ hρ).1, hRaised L p θ ρ hρ⟩⟩⟩

end QG.Scalar.Laboratory
