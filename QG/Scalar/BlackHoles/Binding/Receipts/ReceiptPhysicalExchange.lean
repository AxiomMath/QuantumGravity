import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptWickIntertwining
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMemoryRead

/-! The physical joint receipt interchanges the tested Weyl groups with memory. -/

noncomputable section

open Filter
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body QG.ScalarModel.Null QG.Boson QG.Recognition QG.Witness

namespace QG.Scalar.Binding.ReceiptPhysicalExchange

open ReceiptOrdinaryExchange (fieldDisplacement memoryCoherent memoryDisplacement memoryCoherent_unique)
open ReceiptWhiteProjection (whiteSpan)
open private packetSum packetSum_single from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptOrdinaryExchange
open private swapBasis from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFreeCharge
open private swapBasis_apply from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptMemoryRead
open private liftPhaseAdjoint from QG.Canonical.BlackHoles.ExchangeAdmission

variable {c : Constants} {x : Realized c} {F : Barrier} {s : Span F}
  {R T a₀ a₁ : ℝ} {L : Catch s R T a₀ a₁} {H : Harmonics} (W : Swap x H L)

/-- The physical exchange on the entire field–memory Hilbert space,
before restriction to an input with memory in its vacuum. -/
def physicalSwap : Op W.kit.H :=
  W.kit.split.left.pull (unitaryOp W.phase) * unitaryOp W.W *
    W.kit.split.left.pull (unitaryOp W.phase.symm)

theorem physicalSwap_start (v : x.H.E) : physicalSwap W (W.start v) = W.finish true v := by
  simp only [physicalSwap, Swap.finish, ite_true, liftPhaseAdjoint, mul_apply_eq_comp]
  rfl

/-- Cut displacement transported to the same field leg as the ordinary swap. -/
def cutDisplacement (A : Shear c) (S : Sectors x.H) (basis : WhiteBasis) (g : Amp) :
    Unitary x.H x.H := (x.J.symm.trans (A.W S basis g)).trans x.J

private theorem memory_eq (z : Fin L.count → ℂ) :
    W.mem z = memoryCoherent (swapBasis W) z := by
  apply memoryCoherent_unique
  intro n
  rw [swapBasis_apply, W.coherent]

private theorem ordinary_exchange (hR : 0 < R) (z : Fin L.count → ℂ) :
    unitaryOp W.W * W.kit.split.left.pull (unitaryOp
      (fieldDisplacement x (packetSum (L.packet c H) z))) =
    W.kit.split.right.pull (unitaryOp (memoryDisplacement (swapBasis W) z)) * unitaryOp W.W := by
  have he (f : Amp) (hf : Amplitude f) (y : Fin L.count → ℂ) :
      let h := fun i => pairAmp (L.packet c H i) f
      let restore := f + ∑ i, (y i - h i) • L.packet c H i
      W.W (W.kit.split.pair (x.J (x.F.expVec f)) (memoryCoherent (swapBasis W) y)) =
        W.kit.split.pair (x.J (x.F.expVec restore)) (memoryCoherent (swapBasis W) h) := by
    simp only [← memory_eq W]
    exact W.exchange f hf y
  exact ReceiptOrdinaryExchange.exchange_displacement W.kit.split (swapBasis W)
    (L.packet c H) (ReceiptFrame.packet_valid L c H hR) (ReceiptFrame.packet_pair L c H hR)
      W.W he z

/-- The physical receipt carries every tested cut Weyl displacement to
exactly the corresponding memory displacement on the full joint space. -/
theorem exchanges_cut_displacement (A : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hCut : x.θ.boundary.cut.cut = A.cut)
    (hBasis : x.θ.boundary.cut.basis = Boson.frame basis)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint basis n)
    (hR : 0 < R) (hP : W.P = ReceiptWhiteProjection.project L c H hR)
    (z : Fin L.count → ℂ) :
    physicalSwap W * W.kit.split.left.pull (unitaryOp
      (cutDisplacement A S basis (∑ i, z i • L.packet c H i))) =
    W.kit.split.right.pull (unitaryOp (memoryDisplacement (swapBasis W) z)) * physicalSwap W := by
  let g := packetSum (L.packet c H) z
  obtain ⟨hg, hs⟩ := ReceiptWickIntertwining.packetSum_shift_mem L H hR z
  let D := fieldDisplacement x g
  let P := cutDisplacement A S basis g
  let Q := W.kit.split.left.pull (unitaryOp W.phase)
  let Q' := W.kit.split.left.pull (unitaryOp W.phase.symm)
  let M := W.kit.split.right.pull (unitaryOp (memoryDisplacement (swapBasis W) z))
  let Od := W.kit.split.left.pull (unitaryOp D)
  let Ph := W.kit.split.left.pull (unitaryOp P)
  have hField (v : x.H.E) : W.phase.symm (P v) = D (W.phase.symm v) := by
    have he := ReceiptWickIntertwining.swap_phase_conjugates A basis S hCut hBasis hJoint
      hR W hP hg hs v
    have hD (w : x.H.E) : D w = x.J (S.displacement g (ordinary x w)) := by
      simp only [D, fieldDisplacement, LinearIsometryEquiv.trans_apply, hF]
      rfl
    rw [hD]
    exact (W.phase.symm_apply_eq.mpr he.symm)
  have hPhase : Q' * Ph = Od * Q' := by
    apply onTotal (pairTotal W.kit.split)
    rintro ⟨v, m⟩
    simp only [Q', Ph, Od, mul_apply_eq_comp, W.kit.split.first]
    exact congrArg (fun v => W.kit.split.pair v m) (hField v)
  have hOrd : unitaryOp W.W * Od = M * unitaryOp W.W := ordinary_exchange W hR z
  have hComm : Q * M = M * Q := (QG.Scalar.Records.split_commute W.kit.split _ _).eq
  change (Q * unitaryOp W.W * Q') * Ph = M * (Q * unitaryOp W.W * Q')
  calc
    _ = Q * (unitaryOp W.W * (Q' * Ph)) := by rw [mul_assoc, mul_assoc]
    _ = Q * (unitaryOp W.W * Od) * Q' := by rw [hPhase, mul_assoc, mul_assoc]
    _ = _ := by
      rw [hOrd, ← mul_assoc Q M, hComm]
      simp only [mul_assoc]

/-- Both real quadrature groups are transferred on the same physical
joint operator and at the same equipment address. -/
theorem exchanges_cut_quadratures (A : Shear c) (S : Sectors x.H) (basis : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hCut : x.θ.boundary.cut.cut = A.cut)
    (hBasis : x.θ.boundary.cut.basis = Boson.frame basis)
    (hJoint : ∀ n, x.θ.boundary.cut.joint n = S.joint basis n)
    (hR : 0 < R) (hP : W.P = ReceiptWhiteProjection.project L c H hR)
    (i : Fin L.count) (p : Bool) (t : ℝ) :
    let a : ℂ := if p then -(Real.sqrt 2 : ℂ)⁻¹ else Complex.I / Real.sqrt 2
    let axis := if p then Canonical.InstalledSupply.modeP (L.packet c H i)
      else Canonical.InstalledSupply.modeQ (L.packet c H i)
    physicalSwap W * W.kit.split.left.pull (unitaryOp
      (cutDisplacement A S basis (t • axis))) =
    W.kit.split.right.pull (unitaryOp (memoryDisplacement (swapBasis W)
      (Pi.single i ((t : ℂ) * a)))) * physicalSwap W := by
  dsimp only
  let a : ℂ := if p then -(Real.sqrt 2 : ℂ)⁻¹ else Complex.I / Real.sqrt 2
  have hAxis : (if p then Canonical.InstalledSupply.modeP (L.packet c H i)
      else Canonical.InstalledSupply.modeQ (L.packet c H i)) = a • L.packet c H i := by
    cases p <;> rfl
  have h := exchanges_cut_displacement W A S basis hF hCut hBasis hJoint hR hP
    (Pi.single i ((t : ℂ) * a))
  change physicalSwap W * W.kit.split.left.pull (unitaryOp
    (cutDisplacement A S basis (packetSum (L.packet c H) (Pi.single i ((t : ℂ) * a))))) = _ at h
  rw [packetSum_single] at h
  rw [hAxis, ← Complex.coe_smul, smul_smul]
  exact h

end QG.Scalar.Binding.ReceiptPhysicalExchange
