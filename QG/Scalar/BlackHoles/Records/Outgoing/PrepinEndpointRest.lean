import QG.Scalar.BlackHoles.Records.Outgoing.PrepinWaitOrdinary

/-! The stationary registered rest factor and the exact phase-separated
comparison at the receipt-to-receiver endpoint. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Recognition Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank
open QG.Canonical.BodyLaunch QG.Canonical.OldExchange

open private placedSplit from QG.Scalar.BlackHoles.Records.Outgoing.InstalledPinControl

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private def prepinZeroOld (Q : Plan M A i h d ε C δ) : OldString Q.radiation :=
  fun j => ⟨0, Q.tape.positive j.val⟩

private theorem prepinZeroOld_memory (V : Run Q r) (q : ℝ) :
    V.oldReceipt.memory q (ket (prepinZeroOld Q)) =
      V.oldReceipt.guides.split.pair V.oldReceipt.guides.oldFock.vacuum
        V.oldReceipt.guides.freshFock.vacuum := by
  obtain ⟨v, hv, h⟩ := V.oldReceipt.memoryCode q
  have he := h (prepinZeroOld Q)
  simp only [prepinZeroOld, ite_self, Finset.sum_const_zero] at he
  rw [← hv]
  exact he

private theorem prepinEigenZero_forward {K : Hilbert} {S : Spectrum K}
    {u : K.E} (h : S.P {0} u = u) (s : ℝ) :
    S.bounded (forward 1 s) u = u := by
  have he := (QG.Spectral.eigenLaw S 0 u).mp ((QG.Spectral.eigenProjection S 0 u).mpr h)
  refine (boundedCongr S (forwardBB 1 s) bbOne ?_).trans (boundedOne _ _)
  filter_upwards [he] with e he
  simp [he, forward]

/-- The rest state is stationary. The original registered blank is the
product of the literal guide vacuum at the origin and this rest vector.
Both the blank and the guide vacuum have zero charge in their own spectra. -/
theorem prepinRest_forward (V : Run Q r) (s : ℝ) :
    let J := V.pulses.joint.registers
    J.restCharge.bounded (forward 1 s) J.aux = J.aux := by
  let J := V.pulses.joint.registers
  let G := V.oldReceipt.guides
  let Z := V.commands.portBank
  let g := G.split.pair G.oldFock.vacuum G.freshFock.vacuum
  have hm : V.oldReceipt.memory (loadTime R) (ket (prepinZeroOld Q)) = g :=
    prepinZeroOld_memory V (loadTime R)
  have hv : V.oldReceipt.vacuum = J.other false true 0 0 J.aux :=
    V.receiptBlank.trans (V.pulses.joint.initial.trans (J.digits 0))
  have hblank : J.slots.V 0 (J.split.pair g J.aux) = Z.blank := by
    apply (Z.sector false true 0).injective
    rw [J.same, ← hv, Z.stock, V.oldReceipt.stock]
    exact congrArg (fun g => V.line.system.pair g V.oldReceipt.vacuum) hm.symm
  have hfree := J.freeSlots s false true 0 0 g J.aux
  rw [hblank, prepinEigenZero_forward Z.blankPrice s, prepinEigenZero_forward G.origin s,
    ← hblank] at hfree
  have hp := (J.slots.V 0).injective hfree
  change J.split.pair g J.aux = J.split.pair g (J.restCharge.bounded (forward 1 s) J.aux) at hp
  have hn : ‖g‖ = 1 := by
    rw [← hm, LinearIsometry.norm_map, ket,
      (EuclideanSpace.basisFun (OldString Q.radiation) ℂ).norm_eq_one]
  have hz : J.split.pair g (J.restCharge.bounded (forward 1 s) J.aux - J.aux) = 0 := by
    let L := pairWith (swapLegs J.split) g
    change L (J.restCharge.bounded (forward 1 s) J.aux - J.aux) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hp.symm
  have hd := congrArg norm hz
  rw [pairNorm, hn, one_mul, norm_zero, norm_eq_zero, sub_eq_zero] at hd
  exact hd

theorem prepinRest_bareGraph (V : Run Q r) :
    let J := V.pulses.joint.registers
    Graph J.restCharge.operator J.aux 0 := by
  intro J
  apply (spectral_forward_hasDerivAt_zero_iff _ _ _).mp
  have hw (s : ℝ) : J.restCharge.bounded (forward 1 s) J.aux = J.aux := prepinRest_forward V s
  simp only [hw, smul_zero]
  exact hasDerivAt_const 0 _

/-- Only the physical old-guide input charge is needed in the
old-stock graph. The original occupied rest factor contributes zero. -/
theorem prepinOldStock_graph_of_guide (V : Run Q r) (q : ℝ) (u : (Dits Q.load.old).E)
    {g' : V.line.guides.E}
    (hg : Graph V.line.charge.operator (V.oldReceipt.memory q (V.inverse.oldInput u)) g') :
    let J := V.pulses.joint.registers
    Graph V.commands.portBank.spectatorCharge.operator (V.oldStock q u)
      (J.slots.V 0 (J.split.pair g' J.aux)) := by
  intro J
  have he := prepinOldStock_graph V q u hg (prepinRest_bareGraph V)
  dsimp only at he
  let L := pairWith (swapLegs J.split) (V.oldReceipt.memory q (V.inverse.oldInput u))
  have hz : J.split.pair (V.oldReceipt.memory q (V.inverse.oldInput u)) 0 = 0 := L.map_zero
  rw [hz, add_zero] at he
  exact he

/-- The entire registered rest factor is exactly the original one after
the receipt. The old guide, field, and rotor keep their physical dates,
and the loan supplies its exact scalar phase. -/
theorem prepinReceipt_free_stationaryRest (V : Run Q r) (q ρ : ℝ)
    (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    let a := V.commands.guides.last
    let s := q - a
    let field := x.J (Q.load.frame.divide.pair V.oldReceipt.empty
      (V.commands.row.bodyAt a ρ v))
    Q.base.kit.free (c.length * s) (oldReceiptOrbit V ρ (Q.load.split.pair u v) a) =
      forward 1 s (loan d.ζ R) • placedRotorWait Q.base s
        (placed Q.base (x.wait (c.length * s) field)
          (V.commands.portBank.sector false true 0 (V.oldStock (q - ρ) u)) Q.base.frame.initial) := by
  dsimp only
  rw [prepinReceipt_free, prepinRest_forward]
  rfl

end QG.Scalar.Records
