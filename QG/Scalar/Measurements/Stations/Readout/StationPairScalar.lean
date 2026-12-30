import QG.Scalar.Measurements.Stations.Readout.StationPairTest
import QG.Scalar.Measurements.Stations.Recovery.StationInnerStock
import QG.Scalar.Measurements.Stations.Readout.StationSharpMask
import QG.Scalar.Measurements.Stations.Recovery.StationBandClock

/-! On an accepted record, the aligned sharp pair test is scalar before outer encoding. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (ket_inner swapLegs)
open private stationLeft_mul stationPull_commute
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

private theorem pairScalar_right_mul {H K Y : Hilbert} (J : Split H K Y) (A B : Op K) :
    J.right.pull A * J.right.pull B = J.right.pull (A * B) :=
  stationLeft_mul (swapLegs J) A B

private theorem pairScalar_pull_adjoint {H : Hilbert} (u : Unitary H H) (A : Op H) :
    pullOp u A.adjoint = (pullOp u A).adjoint := by
  simpa only [rotationPull] using pullAdjoint (rotation u).toOperation A

/-- A multiplicative logical reading with the prescribed matrix entries acts
on the embedded vectors by the original logical operators. -/
private theorem pairScalar_intertwine {H K : Hilbert} (enter : Between H K)
    (G : Op H → Op K) (hOne : G 1 = 1)
    (hMul : ∀ A B, G (A * B) = G A * G B)
    (hAdj : ∀ A, G A.adjoint = (G A).adjoint)
    (hEntry : ∀ A v w, ⟪enter v, G A (enter w)⟫_ℂ = ⟪v,A w⟫_ℂ)
    (A : Op H) (v : H.E) :
    G A (enter v) = enter (A v) := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hImage : ⟪G A (enter v), G A (enter v)⟫_ℂ = ⟪A v,A v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← hAdj, ← mul_apply_eq_comp, ← hMul, hEntry,
      mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  have hCross : ⟪enter (A v), G A (enter v)⟫_ℂ = ⟪A v,A v⟫_ℂ := hEntry A (A v) v
  have hCross' : ⟪G A (enter v), enter (A v)⟫_ℂ = ⟪A v,A v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← hAdj, hEntry,
      ContinuousLinearMap.adjoint_inner_right]
  have hNorm : ⟪enter (A v), enter (A v)⟫_ℂ = ⟪A v,A v⟫_ℂ := by
    simpa only [hOne, one_apply_eq_self] using hEntry 1 (A v) (A v)
  simp only [inner_sub_left, inner_sub_right, hImage, hCross, hCross', hNorm, sub_self]

/-- A rank-one test reduces each matrix entry to the same scalar. -/
private theorem pairScalar_of_commute {H K : Hilbert} (enter : Between H K)
    (G : Op H → Op K) (O : Op K) (hAdj : ∀ A, G A.adjoint = (G A).adjoint)
    (hAct : ∀ A v, G A (enter v) = enter (A v)) (hComm : ∀ A, Commute O (G A))
    (z : H.E) (hz : ⟪z,z⟫_ℂ = 1) (v w : H.E) :
    ⟪enter v, O (enter w)⟫_ℂ = ⟪enter z, O (enter z)⟫_ℂ * ⟪v,w⟫_ℂ := by
  let A : Op H := outer w z
  have hAz : A z = w := by
    simp only [A, outer, InnerProductSpace.rankOne_apply, hz, one_smul]
  have hAv : A.adjoint v = ⟪w,v⟫_ℂ • z := by
    simp only [A, outer, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply]
  calc
    _ = ⟪enter v, O (G A (enter z))⟫_ℂ := by rw [hAct, hAz]
    _ = ⟪enter v, G A (O (enter z))⟫_ℂ :=
      congrArg (fun u : K.E => ⟪enter v,u⟫_ℂ) (DFunLike.congr_fun (hComm A).eq (enter z))
    _ = ⟪G A.adjoint (enter v), O (enter z)⟫_ℂ := by
      rw [hAdj, ContinuousLinearMap.adjoint_inner_left]
    _ = _ := by rw [hAct, hAv, map_smul, inner_smul_left, inner_conj_symm, mul_comm]

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)

local notation "Installed" => B.calibrated sh sectors basis hx

theorem pairScalar (y : B.idle.E) (hy : ‖y‖ = 1)
    {M Q R : Mask} (hQM : Q ⊆ M) (hQR : Disjoint Q R) (hR : R.card = 3)
    (F : StationColumnFactor (Installed).ports (stationPairIndex A.layout Q))
    (r : ↥T.records) (hPass : ¬D.vetoed five r.val) (t : ℝ)
    (V U : Unitary Y Y) (hV : B.RawAligned sh sectors basis hx M r V U)
    (hU : B.Transfers five r.val r.property U)
    {d : ReadDecoder Installed E five R} (Z : StationBandDecoder d)
    (X : Op (StationCountRegister (Fin k.s → StationPairLabel A.layout Q))) :
    let wait := Oscillator.waitUnitary c.hbar B.readLab.A (L*(t-T.finish))
    let O := B.R.right.pull (B.U.left.pull (B.X.right.pull (pullOp wait (F.split.left.pull X))))
    let f := fun z => B.R.pair x.o (B.innerInput y z)
    ∃ a : ℂ, ∀ v w : (StationRows.Logical k).E, ‖v‖ = 1 → ‖w‖ = 1 →
      ⟪V (f v), O (V (f w))⟫_ℂ = a * ⟪v,w⟫_ℂ := by
  intro wait O f
  let lift (J : Op B.readLab.equipment) : Op Y :=
    B.R.right.pull (B.U.left.pull (B.X.right.pull J))
  let G (J : Op (StationRows.Logical k)) : Op Y := lift (Z.test J)
  let enter : Between (StationRows.Logical k) Y :=
    U.toLinearIsometry.toContinuousLinearMap.comp
      ((pairWith (swapLegs B.R) x.o).comp (B.innerInput y))
  have hLiftMul (J K : Op B.readLab.equipment) : lift (J*K) = lift J * lift K := by
    simp only [lift, ← pairScalar_right_mul, ← stationLeft_mul]
  have hTestMul (J K : Op (Installed).lab.equipment) :
      pullOp d.undo (J*K) = pullOp d.undo J * pullOp d.undo K := by
    apply ContinuousLinearMap.ext
    intro v
    change d.undo.symm (J (K (d.undo v))) =
      d.undo.symm (J (d.undo (d.undo.symm (K (d.undo v)))))
    rw [d.undo.apply_symm_apply]
  have hMul (J K : Op (StationRows.Logical k)) : G (J*K) = G J * G K := by
    simp only [G, StationBandDecoder.test, ← stationLeft_mul, hTestMul, hLiftMul]
  have hTestAdj (J : Op (StationRows.Logical k)) : Z.test J.adjoint = (Z.test J).adjoint := by
    simp only [StationBandDecoder.test]
    rw [pullAdjoint Z.read.split.left.toOperation,
      pullAdjoint Z.factor.equipment.split.left.toOperation, pairScalar_pull_adjoint]
  have hLiftAdj (J : Op B.readLab.equipment) : lift J.adjoint = (lift J).adjoint := by
    dsimp only [lift]
    rw [pullAdjoint B.X.right.toOperation, pullAdjoint B.U.left.toOperation,
      pullAdjoint B.R.right.toOperation]
  have hAdj (J : Op (StationRows.Logical k)) : G J.adjoint = (G J).adjoint :=
    (congrArg lift (hTestAdj J)).trans (hLiftAdj (Z.test J))
  have hOne : G 1 = 1 := by
    simp only [G, lift, StationBandDecoder.test, Channel.total, unitPull]
  have hRfive : R ⊆ five := fun i _ => Finset.mem_univ i
  have hEntry (J : Op (StationRows.Logical k)) (v w : (StationRows.Logical k).E) :
      ⟪enter v,G J (enter w)⟫_ℂ = ⟪v,J w⟫_ℂ := by
    have he := B.innerInput_entry sh sectors basis hx hR hRfive r hPass U hU Z J v w y y
    change ⟪U (f v), lift (Z.test J) (U (f w))⟫_ℂ = _
    simpa only [lift, inner_self_eq_norm_sq_to_K, hy, RCLike.ofReal_one, one_pow, mul_one] using he
  have hComm (J : Op (StationRows.Logical k)) : Commute O (G J) := by
    have hFixed : pullOp wait (Z.test J) = Z.test J := by
      have hc := B.bandClock sh sectors basis hx Z r T.finish t J
      rw [Z.logical] at hc
      exact hc
    have hc := stationPull_commute wait (stationPairTest Installed Q R hQR F X Z J)
    rw [hFixed] at hc
    change lift (pullOp wait (F.split.left.pull X)) * lift (Z.test J) =
      lift (Z.test J) * lift (pullOp wait (F.split.left.pull X))
    rw [← hLiftMul, ← hLiftMul, hc.eq]
  let z : (StationRows.Logical k).E := ket (default : k.Places → Shares.String k.s)
  have hz : ⟪z,z⟫_ℂ = 1 :=
    (ket_inner (default : k.Places → Shares.String k.s) default).trans (ite_eq_left rfl)
  refine ⟨⟪enter z, O (enter z)⟫_ℂ, ?_⟩
  intro v w hv hw
  have hBlock : (Installed).blockRead ((Installed).record.right.pull (F.split.left.pull X)) r =
      F.split.left.pull X := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [(Installed).blockSpec, (Installed).record.second, (Installed).record.inner,
      ket_inner, ite_eq_left rfl, one_mul]
  have hCompare := hV T.finish t _ (stationPairIn Installed Q M hQM F X)
    (f v) (B.innerInput_unit y hy v hv).2 (f w) (B.innerInput_unit y hy w hw).2
  dsimp only at hCompare
  rw [hBlock] at hCompare
  refine hCompare.trans ?_
  exact pairScalar_of_commute enter G O hAdj
    (pairScalar_intertwine enter G hOne hMul hAdj hEntry) hComm z hz v w

end StationSharpRows

end QG.Scalar.Measurements.Stations
