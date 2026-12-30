import QG.Scalar.Measurements.Stations.Readout.StationPairComparison
import QG.Scalar.Measurements.Stations.Readout.StationPairScalar
import QG.Scalar.Measurements.Survey.Estimation.StationKernelRead
import QG.Scalar.Measurements.Stations.Recovery.StationRecordedPrivacy
import QG.Scalar.Measurements.Stations.Recovery.StationBandRecovery

/-! Privacy of every active pair, with the complete number and flag algebra. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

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
local notation "Logical" => StationRows.Logical k

local notation "ReaderColumns" => stationEquipmentColumns A.layout.Ports A.layout.Keys
  (StationRows.Group k A.layout.rows) (StationReaderSlot T.records)
local notation "PairOut[" Q "]" => StationCountRegister (Fin k.s → StationPairLabel A.layout Q)
local notation "PairFactor[" Q "]" => StationColumnFactor ReaderColumns (stationPairIndex A.layout Q)
open QG.Scalar.Records (postChannel postChannel_pull)

open QG.Scalar.Records (op_ext_ket)

private theorem pairLoss (s : ℕ) {e : ℝ} (he : 0 ≤ e) :
    2 * (2 ^ s * (2*e)^(s/80+1)) ≤ 2 * stationBandLoss s e := by
  unfold stationBandLoss
  let q := s/80 + 1
  change 2 * (2 ^ s * (2*e)^q) ≤ 2 * (2 ^ s * Real.sqrt (2*e)^q)^2
  rw [mul_pow ((2:ℝ)^s) _ 2, ← pow_mul (Real.sqrt _) q 2, Nat.mul_comm q 2, pow_mul,
    Real.sq_sqrt (by positivity),pow_two ((2:ℝ)^s)]
  have h : (2:ℝ)^s ≤ 2^s * 2^s :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) zero_le_two

/-- On the complementary triple in the five-disk experiment, the
logical identity forces every aligned pair test to be scalar. -/
theorem pairReplacement (y : B.idle.E) (hy : ‖y‖ = 1)
    {M Q : Mask} (hQM : Q ⊆ M) (hQ : Q.card ≤ 2) (F : PairFactor[Q])
    (r : ↥T.records) (hPass : ¬D.vetoed five r.val)
    (V U : Unitary Y Y) (hV : B.RawAligned sh sectors basis hx M r V U)
    (hU : B.Transfers five r.val r.property U)
    (decode : TripleDecoders Installed E)
    (hDecode : ∀ M Q hd hs hc, Nonempty (StationBandDecoder (decode M Q hd hs hc)))
    (Ψ : Channel Logical PairOut[Q]) :
    let wait := Oscillator.waitUnitary c.hbar B.readLab.A (L*(P.time-T.finish))
    let f := fun z => B.R.pair x.o (B.innerInput y z)
    (∀ X v z, ⟪v,Ψ.pull X z⟫_ℂ =
        ⟪V (f v), B.R.right.pull (B.U.left.pull (B.X.right.pull
          (pullOp wait (F.split.left.pull X)))) (V (f z))⟫_ℂ) →
    ∀ X, ∃ a : ℂ, Ψ.pull X = a • (1 : Op Logical) := by
  intro wait f hΨ X
  have hCard : 3 ≤ (Finset.univ \ Q).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨R,hSub,hR⟩ := Finset.exists_subset_card_eq hCard
  have hQR : Disjoint Q R :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (hSub hj)).2 hi
  obtain ⟨Z⟩ := hDecode five R (Finset.mem_univ _) (Finset.subset_univ _) hR
  obtain ⟨a,ha⟩ := B.pairScalar sh sectors basis hx y hy hQM hQR hR F r hPass P.time V U hV hU Z X
  refine ⟨a,?_⟩
  apply op_ext_ket (ι := k.Places → Shares.String k.s)
  intro i j
  rw [hΨ,smul_apply,one_apply_eq_self,inner_smul_right]
  exact ha _ _ ((EuclideanSpace.basisFun _ ℂ).norm_eq_one i)
    ((EuclideanSpace.basisFun _ ℂ).norm_eq_one j)

/-- The full matrix comparison descends through the terminal record block
and the same outer code on the actual message space. -/
theorem pairPrivate (y : B.idle.E) (r : ↥T.records) (Q : Mask) (F : PairFactor[Q])
    (band : Fin k.s → Op Y)
    (Φ : Channel k.Message (Installed).output) (Γ Ψ : Channel Logical PairOut[Q])
    (hΦ : ∀ X a b, ⟪a,Φ.pull X b⟫_ℂ = ⟪B.encoded a y,
      B.dataFold band (B.terminalRead sh sectors basis hx r X) (B.encoded b y)⟫_ℂ)
    (hΓ : ∀ X v z, ⟪v,Γ.pull X z⟫_ℂ = ⟪B.innerInput y v,
      B.dataFold band (B.U.left.pull ((B.pairStock Q F P.time).pull X)) (B.innerInput y z)⟫_ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hSmall : Real.sqrt (2*ε) ≤ 1)
    (hClose : ErrorLE Γ.pull Ψ.pull ε)
    (hRep : ∀ X, ∃ a : ℂ, Ψ.pull X = a • (1 : Op Logical)) :
    let e := stationBandBits k
    let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
    (∀ a b : Fin k.s → StationPairLabel A.layout Q, ∀ i h : k.Places → Shares.String k.s,
      ⟪ket i,Γ.pull (outer (stationCountBasis _ a) (stationCountBasis _ b)) (ket h)⟫_ℂ =
        ∏ j, ⟪ket (embed j (e i j)),Γ.pull (stationPairUnit j (a j) (b j))
          (ket (embed j (e h j)))⟫_ℂ) →
    StationPairPrivate Φ (memoryAlgebra Installed Q) (2*stationBandLoss k.s ε) := by
  intro e embed hFactor n X hX hBound v hv z hz
  obtain ⟨q,hq,_⟩ := (Installed).flagStockStart
  let u := (Installed).flagIncoming.embed q
  have hu : ‖u‖ = 1 := ((Installed).flagIncoming.embed.norm_map q).trans hq
  obtain ⟨Z,hZ,hBlock⟩ := stationPairMatrix Installed Q F u hu r X hX hBound
  have hRead (i j : Fin n) :
      Φ.pull (X i j) = isometry (tensorRegisterIso E.outer) (Γ.pull (Z i j)) := by
    apply operatorDiag
    intro a
    let J : Iso k.Message Logical := tensorRegisterIso E.outer
    change ⟪a,Φ.pull (X i j) a⟫_ℂ = ⟪a,sandwich J.toContinuousLinearMap (Γ.pull (Z i j)) a⟫_ℂ
    rw [hΦ,sandwichEntry]
    change _ = ⟪tensorRegisterIso E.outer a,Γ.pull (Z i j) (tensorRegisterIso E.outer a)⟫_ℂ
    rw [hΓ,B.innerInput_outer,B.pairStock_pull]
    erw [hBlock i j]
    rfl
  have hOne : 2*ε ≤ 1 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSmall 2
    rwa [Real.sq_sqrt (by positivity),one_pow] at h
  simp only [hRead]
  exact (stationKernelRead E Γ Ψ hε hOne hClose hRep hFactor Z hZ v hv z hz).trans (pairLoss k.s hε)

end StationSharpRows

end QG.Scalar.Measurements.Stations
