import QG.Scalar.Measurements.Stations.Writing.StationFlagSlice
import QG.Scalar.Measurements.Stations.Writing.StationBatteryExchangeBank
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderIdle

/-! The programmed flag transition with Return, physical waits, and an idle leg. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical QG.Canonical.StationFlags
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
  {c : Constants} {I : Finset ι} {g : ℝ → AxisIndex ↥I → Amp} {L : ℝ}
  {K Y : Hilbert} {cap : ℕ}

/-- A programmed sharp exchange switches occupied flag sectors and their physical
wait levels, with the idle leg retained throughout. -/
theorem stationFlagTransition (x : Realized c) {w : Field x} {T : OscFrame w ι}
    (D : StationBatteryData Group Slot) (key : Group → Key) (hL : 0 < L)
    (hinj : Function.Injective key) (out : Group → Slot)
    (i : Group) (y : Key → Bool) (hy : FlagStock.Valid key y) (a t : ℝ) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let R := stationBatteryColumns (ι := ι) x D key hL
    let bank := stationBatteryBank (ι := ι) x D key hL hinj out
    ∀ (J : Split lab.H K Y) (U : Return lab T I g) (F : Unitary lab.H lab.H) (O : Op lab.H),
    bank.Exchange T I i cap (unitaryOp F) O →
    let W := stationCopyBattery lab L a t
    let V := stationPrefixIdleLift J ((W.trans (stationPrefixReturned U F)).trans W.symm)
    let A := fun q => J.left.pull (lab.split.right.pull
      (stationFlagSlice R q (ket (stationSlotPattern D key out q))))
    let B := fun s => J.left.pull (unitaryOp (stationCopyBattery lab L 0 s))
    let E := fun q => stationEquipmentLevel (ι := ι) D key ((0,q),stationSlotPattern D key out q)
    let y' := FlagStock.flip y (key i)
    ∀ v, A y v = v →
      A y' (V v) = V v ∧ (∀ s, B s v = cis (-s*E y) • v) ∧
      (∀ s, B s (V v) = cis (-s*E y') • V v) ∧
      ∀ u, A y u = u → ⟪V v,u⟫_ℂ = 0 := by
  intro lab R bank J U F O hExchange W V A B E y'
  let z : (Key → Bool) → R.rem.E := fun q => ket (stationSlotPattern D key out q)
  let S : (Key → Bool) → Op lab.equipment := fun q => stationFlagSlice R q (z q)
  let Q : (Key → Bool) → Op lab.H := fun q => lab.split.right.pull (S q)
  let M := (W.trans (stationPrefixReturned U F)).trans W.symm
  have hNorm (q : Key → Bool) : ‖z q‖ = 1 := by
    change ‖(ket (stationSlotPattern D key out q) : (Register (Group → Slot)).E)‖ = 1
    rw [← stationRegisterBasis_ket]
    exact (stationRegisterBasis _).orthonormal.1 _
  have hColumn (n : ι → ℕ) (q : Key → Bool) : bank.column n q 1 = R.V (n,q) (z q) := by
    rw [stationBatteryBank_column, one_smul]
    exact (stationEquipmentColumns_ket (n,q) (stationSlotPattern D key out q)).symm
  have hSharp (m n : ι → ℕ) (u : T.rem.E) :
      F (lab.split.pair (T.V m u) (R.V (n,y) (z y))) =
        lab.split.pair (T.V (maskReplace m n I) u) (R.V (maskReplace n m I,y') (z y')) := by
    have h := hExchange.sharpAction y hy m n u 1
    rw [hColumn, hColumn] at h
    exact h
  have hMove : Q y' * (unitaryOp F * Q y) = unitaryOp F * Q y :=
    stationFlagSlice_exchange I (key i) y (z y) (z y') (hNorm y) (hNorm y') hSharp
  have hWait (q : Key → Bool) (r s : ℝ) :
      unitaryOp (stationCopyBattery lab L r s) * Q q = cis (-(s-r)*E q) • Q q :=
    stationFlagSlice_wait x D key hL q (stationSlotPattern D key out q) r s
  have hIdentify (q : Key → Bool) (p : lab.H.E) :
      U.identify.symm (Q q (U.identify p)) = Q q p :=
    DFunLike.congr_fun (U.equipment (S q)) p
  have hTransition : Q y' * (unitaryOp M * Q y) = unitaryOp M * Q y := by
    apply ContinuousLinearMap.ext
    intro p
    have hIn : W (Q y p) = cis (-(t-a)*E y) • Q y p :=
      DFunLike.congr_fun (hWait y a t) p
    have hId : U.identify (Q y p) = Q y (U.identify p) :=
      ((U.identify.symm_apply_eq).mp (hIdentify y p)).symm
    let r := U.identify.symm (F (Q y (U.identify p)))
    have hOut : Q y' r = r := by
      rw [← hIdentify y' r]
      dsimp only [r]
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact congrArg U.identify.symm (DFunLike.congr_fun hMove (U.identify p))
    let phase := cis (-(t-a)*E y')
    have hPhase : phase ≠ 0 := Complex.exp_ne_zero _
    have hOutWait : W r = phase • r := by
      have h : W (Q y' r) = phase • Q y' r := DFunLike.congr_fun (hWait y' a t) r
      rw [hOut] at h
      exact h
    have hInverse : W.symm r = phase⁻¹ • r := by
      apply W.injective
      rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hOutWait,
        smul_smul, inv_mul_cancel₀ hPhase, one_smul]
    have hTransport : M (Q y p) = cis (-(t-a)*E y) • phase⁻¹ • r := by
      change W.symm (U.identify.symm (F (U.identify (W (Q y p))))) = _
      rw [hIn, map_smul, hId, map_smul, map_smul, map_smul]
      change cis (-(t-a)*E y) • W.symm r = _
      rw [hInverse]
    change Q y' (M (Q y p)) = M (Q y p)
    rw [hTransport, map_smul, map_smul, hOut]
  have hLifted : A y' * (unitaryOp V * A y) = unitaryOp V * A y := by
    change J.left.pull (Q y') * (unitaryOp (stationPrefixIdleLift J M) * J.left.pull (Q y)) =
      unitaryOp (stationPrefixIdleLift J M) * J.left.pull (Q y)
    rw [stationPrefixIdleLift_op, stationLeft_mul, stationLeft_mul, hTransition]
  have hLevel (q : Key → Bool) (s : ℝ) : B s * A q = cis (-s*E q) • A q := by
    change J.left.pull (unitaryOp (stationCopyBattery lab L 0 s)) * J.left.pull (Q q) =
      cis (-s*E q) • J.left.pull (Q q)
    rw [stationLeft_mul, hWait q 0 s, sub_zero, map_smul]
  have hDistinct : y' ≠ y := by
    intro h
    have hBit := congrFun h (key i)
    change Function.update y (key i) (!(y (key i))) (key i) = y (key i) at hBit
    rw [Function.update_self] at hBit
    exact Bool.not_ne_self _ hBit
  have hSectorOrth : (S y').adjoint * S y = 0 :=
    stationFlagSlice_orthogonal R hDistinct (z y') (z y) (hNorm y') (hNorm y)
  have hAppOrth : (Q y').adjoint * Q y = 0 := by
    change (lab.split.right.pull (S y')).adjoint * lab.split.right.pull (S y) = 0
    rw [← pullAdjoint lab.split.right.toOperation]
    change (QG.Scalar.Records.swapLegs lab.split).left.pull (S y').adjoint *
      (QG.Scalar.Records.swapLegs lab.split).left.pull (S y) = 0
    rw [stationLeft_mul, hSectorOrth, map_zero]
  have hOrth : (A y').adjoint * A y = 0 := by
    change (J.left.pull (Q y')).adjoint * J.left.pull (Q y) = 0
    rw [← pullAdjoint J.left.toOperation, stationLeft_mul, hAppOrth, map_zero]
  intro v hv
  have hV : A y' (V v) = V v := by
    have h : A y' (V (A y v)) = V (A y v) := DFunLike.congr_fun hLifted v
    rwa [hv] at h
  have hLevelAt (q : Key → Bool) (p : Y.E) (hp : A q p = p) (s : ℝ) :
      B s p = cis (-s*E q) • p := by
    have h : B s (A q p) = cis (-s*E q) • A q p := DFunLike.congr_fun (hLevel q s) p
    rwa [hp] at h
  refine ⟨hV, hLevelAt y v hv, hLevelAt y' (V v) hV, ?_⟩
  intro u hu
  calc
    ⟪V v,u⟫_ℂ = ⟪A y' (V v), A y u⟫_ℂ := by rw [hV, hu]
    _ = ⟪V v, ((A y').adjoint * A y) u⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right (A y') (V v) (A y u)).symm
    _ = 0 := by rw [hOrth, zero_apply, inner_zero_right]

end QG.Scalar.Measurements.Stations
