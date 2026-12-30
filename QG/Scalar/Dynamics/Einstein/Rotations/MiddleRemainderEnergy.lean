import QG.Scalar.Dynamics.Einstein.Rotations.MiddleRemainderZero
import QG.Scalar.Dynamics.Radiation.Profiles.BroadRemainderPower
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutTail

/-! The difference between the installed local colour and its full
uncut cubic has polynomial prices on physical energy windows. The
two strict cuts leave only the upper square tail on these windows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector
open private idealColourCut_square_split from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutTail

variable (P : BroadPureExtension cube Z.window)

/-- Use the zero subtraction radius and the zero meeting ray to
remove the entire unprofiled cubic, including the low-frequency tail. -/
theorem middle_remainder_energy (hδ : 0 < δ) (ha : 0 < a) :
    ∀ᶠ A : ℝ in atTop, ∀ b (v : completedHilbert.E), boundedEnergy (base c) A v →
      let T := broadRemainder Y P 0 0 b false
      (∀ k, ‖T k v‖ ≤ A^102 * ‖v‖) ∧ ∃ z, Tendsto (fun k => T k v) atTop (𝓝 z) := by
  filter_upwards [broad_remainder_windows Y P hδ ha, eventually_ge_atTop (1:ℝ)]
    with A hCut hA b v hv T
  obtain ⟨_,_,_,_,windows⟩ := hCut 0 b
  obtain ⟨U,hU,_,hAgree⟩ := windows false (s := 0) (by positivity)
  have hE := boundedEnergy_mono (Real.self_le_rpow_of_one_le hA
    (by norm_num : (1:ℝ) ≤ 201/200)) hv
  refine ⟨fun k => ?_,U v,((U.continuous.tendsto v).comp
    (spectrum_Iic_tendsto (base c).F.number v)).congr (fun k => (hAgree k v hE).symm)⟩
  exact (congrArg norm (hAgree k v hE)).le.trans ((U.le_of_opNorm_le hU _).trans
    (mul_le_mul_of_nonneg_left ((fromSpectral (base c).F.number).toEvents.contract
      measurableSet_Iic _) (by positivity)))

/-- Estimate the entire defect with its physical count cutoff still in
place. This estimate is uniform in the count compression index. -/
theorem middle_remainder_cut (hδ : 0 < δ) (ha : 0 < a) (C : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ b k (v : completedHilbert.E),
      let E : Op completedHilbert := (base c).F.energy.P (Iic (l^(201/200:ℝ)))
      let J := C/(1+(W.stage (l^5):ℝ))
      let Sq := (relativeEntry_countSquareEnergy c.hbar).spectral completedSectors
      ‖broadRemainder Y P 0 0 b false k (E v)‖ ≤ l^204 * ‖Sq.P (Ici J) v‖ := by
  filter_upwards [middle_remainder_zero Y P C,eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).eventually (middle_remainder_energy Y P hδ ha)]
    with l hZero hl hEnergy b k v E J Sq
  let T := broadRemainder Y P 0 0 b false k
  let Q := Sq.P (Iio J)
  let S := Sq.P (Ici J)
  have hCap (u : completedHilbert.E) : boundedEnergy (base c) (l^2) (E u) := by
    have hB : l^(201/200:ℝ) ≤ l^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
    have hEq := ((base c).F.energy.inter (Iic (l^(201/200:ℝ))) (Iic (l^(201/200:ℝ)))
      measurableSet_Iic measurableSet_Iic).symm
    rw [inter_self] at hEq
    exact boundedEnergy_mono hB (DFunLike.congr_fun hEq u)
  have hLow : Q (E (Q v)) = E (Q v) := by
    have hComm : Q.comp E = E.comp Q :=
      wickVertexDyadic_observable_event_comp completedSectors (relativeEntry_countSquareEnergy c.hbar)
        (ShellObservable.charge c.hbar) measurableSet_Iio (measurable_fst measurableSet_Iic)
    have hIdem : Q * Q = Q := by
      unfold Q
      rw [← Sq.inter _ _ measurableSet_Iio measurableSet_Iio,inter_self]
    exact (DFunLike.congr_fun hComm (Q v)).trans (congrArg E (DFunLike.congr_fun hIdem v))
  have hSplit : Q v + S v = v := idealColourCut_square_split Sq J v
  have hz : T (E (Q v)) = 0 := hZero b k _ (hCap _) hLow
  have hT : T (E v) = T (E (S v)) := by
    exact (congrArg (fun u => T (E u)) hSplit).symm.trans (by rw [map_add,map_add,hz,zero_add])
  rw [hT]
  apply ((hEnergy b _ (hCap (S v))).1 k).trans
  rw [← pow_mul,show (2:ℕ)*102 = 204 by decide]
  exact mul_le_mul_of_nonneg_left ((fromSpectral (base c).F.energy).toEvents.contract
    measurableSet_Iic _) (by positivity)

end QG.Scalar.Dynamics.Einstein
