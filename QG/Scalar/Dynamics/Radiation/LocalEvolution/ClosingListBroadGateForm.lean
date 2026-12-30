import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadRough
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadCommonGate

/-! The tapered gate commutator on a compressed raw Newton colour row. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Laboratory (newtonColourRaw newtonColourVisible)
open private outer_energy_project_finiteCount from QG.Scalar.Fields.Returns.Closing.RareReturnOuterLowCount
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {N : ℕ}

/-- The common visible row and the two raw-row remainders give a polynomial
commutator bound uniform in the finite input count and the compressed interval. -/
theorem broad_gate_form (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → TrialOnsets W →
      ∀ (s : Schedule) {first : ℕ} {near : ℕ → Op completedHilbert}, Position c first near →
        let stage := fun i => W.stage (r i)
        ∀ᶠ d : ℝ in atTop, ∀ (t b : Bool) (n : ℕ) {A : Set ℝ},
          MeasurableSet A → A ⊆ Icc (d/4) (4*d) →
          let E : Spectrum completedHilbert := (base c).F.energy
          let G := broadGate c d (13/4) (15/4)
          let H := newtonColourRaw c s visible first stage (Y.K b) (Y.A t b) near n
          let X := fun v => E.P A (H (E.P A v))
          ∀ (x y : completedHilbert.E), finiteCount (base c) n x → finiteCount (base c) n y →
            ‖⟪x, G (X y) - X (G y)⟫_ℂ‖ ≤ d^32*‖x‖*‖y‖ := by
  filter_upwards [broad_rough_difference c C] with j₀ hRough
  intro W η Z visible Ec δ a Y hδ ha hW s first near hNear stage
  filter_upwards [hRough Z Y hδ ha hW s hNear, broad_common_gate Y,
    eventually_ge_atTop (2 : ℝ)] with d hRough hCommon hd
  intro t b n A hA hSubset E G H X x y hx hy
  have hdPos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  obtain ⟨hGateNorm, _, hGateComm, hGateCount, _, _⟩ :=
    broad_gate c (α := 13/4) (β := 15/4) hdPos (by norm_num) (by norm_num) (by norm_num)
  let P := E.P A
  let I := Icc (d/4) (4*d)
  let x' := P x
  let y' := P y
  let T := newtonColourVisible c visible stage (Y.K b) (2*d) n
  let R (v : completedHilbert.E) := H v - T v
  have hI : MeasurableSet I := measurableSet_Icc
  have hComm (v : completedHilbert.E) : G (P v) = P (G v) :=
    DFunLike.congr_fun (hGateComm A hA).eq v
  have hCommI (v : completedHilbert.E) : G (E.P I v) = E.P I (G v) :=
    DFunLike.congr_fun (hGateComm I hI).eq v
  have hAdj : P.adjoint = P := (E.symm A hA).adjoint_eq
  have hReduce : ⟪x, G (X y) - X (G y)⟫_ℂ = ⟪x', G (H y') - H (G y')⟫_ℂ := by
    change ⟪x, G (P (H (P y))) - P (H (P (G y)))⟫_ℂ = _
    rw [hComm (H (P y)), ← hComm y, ← map_sub, ← ContinuousLinearMap.adjoint_inner_left, hAdj]
  have hxCount : finiteCount (base c) n x' := outer_energy_project_finiteCount hA hx
  have hyCount : finiteCount (base c) n y' := outer_energy_project_finiteCount hA hy
  have hxI : E.P I x' = x' := outer_projection_of_subset E hA hI hSubset x
  have hyI : E.P I y' = y' := outer_projection_of_subset E hA hI hSubset y
  have hGyI : E.P I (G y') = G y' := (hCommI y').symm.trans (congrArg G hyI)
  have hG (v : completedHilbert.E) : ‖G v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using G.le_of_opNorm_le hGateNorm v
  have hP (v : completedHilbert.E) : ‖P v‖ ≤ ‖v‖ :=
    (fromSpectral E).toEvents.contract hA v
  have hCommon' : ‖⟪x', G (T y') - T (G y')⟫_ℂ‖ ≤ d*‖x'‖*‖y'‖ :=
    hCommon stage b n (2*d) x' y' hxCount hyCount hxI hyI
  have hRy : ‖R y'‖ ≤ d^30*‖y'‖ := hRough t b n y' hyCount hyI
  have hRGy : ‖R (G y')‖ ≤ d^30*‖G y'‖ :=
    hRough t b n (G y') (hGateCount n y' hyCount) hGyI
  have hError : ‖G (R y') - R (G y')‖ ≤ (2*d^30)*‖y'‖ := by
    calc
      _ ≤ ‖G (R y')‖ + ‖R (G y')‖ := norm_sub_le _ _
      _ ≤ d^30*‖y'‖ + d^30*‖y'‖ := add_le_add ((hG _).trans hRy)
        (hRGy.trans (mul_le_mul_of_nonneg_left (hG y') (pow_nonneg hdPos.le _)))
      _ = _ := by ring
  have hSplit : G (H y') - H (G y') =
      (G (T y') - T (G y')) + (G (R y') - R (G y')) := by
    simp only [R, map_sub]
    abel
  have hdPow : d ≤ d^30 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show 1 ≤ d by linarith only [hd]) (by decide : 1 ≤ 30))
  have hdSq : 3 ≤ d^2 := (by norm_num : (3 : ℝ) ≤ 2^2).trans
    (pow_le_pow_left₀ (by norm_num) hd 2)
  have hPrice : d + 2*d^30 ≤ d^32 := by
    calc
      _ ≤ d^30 + 2*d^30 := add_le_add hdPow le_rfl
      _ = d^30*3 := by ring
      _ ≤ d^30*d^2 := mul_le_mul_of_nonneg_left hdSq (pow_nonneg hdPos.le _)
      _ = d^32 := (pow_add d 30 2).symm
  rw [hReduce, hSplit, inner_add_right]
  calc
    _ ≤ ‖⟪x', G (T y') - T (G y')⟫_ℂ‖ + ‖⟪x', G (R y') - R (G y')⟫_ℂ‖ :=
      norm_add_le _ _
    _ ≤ d*‖x'‖*‖y'‖ + ‖x'‖*((2*d^30)*‖y'‖) := add_le_add hCommon'
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hError (norm_nonneg _)))
    _ = (d + 2*d^30)*‖x'‖*‖y'‖ := by ring
    _ ≤ d^32*‖x'‖*‖y'‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice (norm_nonneg _)) (norm_nonneg _)
    _ ≤ d^32*‖x‖*‖y‖ := mul_le_mul
      (mul_le_mul_of_nonneg_left (hP x) (pow_nonneg hdPos.le _)) (hP y)
      (norm_nonneg _) (by positivity)

end QG.Scalar.Dynamics.Radiation
