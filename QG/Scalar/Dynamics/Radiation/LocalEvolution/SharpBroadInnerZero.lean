import QG.Scalar.Integration.LocalTests.RegisteredHiddenBounds
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayCompression
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayHasSum
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.Collision.Mixed.MixedDuhamelLimit

/-! Identify the zero-ray unmasked rows with the registered local generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open private numberCut_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredHiddenBounds
open private number_preserves_energy from QG.Scalar.Scattering.PairComparison.PairCompression
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private tendsto_contraction_apply from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamelLimit

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- A convergent unmasked zero-ray column belongs to the graph of the
registered local generator of its colour. -/
theorem broad_inner_zero {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ}
    {W₀ : Windows} {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a) {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (b : Bool) (v z : completedHilbert.E)
    (h : Tendsto (fun k => Y.A false b k 0 v) atTop (𝓝 z)) :
    Graph (F b).generator.operator v z := by
  let M (k : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (k : ℝ))
  let Q (d : ℕ) : Op completedHilbert := (base c).F.energy.P (Iic (d : ℝ))
  let colour : Fin 2 := if b then 1 else 0
  have hColour : colour.val = b.toNat := by cases b <;> rfl
  have hKeep (i : ℕ) : newtonRawKeep Z.window.d b 0 i ↔
      Nat.sqrt (Z.window.d + i) % 2 = colour.val ∧ True := by
    have hRadius : r 0 ^ (2/3 : ℝ) ≤ r (Z.window.d + i) := by
      rw [show r 0 = 1 from rfl, Real.one_rpow]
      exact one_le_pow₀ (by norm_num)
    simp only [newtonRawKeep, hColour, hRadius, and_true]
  have hClip (k d : ℕ) :
      (Q d * Y.A false b k 0 * Q d) v = Q d ((F b).row k (M k (Q d v))) := by
    let u := M k (Q d v)
    have hu : finiteCount (base c) k u := numberCut_finiteCount c k (Q d v)
    have hQ : Q d (Q d v) = Q d v := by
      have hIdem := ((base c).F.energy.inter (Iic (d : ℝ)) (Iic (d : ℝ))
        measurableSet_Iic measurableSet_Iic).symm
      rw [inter_self] at hIdem
      have hApply := DFunLike.congr_fun hIdem v
      exact hApply
    have huQ : Q d u = u := number_preserves_energy (x := base c) k hQ
    let T (i : ℕ) := Z.window.datedShell completedSectors (Y.U d) i u
    have hEval := (ContinuousLinearMap.apply ℂ completedHilbert.E (Q d v)).hasSum
      ((Y.unmasked b 0).identity_sum (Nat.cast_nonneg d) k)
    change HasSum (fun i => (if newtonRawKeep Z.window.d b 0 i then
      Z.window.datedShell completedSectors (Y.U d) i * M k else 0) (Q d v))
      (Q d (Y.A false b k 0 (Q d (Q d v)))) at hEval
    rw [hQ] at hEval
    have hSum : HasSum (fun i => if Nat.sqrt (Z.window.d + i) % 2 = colour.val ∧ True
        then T i else 0) ((Q d * Y.A false b k 0 * Q d) v) := by
      refine hEval.congr_fun fun i => ?_
      by_cases hi : newtonRawKeep Z.window.d b 0 i
      · rw [ite_eq_left hi, ite_eq_left ((hKeep i).mp hi)]
        rfl
      · rw [ite_eq_right hi, ite_eq_right ((hKeep i).not.mp hi)]
        rfl
    exact tendsto_nhds_unique
      (QG.Scalar.Laboratory.newton_ray_hasSum Z.window.d colour T _ (fun _ => True) hSum
        (fun _ _ hFalse => (hFalse trivial).elim))
      (QG.Scalar.Laboratory.newton_ray_compression hF b k u hu d huQ (Y.U d) (Y.windows d (Nat.cast_nonneg d)))
  have hQNorm (d : ℕ) : ‖Q d‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact (fromSpectral (base c).F.energy).toEvents.contract measurableSet_Iic w
  have hRow (k : ℕ) : Y.A false b k 0 v = (F b).row k (M k v) := by
    have hInput : Tendsto (fun d => (F b).row k (M k (Q d v))) atTop
        (𝓝 ((F b).row k (M k v))) :=
      (((F b).row k * M k).continuous.tendsto v).comp (spectrum_Iic_tendsto (base c).F.energy v)
    have hLimit := tendsto_contraction_apply hQNorm
      (spectrum_Iic_tendsto (base c).F.energy ((F b).row k (M k v))) hInput
    exact tendsto_nhds_unique ((Y.unmasked b 0).strong k v)
      (hLimit.congr fun d => (hClip k d).symm)
  apply graphLimit ((F b).generator.real id measurable_id).isClosed
    (spectrum_Iic_tendsto (base c).F.number v) h
  exact Eventually.of_forall fun k =>
    (hRow k).symm ▸ ((F b).step k (M k v) (numberCut_finiteCount c k v)).1

end QG.Scalar.Dynamics.Radiation
