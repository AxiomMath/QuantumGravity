import QG.Canonical.CarrierLabels
import QG.Scalar.Geometry.Flow.AmplitudeDerivative
import QG.Scalar.Measurements.Stations.Variation.StationVaryHalf
import QG.Scalar.Measurements.Stations.Variation.StationVaryLinear
import QG.Scalar.Measurements.Stations.Variation.StationVaryHessian
import QG.Scalar.Measurements.Stations.Variation.StationVaryGrowth
import QG.Scalar.Measurements.Stations.Variation.StationVaryFlow
import QG.Scalar.Measurements.Stations.Variation.StationVaryWeights

/-! Uniform variation of the physical Hamiltonian generator on the ambient seed family. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_velocity x_sub)

theorem stationVary_generator {c : Constants} (F : Geometry.EinsteinFlow c)
    {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, d ≤ F.size ∧ ∀ (χ : Test) (K : Set Param),
      IsCompact K → Convex ℝ K → (∀ θ ∈ K, 0 < θ.1) →
      (∀ θ ∈ K, xNorm 6 (energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ θ)) ≤ d) →
      ∀ {b : ℝ}, 0 < b → ∃ C > 0, ∀ θ ∈ K, ∀ φ ∈ K, ∀ t, |t| ≤ r →
        let x := energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ θ)
        let y := energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ φ)
        ∀ {M T : ℝ}, F.TangentInterval M x T → |t| < T →
        ∀ v, Geometry.AmpCore c v →
          Amplitude (weightedAmp (toAmp c v) (fun p => 1+b*‖p‖)) →
          let w := F.tangent x v t
          let g := F.gradient.linearization (F.flow x t) w - F.gradient.linearization (F.flow y t) w
          Amplitude (toAmp c (vectorField g)) ∧
            normAmp (toAmp c (vectorField g)) ≤ C * ‖θ-φ‖ *
              normAmp (weightedAmp (toAmp c v) (fun p => 1+b*‖p‖)) := by
  obtain ⟨R, hR, hRadius, H, hH, hHessian⟩ := stationVary_hessian F
  obtain ⟨dGrowth, hdGrowth, hdSize, B, hB, hGrowth⟩ := stationVary_growth F hr hR
  obtain ⟨dFlow, hdFlow, _, hFlow⟩ := stationVary_flow F hr
  have hBPos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨min dGrowth dFlow, lt_min hdGrowth hdFlow, (min_le_left _ _).trans hdSize, ?_⟩
  intro χ K hK hConv hPos hSize
  let seed (θ : Param) := energyData c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ θ)
  have hSeed (θ : Param) : SmoothEnergy (seed θ) :=
    Canonical.CarrierLabels.smoothLabels c (QG.Scalar.Laboratory.PilotGrazingAmbient.seedLabel c χ θ)
  have hEntrance (θ : Param) (hθ : θ ∈ K) : xNorm 6 (seed θ) ≤ dGrowth :=
    (hSize θ hθ).trans (min_le_left _ _)
  obtain ⟨L, hL, hLip⟩ := hFlow χ K hK hConv hPos
    (fun θ hθ => (hSize θ hθ).trans (min_le_right _ _))
  intro b hb
  obtain ⟨W, hW, hOut, hIn⟩ := stationVary_weights c hb
  have hWPos : 0 < W := zero_lt_one.trans_le hW
  let C := W * (2 * (H * L * B)) * W
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro θ hθ φ hφ t ht
  dsimp only
  intro M T I htT v hv hGraph
  let x := seed θ
  let y := seed φ
  let A (u : Amp) := F.gradient.linearization (F.flow x t) (F.tangent x u t) -
    F.gradient.linearization (F.flow y t) (F.tangent x u t)
  have hxGrowth := hGrowth (hSeed θ) (hEntrance θ hθ) t ht
  have hyBall : inBall R (F.flow y t) := (hGrowth (hSeed φ) (hEntrance φ hφ) t ht).1
  have hyRadius : inBall F.gradient.radius (F.flow y t) :=
    ⟨hyBall.1, hyBall.2.trans_le hRadius⟩
  let P := H * ‖coordinates 2 (F.flow x t) - coordinates 2 (F.flow y t)‖
  have hP : P ≤ H * L * ‖θ-φ‖ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLip θ hθ φ hφ t ht) hH.le
  let E := H * L * B * ‖θ-φ‖
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hCost {n m : ℝ} (hn : 0 ≤ n) (hm : n ≤ B * m) : P * n ≤ E * m := by
    calc
      _ ≤ (H * L * ‖θ-φ‖) * (B * m) :=
        mul_le_mul hP hm hn (by positivity)
      _ = _ := by dsimp only [E]; ring
  have hMap (u : Amp) (hu : SmoothEnergy u) :
      X 2 (A u) ∧ normAmp (A u) ≤ E * normAmp u ∧ xNorm 2 (A u) ≤ E * xNorm 2 u := by
    obtain ⟨hTangent, hNorm, hXNorm⟩ := hxGrowth.2.2 hu
    obtain ⟨hNormDiff, hXNormDiff⟩ :=
      hHessian (F.flow x t) (F.flow y t) hxGrowth.1 hyBall (F.tangent x u t) (hTangent 2)
    exact ⟨x_sub (F.gradient.linearization_X _ _) (F.gradient.linearization_X _ _),
      hNormDiff.trans (hCost (Real.sqrt_nonneg _) hNorm),
      hXNormDiff.trans (hCost (xNorm_nonneg _ _) hXNorm)⟩
  have hg := (hMap v hv.1).1
  have hHalf := stationVary_half hE A hMap (stationVary_linear I htT hyRadius) hv.1
  let halfWeight (p : Space3) := Real.sqrt (ScalarModel.bracket p)
  let inputWeight (p : Space3) := 1+b*‖p‖
  change Amplitude (toAmp c (vectorField (A v))) ∧
    normAmp (toAmp c (vectorField (A v))) ≤ C * ‖θ-φ‖ *
      normAmp (weightedAmp (toAmp c v) inputWeight)
  refine ⟨amplitude_velocity c hg, ?_⟩
  calc
    _ ≤ W * normAmp (weightedAmp (A v) halfWeight) := hOut hg
    _ ≤ W * (2 * E * normAmp (weightedAmp v halfWeight)) :=
      mul_le_mul_of_nonneg_left hHalf hWPos.le
    _ ≤ W * (2 * E * (W * normAmp (weightedAmp (toAmp c v) inputWeight))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hIn hv hGraph) (mul_nonneg zero_le_two hE)) hWPos.le
    _ = _ := by dsimp only [C, E]; ring

end QG.Scalar.Measurements.Stations
