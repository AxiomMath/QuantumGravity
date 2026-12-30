import QG.Scalar.Fields.Newton.Profiles.NewtonColourTower
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadReference
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadProjection

/-! Remove the energy compression from each pure cubic shell at fixed count. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (ramp profile)
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- At each fixed input count the pure cubic graph has a bounded extension
with the same inverse-radius price, uniformly over the dated shells. -/
theorem broad_pure_tower {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) :
    let M (n : ℕ) : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    ∃ V : ℕ → ℕ → Op completedHilbert,
      (∀ n, ∃ K ≥ (0 : ℝ), ∀ i,
        ‖V n i‖ ≤ K*wickVertexDyadicStageLength (w.J i)^122*(idealColourCutRadius w i)⁻¹) ∧
      ∀ n i (v : completedHilbert.E) (h : M n v ∈ (idealColourEnergyPower completedSectors c).domain),
        V n i v = newtonCubicShell C w i ⟨M n v, h⟩ := by
  intro M
  let E : Spectrum completedHilbert := (base c).F.energy
  let F : Spectrum completedHilbert := (base c).F.number
  let Q (k : ℕ) := E.P (Iic (k : ℝ))
  let R (k i : ℕ) := broadReference C w (Nat.cast_nonneg (α := ℝ) k) i
  let T (n i k : ℕ) := R k i * M n
  obtain ⟨A, hA, hNumber⟩ := newton_cubic_number C w
  let K (n : ℕ) := A*(1+(n : ℝ))^3
  let a (i : ℕ) := wickVertexDyadicStageLength (w.J i)^122*(idealColourCutRadius w i)⁻¹
  have hK (n : ℕ) : 0 ≤ K n := by unfold K; positivity
  have ha (i : ℕ) : 0 ≤ a i := by
    unfold a
    have hr := zero_le_one.trans (idealColourCut_radius_one w i)
    exact mul_nonneg (by positivity) (inv_nonneg.mpr hr)
  have hQQ (k : ℕ) : Q k * Q k = Q k := by
    change E.P (Iic (k : ℝ)) * E.P (Iic (k : ℝ)) = E.P (Iic (k : ℝ))
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hMM (n : ℕ) : M n * M n = M n := by
    change F.P (Iic (n : ℝ)) * F.P (Iic (n : ℝ)) = F.P (Iic (n : ℝ))
    rw [← F.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hMQ (n k : ℕ) : Commute (M n) (Q k) := number_energy_commute (base c) n k
  have hRef (i j k : ℕ) (hjk : j ≤ k) : Q j * R k i * Q j = R j i := by
    rw [mul_assoc]
    exact idealColourCut_reference_compatibility C (ramp c) (profile c) w completedSectors i
      (Nat.cast_le.mpr hjk) _ _ (broad_reference_row C w (Nat.cast_nonneg j) i)
      (broad_reference_row C w (Nat.cast_nonneg k) i)
  have hRight (k i : ℕ) : R k i * Q k = R k i := calc
    _ = (Q k * R k i * Q k) * Q k := congrArg (· * Q k) (hRef i k k le_rfl).symm
    _ = _ := by rw [mul_assoc _ (Q k) (Q k), hQQ, hRef i k k le_rfl]
  have hComp (n i j k : ℕ) (hjk : j ≤ k) : Q j * T n i k * Q j = T n i j := calc
    _ = (Q j * R k i * Q j) * M n := by simp only [T, mul_assoc, (hMQ n j).eq]
    _ = _ := by rw [hRef i j k hjk]
  have hQNorm (k : ℕ) (x : completedHilbert.E) : ‖Q k x‖ ≤ ‖x‖ :=
    (fromSpectral E).toEvents.contract measurableSet_Iic x
  have hMNorm (n : ℕ) (x : completedHilbert.E) : ‖M n x‖ ≤ ‖x‖ :=
    (fromSpectral F).toEvents.contract measurableSet_Iic x
  have hBound (n i k : ℕ) : ‖T n i k‖ ≤ K n * a i := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hK n) (ha i))
    intro v
    let x := Q k (M n v)
    have hxE : Q k x = x := DFunLike.congr_fun (hQQ k) (M n v)
    have hxF : M n x = x :=
      (DFunLike.congr_fun (hMQ n k).eq (M n v)).trans
        (congrArg (Q k) (DFunLike.congr_fun (hMM n) v))
    have hxNorm : ‖x‖ ≤ ‖v‖ := (hQNorm k (M n v)).trans (hMNorm n v)
    obtain ⟨z, hz, _⟩ := reached_wait_capped_power E (completedSectors.energyScale c.quantum).nonnegative
      (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 253) hxE
    obtain ⟨y, hy, hyNorm⟩ := reached_wait_capped_power F
      (wickVertexDyadic_number_nonnegative completedSectors c.hbar)
      (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) ≤ 3) hxF
    rw [Real.rpow_ofNat] at hyNorm
    let u : (idealColourEnergyPower completedSectors c).domain := ⟨x, hz.1⟩
    have hApply : T n i k v = Q k (newtonCubicShell C w i u) :=
      (DFunLike.congr_fun (hRight k i).symm (M n v)).trans
        (broad_reference_apply C w (Nat.cast_nonneg k) i u hxE)
    calc
      _ = ‖Q k (newtonCubicShell C w i u)‖ := congrArg norm hApply
      _ ≤ ‖newtonCubicShell C w i u‖ := hQNorm k _
      _ ≤ A*a i*‖y‖ := by simpa only [a, mul_assoc] using hNumber i u hy
      _ ≤ A*a i*((1+(n : ℝ))^3*‖v‖) :=
        mul_le_mul_of_nonneg_left
          (hyNorm.trans (mul_le_mul_of_nonneg_left hxNorm (by positivity))) (mul_nonneg hA (ha i))
      _ = K n * a i * ‖v‖ := by unfold K; ring
  choose V hLim hNorm _hWindow using fun n i =>
    newton_colour_tower E (T n i) (mul_nonneg (hK n) (ha i)) (hBound n i) (hComp n i)
  refine ⟨V, ?_, ?_⟩
  · intro n
    exact ⟨K n, hK n, fun i => by simpa only [a, mul_assoc] using hNorm n i⟩
  · intro n i v hv
    let u : (idealColourEnergyPower completedSectors c).domain := ⟨M n v, hv⟩
    have hOutput (j : ℕ) : Q j (V n i v) = Q j (newtonCubicShell C w i u) := by
      apply tendsto_nhds_unique (((Q j).continuous.tendsto _).comp (hLim n i v))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop :
          Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop).eventually_ge_atTop
          ((j : ℝ)+2*w.C₁/idealColourCutRadius w i)] with k hk
      exact (broad_reference_output C w (Nat.cast_nonneg k) i u hk).symm
    exact tendsto_nhds_unique (spectrum_Iic_tendsto E (V n i v))
      ((spectrum_Iic_tendsto E (newtonCubicShell C w i u)).congr fun j => (hOutput j).symm)

end QG.Scalar.Dynamics.Radiation
