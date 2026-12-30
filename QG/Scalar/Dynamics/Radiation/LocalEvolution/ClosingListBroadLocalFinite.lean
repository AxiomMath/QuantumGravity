import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLocalPair
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGlobalColumns

/-! Finite-count sector approximations along the two signed local paths. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Laboratory (NewtonLocalGroup NewtonLocalRotation newtonColourBand newtonHitQ newtonHitQ_count)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- A nearby input with the joint support cuts yields a finite-count
approximation to the local path, with the same momentum support bounds. -/
theorem BroadLocalLimits.finite_pair {c : Constants} {N j₀ visible : ℕ}
    {η Ec δ a : ℝ} {W : Windows} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ W} {F : Bool → NewtonLocalGroup c}
    (lim : BroadLocalLimits Z F) (Y : NewtonRows Z visible Ec δ a)
    (rot : NewtonLocalRotation Z F) (p : ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {d R D : ℝ}, l^(99/100:ℝ) ≤ d → 1 ≤ R → R ≤ l^(41/100:ℝ) →
      ∀ {u v : completedHilbert.E}, ‖u-v‖ ≤ l^(-(p+2))*D → ‖v‖ ≤ D →
        BroadLocalCut c W l d R (1/1000) (18/10) (1/8) (d/16000) 128 v →
        ∀ (b : Bool) {τ : ℝ}, |τ| ≤ c.hbar⁻¹ →
          let y := broadPositionPath F false b τ u
          ∃ (m : ℕ) (z : completedHilbert.E), finiteCount (base c) m z ∧
            ‖z-y‖ ≤ l^(-p)*D ∧ ‖z‖ ≤ D ∧
            BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) z ∧
            ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
              (freeTotal c.hbar k).1 ∈ newtonColourBand d (1/2) ∧
              (∀ i, c.hbar*‖k i‖ ≤ l^(-(56/100):ℝ)) ∧
              (∑ i, if c.hbar*‖k i‖ < l^(-(19/10):ℝ) then c.hbar*‖k i‖ else 0) ≤ d/2000 ∧
              32*(W.stage (l^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2 := by
  filter_upwards [eventually_ge_atTop (2:ℝ), lim.pair Y rot (p+2)] with l hl hPair
  intro d R D hd hR hRTop u v huv hNormV hv b τ hτ y
  let ε := l^(-(p+2))
  let yv := broadPositionPath F false b τ v
  have hl₀ : 0 < l := (by norm_num : (0:ℝ) < 2).trans_le hl
  have hε : 0 < ε := Real.rpow_pos_of_pos hl₀ _
  have hD : 0 ≤ D := (norm_nonneg _).trans hNormV
  have hPath : ‖yv-y‖ = ‖u-v‖ := by
    cases b
    · change ‖(F false).flow τ v-(F false).flow τ u‖ = _
      rw [← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
    · change ‖(F true).flow τ ((F false).flow (-1/c.hbar) v) -
          (F true).flow τ ((F false).flow (-1/c.hbar) u)‖ = _
      rw [← map_sub, LinearIsometryEquiv.norm_map, ← map_sub, LinearIsometryEquiv.norm_map,
        norm_sub_rev]
  obtain ⟨w, hw, hwNorm, hwCap, hwWave⟩ := hPair hd hR hRTop hv b hτ
  have hwNear : ‖w-yv‖ ≤ ε*D :=
    (norm_sub_rev w yv).trans_le (hw.trans (mul_le_mul_of_nonneg_left hNormV hε.le))
  obtain ⟨m, hmNear, hmNorm⟩ := (broad_cut_converges c (hwNorm.trans hNormV) hε).exists
  let z := newtonHitQ m w
  have hSupport := broad_count_support m w
  have hRoom : (3:ℝ) ≤ l^2 := by nlinarith only [hl, sq_nonneg (l-2)]
  have hError : (3*ε)*D ≤ l^(-p)*D := calc
    _ ≤ (l^2*ε)*D := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRoom hε.le) hD
    _ = _ := by
      dsimp only [ε]
      rw [← Real.rpow_two, ← Real.rpow_add hl₀, show (2:ℝ)+(-(p+2)) = -p by ring]
  refine ⟨m, z, newtonHitQ_count c m w, ?_, hmNorm, broad_support_cap c hSupport hwCap, ?_⟩
  · calc
      ‖z-y‖ ≤ ‖z-w‖ + ‖w-y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖z-w‖ + (‖w-yv‖ + ‖yv-y‖) :=
        add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      _ ≤ ε*D + (ε*D + ε*D) :=
        add_le_add hmNear (add_le_add hwNear (hPath.trans_le huv))
      _ = (3*ε)*D := by ring
      _ ≤ _ := hError
  · intro n
    filter_upwards [hSupport n, hwWave n] with k hk hkWave hn
    exact hkWave (hk hn)

end QG.Scalar.Dynamics.Radiation
