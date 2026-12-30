import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilationPair

/-! Joint convergence of positive dilations in the strong and physical norms. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Fields (newton_dilation_limit)
open QG.Scalar.Geometry (xNorm_le_coordinates xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (coordinates_sub freeSpace freeSpace_realize x_sub)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- Positive dilation commutes with strong phase limits when the ratios
converge to a strictly positive limit. -/
theorem newton_phase_limit {s : ℕ → ℝ} {r : ℝ} (hs : ∀ n, 0 < s n) (hr : 0 < r)
    (hScale : Tendsto s atTop (𝓝 r)) {u : ℕ → E} {x : E}
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => newtonPhaseDilation (hs n) (u n)) atTop
      (𝓝 (newtonPhaseDilation hr x)) := by
  obtain ⟨z, hz, hz'⟩ := freeSpace_realize x.property
  choose y hy hy' using fun n => freeSpace_realize (u n).property
  have hCoordinates (n : ℕ) : xNorm 2 (y n - z) ≤
      Real.sqrt (Fintype.card Component) * ‖u n - x‖ := by
    have h := xNorm_le_coordinates (x_sub (hy n) hz)
    rw [coordinates_sub (hy n) hz, hy' n, hz'] at h
    exact h
  have hNorm : Tendsto (fun n => xNorm 2 (y n - z)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => xNorm_nonneg 2 (y n - z)) hCoordinates
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (Real.sqrt (Fintype.card Component))
  have hPoint (n : ℕ) : newtonPhaseDilation (hs n) (u n) =
      trialStrongPoint (dilatedEnergy_X_of_pos (hs n) (hy n)).1 := by
    rw [← (Subtype.ext (hy' n) : trialStrongPoint (hy n) = u n), newtonPhaseDilation_apply]
  have hPoint₀ : newtonPhaseDilation hr x =
      trialStrongPoint (dilatedEnergy_X_of_pos hr hz).1 := by
    rw [← (Subtype.ext hz' : trialStrongPoint hz = x), newtonPhaseDilation_apply]
  rw [funext hPoint, hPoint₀]
  exact newton_dilation_limit hs hr hScale hy hz hNorm

/-- Physical L² convergence is preserved by the same moving dilation.
The convergence premise uses the physical Hilbert norm of the inputs. -/
theorem newton_phase_limit_weak {s : ℕ → ℝ} {r : ℝ} (hs : ∀ n, 0 < s n) (hr : 0 < r)
    (hScale : Tendsto s atTop (𝓝 r)) {u : ℕ → E} {x : E}
    (hu : Tendsto (fun n => weakHilbert (u n)) atTop (𝓝 (weakHilbert x))) :
    Tendsto (fun n => weakHilbert (newtonPhaseDilation (hs n) (u n))) atTop
      (𝓝 (weakHilbert (newtonPhaseDilation hr x))) := by
  have hFixed : Tendsto (fun n => weakHilbert (newtonPhaseDilation (hs n) x)) atTop
      (𝓝 (weakHilbert (newtonPhaseDilation hr x))) :=
    (weakHilbert.continuous.tendsto _).comp
      (newton_phase_limit hs hr hScale (u := fun _ => x) tendsto_const_nhds)
  have hPrice : Tendsto (fun n => Real.sqrt (s n) * ‖weakHilbert (u n) - weakHilbert x‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((Real.continuous_sqrt.continuousAt (x := r)).tendsto.comp hScale).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  have hDist (n : ℕ) :
      dist (weakHilbert (newtonPhaseDilation (hs n) x))
          (weakHilbert (newtonPhaseDilation (hs n) (u n))) =
        Real.sqrt (s n) * ‖weakHilbert (u n) - weakHilbert x‖ := by
    calc
      _ = weakNorm (newtonPhaseDilation (hs n) (u n - x)) := by
        rw [dist_comm, dist_eq_norm, weakNorm, map_sub, map_sub]
      _ = _ := by rw [newtonPhaseDilation_weakNorm, weakNorm, map_sub]
  exact hFixed.congr_dist (hPrice.congr fun n => (hDist n).symm)

end QG.Scalar.Laboratory
