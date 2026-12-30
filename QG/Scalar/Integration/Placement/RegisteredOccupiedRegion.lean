import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection
import QG.Scalar.Scattering.RadialRegistration

/-! The common occupied projection on the physical fitted carrier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Canonical.CellRegion
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open private carrier_perm realizedSectors from QG.Scalar.Scattering.UpperClock.Operators.UpperActiveProjection

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The multiplication projection onto the canonical occupied carrier. -/
def occupiedProjection (c : Constants) (W : Windows) (Ec : ℝ) : Op completedHilbert :=
  shellSetProjection (base c) (fun n => {k : Shell n | carrier c W Ec k})
    (carrier_measurable c W Ec) (fun _ => carrier_perm c W Ec)

theorem occupiedProjection_project (c : Constants) (W : Windows) (Ec : ℝ) :
    Body.project (occupiedProjection c W Ec) :=
  shellSetProjection_projection (base c) _ _ _

private theorem occupiedProjection_wave (c : Constants) (W : Windows) (Ec : ℝ)
    (n : ℕ) (u : completedHilbert.E) :
    (base c).F.wave n (occupiedProjection c W Ec u) =ᵐ[volume]
      fun k => if carrier c W Ec k then (base c).F.wave n u k else 0 :=
  shellSetProjection_wave (base c) _ _ _ n u

theorem occupiedProjection_support (c : Constants) (W : Windows) (Ec : ℝ) :
    ∀ u n, ∀ᵐ k ∂volume, ∀ σ,
      (base c).F.wave n (occupiedProjection c W Ec u) k σ ≠ 0 → carrier c W Ec k := by
  intro u n
  filter_upwards [occupiedProjection_wave c W Ec n u] with k hk σ hσ
  by_contra hOut
  rw [ite_eq_right hOut] at hk
  exact hσ (congrFun hk σ)

variable {c : Constants} {W : Windows} {a : ℝ} {m : ℕ}

/-- At the selected carrier start, the occupied and fitted active
projections have disjoint physical supports. -/
theorem occupiedProjection_active_zero (A : Data (base c) W a m) :
    let P : Op (base c).H := occupiedProjection c W A.carrierStart
    P * A.active = 0 ∧ A.active * P = 0 := by
  intro P
  have hLeft : P * A.active = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change P (A.active v) = 0
    apply wave_extensionality (base c).F
    intro n
    have hZero : (base c).F.wave n 0 =ᵐ[volume] 0 := by
      simpa only [realizedSectors, zero_smul] using
        (realizedSectors (base c)).wave_smul n 0 (0 : (base c).H.E)
    filter_upwards [occupiedProjection_wave c W A.carrierStart n (A.active v), A.wave n v,
      hZero] with k hp ha hz
    change (base c).F.wave n (occupiedProjection c W A.carrierStart (A.active v)) k =
      (base c).F.wave n 0 k
    rw [hp, ha, hz]
    change _ = (0 : Spins n → ℂ)
    by_cases hCarrier : carrier c W A.carrierStart k
    · have hInactive : k ∉ activeSet c W A.profiles a A.carrierStart m n := fun hActive =>
        (activeSet_excludes c W A.profiles a A.carrierStart m hActive).2 hCarrier
      rw [ite_eq_left hCarrier, ite_eq_right hInactive]
    · rw [ite_eq_right hCarrier]
  refine ⟨hLeft, ?_⟩
  have hP : IsSelfAdjoint P := (occupiedProjection_project c W A.carrierStart).1
  simpa only [star_mul, hP.star_eq, A.projection.1.star_eq, star_zero] using congrArg star hLeft

/-- Both orientations of an occupied unitary fix the original fitted
active subspace when its displacement is sandwiched by the carrier. -/
theorem occupiedProjection_fixes_active (A : Data (base c) W a m)
    (U : Unitary completedHilbert completedHilbert)
    (hSandwich : let P := occupiedProjection c W A.carrierStart
      ∀ u, U u - u = P (U (P u) - P u))
    (v : completedHilbert.E) : U (A.active v) = A.active v ∧ U.symm (A.active v) = A.active v := by
  let P := occupiedProjection c W A.carrierStart
  have hZero : P (A.active v) = 0 := DFunLike.congr_fun (occupiedProjection_active_zero A).1 v
  have hFix : U (A.active v) = A.active v := sub_eq_zero.mp (by
    change U (A.active v) - (show completedHilbert.E from A.active v) = 0
    rw [hSandwich (A.active v)]
    change P (U (P (A.active v)) - P (A.active v)) = 0
    rw [hZero, map_zero, sub_zero, map_zero])
  exact ⟨hFix, U.symm_apply_eq.mpr hFix.symm⟩

end QG.Scalar.Integration.RegisteredSplitting
