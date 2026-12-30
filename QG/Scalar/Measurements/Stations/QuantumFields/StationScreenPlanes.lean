import QG.Scalar.Scattering.UpperClock.Operators.UpperFitSpectral
import QG.Scalar.Measurements.Stations.Rays.StationPolarDomain
import QG.Scalar.Measurements.Stations.Rays.StationPolarSign
import QG.Scalar.Measurements.Stations.QuantumFields.StationSpectralLists
import QG.Scalar.Measurements.Stations.QuantumFields.StationSpectralApprox

/-! Simultaneous plane approximation for an arbitrary closed real subspace. -/

noncomputable section

open QG.ScalarModel QG.Recognition QG.Scalar.Scattering QG.Scalar.Laboratory.Enlargement
open scoped ClosedSubmodule InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Include the positive bands of the difference of the two real projections
through both projections, and include both extreme eigenspaces. Only the
central directions have to be adjoined for complex density. -/
theorem stationScreenPlanes (H : Hilbert) (K : ClosedSubmodule ℝ H.E) :
    ∃ D : Submodule ℝ H.E, D ≤ K.toSubmodule ⊔ K.symplComp.toSubmodule ∧
      Dense (complexDomain (D ⊔ (K.toSubmodule ⊓ K.symplComp.toSubmodule))) ∧
      StationPlaneApproximation K D := by
  classical
  obtain ⟨S,hs,hS,hContr,-⟩ := stationPolarDifference K
  have hNorm : ‖S‖ ≤ 1 := S.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact hContr x
  obtain ⟨E,hE⟩ := exists_fitOverlap_spectral (H := H) S hS
  have hOne : ‖(1 : Op H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hBound (z : spectrum ℂ S) : ‖z.val‖ ≤ 1 :=
    (spectrum.norm_le_norm_mul_of_mem z.property).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hNorm).trans hOne)
  have hf : IsBoundedBorel (Subtype.val : spectrum ℂ S → ℂ) :=
    ⟨measurable_subtype_coe, 1, hBound⟩
  have hr (z : spectrum ℂ S) : ((z.val.re : ℝ) : ℂ) = z.val :=
    hS.spectrumRestricts.rightInvOn z.property
  have ht (z : spectrum ℂ S) : |z.val.re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hBound z)
  have hSelf : IsSelfAdjoint (E.bounded Subtype.val) := hE.symm ▸ hS
  have hSpec (x : H.E) : E.bounded Subtype.val x =
      K.toSubmodule.starProjection x - K.symplComp.toSubmodule.starProjection x :=
    (DFunLike.congr_fun hE x).trans (hs x)
  obtain ⟨D,hBand,hEnds,hList⟩ := stationSpectralLists E hf
    K.toSubmodule.starProjection K.symplComp.toSubmodule.starProjection
  have hPlanes := stationSpectralApprox K E hf hr hSelf hSpec D hList
  refine ⟨D,?_,stationPolarDomain K _ hSpec D
    (stationPolarSign K E hf (fun z => ⟨hr z,ht z⟩) hSelf hSpec D hBand hEnds),hPlanes⟩
  intro x hx
  obtain ⟨L,G,-,-,hL,hG,h,-⟩ := hPlanes {x} (by simpa only [Finset.mem_singleton,
    forall_eq] using hx) 1 zero_lt_one
  exact (show L ⊔ G ≤ K.toSubmodule ⊔ K.symplComp.toSubmodule from sup_le_sup hL hG)
    (h x (Finset.mem_singleton_self _))

end QG.Scalar.Measurements.Stations
