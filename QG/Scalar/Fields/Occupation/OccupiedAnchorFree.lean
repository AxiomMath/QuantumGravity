import QG.Scalar.Fields.Occupation.OccupiedAnchorRows
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPrefixGroup

/-! Both signed free ends of the literal occupied anchor. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Canonical Canonical.RadialDelay Recognition Scattering Scattering.BoundedInteraction QG.Spectral
open private countAverage_integrable countConjugation countSpectralPhase
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountAverage
open QG.Scalar.Integration.RegisteredNearby
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c}

private theorem bounded_free_commute {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    (t : ℝ) (v : x.H.E) :
    x.F.energy.bounded f (x.F.free t v) = x.F.free t (x.F.energy.bounded f v) := by
  rw [Fock.free, boundedMul _ hf (forwardBB _ _), boundedMul _ (forwardBB _ _) hf, mul_comm]

/-- The energy cut and the occupied carrier preserve strong right-mask decay. -/
theorem anchorNearby_free_tendsto (W : Windows) (start : ℝ) (π : ℝ → ℂ)
    (hπ : IsBoundedBorel π) (near : Op x.H)
    (hNear : ∀ v, Tendsto (fun t => near (x.F.free t v)) (cocompact ℝ) (𝓝 0))
    (v : x.H.E) :
    Tendsto (fun t => anchorNearby W start π near (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  let P := OuterLowCountInstalled.occupiedCarrier x W start
  let M := x.F.energy.bounded π
  have h := ((M * P).continuous.tendsto 0).comp (hNear (P (M v)))
  rw [map_zero] at h
  refine h.congr (fun t => ?_)
  change M (P (near (x.F.free t (P (M v))))) = M (P (near (P (M (x.F.free t v)))))
  rw [bounded_free_commute hπ]
  have hP := DFunLike.congr_fun (occupiedCarrier_bounded_commute (x := x) W start
    (forwardBB c.hbar t)).eq (M v)
  change P (x.F.free t (M v)) = x.F.free t (P (M v)) at hP
  rw [hP]

/-- Strong right-mask decay passes through the clipped bounded generator
and its Bochner average at the original energy scale. -/
theorem anchorGenerator_free_tendsto (W : Windows) (start δ : ℝ) (χ π : ℝ → ℂ)
    (hπ : IsBoundedBorel π) (near shellSum : Op x.H)
    (hNear : ∀ v, Tendsto (fun t => near (x.F.free t v)) (cocompact ℝ) (𝓝 0))
    (clip : ℝ → ℝ) {ψ : ℝ → ℂ} (hψ : Integrable ψ) (v : x.H.E) :
    Tendsto (fun t => anchorGenerator W start δ χ π near shellSum clip hψ (x.F.free t v))
      (cocompact ℝ) (𝓝 0) := by
  let P := OuterLowCountInstalled.occupiedCarrier x W start
  let N := x.F.energy.bounded χ
  let B := anchorNearby W start π near
  let C := B * cfc clip (P * N * shellSum * N * P)
  let T := C * B
  let f (t s : ℝ) := ψ s • countConjugation x.F.energy δ T (x.F.free t v) s
  change Tendsto (fun t => ∫ s, f t s) (cocompact ℝ) (𝓝 0)
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  rw [← integral_zero ℝ x.H.E]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s => ‖ψ s‖ * (‖T‖ * ‖v‖))
    (.of_forall fun t => (countAverage_integrable x.F.energy δ T hψ (x.F.free t v)).aestronglyMeasurable)
    (.of_forall fun t => ae_of_all _ fun s => ?_) (hψ.norm.mul_const _) (ae_of_all _ fun s => ?_)
  · change ‖ψ s • countConjugation x.F.energy δ T (x.F.free t v) s‖ ≤ _
    rw [norm_smul, countConjugation, LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [LinearIsometryEquiv.norm_map, free_norm] using
        T.le_opNorm (countSpectralPhase x.F.energy (-s/δ) (x.F.free t v))) (norm_nonneg _)
  · let L := ψ s • (x.F.energy.bounded (wave (s/δ)) * C)
    have h := L.continuous.tendsto 0 |>.comp (anchorNearby_free_tendsto W start π hπ near hNear
      (x.F.energy.bounded (wave (-s/δ)) v))
    rw [map_zero] at h
    refine h.congr (fun t => ?_)
    change ψ s • x.F.energy.bounded (wave (s/δ))
        (C (B (x.F.free t (x.F.energy.bounded (wave (-s/δ)) v)))) =
      ψ s • x.F.energy.bounded (wave (s/δ))
        (C (B (x.F.energy.bounded (wave (-s/δ)) (x.F.free t v))))
    rw [bounded_free_commute (waveBB _)]

/-- At each dyad a nonzero position distance suffices for both signed
free limits of the averaged cubic, before summing the colour. -/
theorem occupiedAnchorRow_free (c : Constants) (W : Windows) (Ec : ℝ) (g : Bump)
    (D : ℕ → ℝ) (cut : ShearCut) (j : ℕ) (hD : D j ≠ 0) :
    CellFrame.decaysOnFree (base c) (occupiedAnchorRow c W Ec g D cut j) := by
  intro out v
  have ht : Tendsto (fun t => occupiedAnchorRow c W Ec g D cut j ((base c).F.free t v))
      (cocompact ℝ) (𝓝 0) :=
    anchorGenerator_free_tendsto W Ec _ _ _ (anchorPi_borel c _ _) _ _
      (nearbyFull_free (base c) g hD) _ wickVertexPlateauWindow_integrable v
  rw [cocompact_eq_atBot_atTop] at ht
  cases out
  · exact ht.mono_left le_sup_left
  · exact ht.mono_left le_sup_right

end QG.Scalar.Fields.OccupiedSandwich
