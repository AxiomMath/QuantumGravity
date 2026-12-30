import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustmentRealization
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedGramReality
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPhysicalMiddle

/-! Cubic order for the supported profile solving the physical fixed-total equation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Spectral

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private mixedAdjustmentProfile_bounded physicalRestCentre_vertex
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustmentRealization

/-- The physical weighted equation implies cubic order for the supported
profile whenever the groups realize the prescribed generator on the physical
finite-occupation domain. Both estimates in the cubic cancellation are
supplied in the same angular phase measure. -/
theorem exists_mixedAdjustmentProfile_cubic_of_realization (cap : ℕ → ℝ)
    (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData) (c : Constants), (∀ d, A.R d ≤ R d) →
        A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ {T : ℝ}, 0 ≤ T → ∀ (G : MixedAdjustmentGroups c T) (r : MixedAdjustmentTrial T),
          (∀ t : PositiveMassParameter,
            let P := physicalRestCentre c t
            ∃ S : Spectrum (fixedTotalOccupationSumHilbert P P.property),
              Stone S (G r t).U ∧
                ∃ hD : fixedTotalFiniteOccupations P P.property ≤ S.operator.domain,
                  ∀ u v : fixedTotalFiniteOccupations P P.property,
                    ⟪v.val, S.operator ⟨u.val, hD u.property⟩⟫_ℂ =
                      fixedTotalOccupationCoreElement (trialPrescribedBlock A c (mixedAdjustmentProfile r)) u v) →
          (∀ t : PositiveMassParameter,
            fixedTotalMixedDeflection A c (mixedAdjustmentProfile r) (continuousOn_mixedAdjustmentProfile r)
              (physicalRestCentre c t) (G r t) = deflection (orderedExponential c A t) t) →
          ∃ p B : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
            |mixedAdjustmentProfile r t| ≤ B * t^3 * (1 + |Real.log t|)^p := by
  obtain ⟨R₀, _, hR₀p, hR₀cap, hCubic⟩ := exists_mixedAdjustmentProfile_cubic_of_middle_column cap hcap
  obtain ⟨R₁, _, hR₁p, hR₁cap, hMiddle⟩ := exists_mixedAdjustmentPhysicalMiddle_sub_le R₀ hR₀p
  obtain ⟨R, hRa, hRp, hRcap, hColumn⟩ := exists_fixedTotalPhysicalMixedColumnLp R₁ hR₁p
  refine ⟨R, hRa, hRp, fun d => ((hRcap d).trans (hR₁cap d)).trans (hR₀cap d), ?_⟩
  intro A c hA hr hRs T hT G r hRealize hEq
  have hA₁ (d : ℕ) := (hA d).trans (hRcap d)
  have hA₀ (d : ℕ) := (hA₁ d).trans (hR₁cap d)
  obtain ⟨a, ha, D, hD, j, hMid⟩ :=
    hMiddle A hA₁ hr hRs c (T ^ (3/2 : ℝ)) (Real.rpow_nonneg hT _)
  obtain ⟨_, _, _, hCols⟩ := hColumn c
  let k := c.vertex * c.mass
  have hk : 0 < k := mul_pos (vertex_pos c) (planck_pos c)
  let e := min a (k⁻¹ ^ 2)
  have he : 0 < e := lt_min ha (sq_pos_of_pos (inv_pos.mpr hk))
  refine hCubic A c hA₀ hRs G r ?_ he hD j ?_ ?_
  · intro t
    have ht := hEq t
    change ‖mixedAdjustmentIsolated A c r t + mixedAdjustmentCorrection A c G r t‖ ^ 2 =
      deflection (orderedExponential c A t) t at ht
    unfold mixedAdjustmentIsolatedDefect mixedAdjustmentCoupledDefect
    linarith
  · intro t ht s hs
    obtain ⟨S, hS, hDom, hEntry⟩ := hRealize t
    exact hMid (mixedAdjustmentProfile r) (measurable_mixedAdjustmentProfile r)
      (mixedAdjustmentProfile_bounded hT r) t (ht.trans_le (min_le_left _ _)) (G r t) hS hDom hEntry s hs
  · intro t ht
    let P := physicalRestCentre c t
    have hz : c.vertex * invariantMass P < 1 := by
      rw [physicalRestCentre_vertex]
      have hSqrt := (Real.sqrt_lt' (inv_pos.mpr hk)).mpr (ht.trans_le (min_le_right _ _))
      exact (mul_lt_mul_of_pos_left hSqrt hk).trans_eq (mul_inv_cancel₀ hk.ne')
    exact ae_fixedTotalPhysicalMixedColumn_gram_im_eq_zero A c P hRs hz (hCols A hA hRs P hz).1

end QG.Scalar.Scattering
