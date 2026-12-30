import QG.Scalar.Scattering.UpperClock.TrialRows.FieldInducedCuts
import QG.Scalar.Scattering.Transport.FieldAction
import QG.Scalar.Scattering.Radial.RadialTranslateComposition

/-! Algebra of induced operators and its equivalence with field-closure preservation. -/

noncomputable section
open Filter QG.ScalarModel ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering.PhaseRealization

open private PhaseRealization.inducedIntertwines_add PhaseRealization.inducedIntertwines_mul
  from QG.Scalar.Scattering.UpperClock.TrialRows.FieldInducedCuts
open private times_neBot from QG.Scalar.Scattering.Radial.RadialTranslateComposition

variable {ι : Type*} {l : Filter ι} {G H : Hilbert}
  {J : PhaseRealization l G H} {A A' : Op H} {B B' : Op G}
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem intertwines_one (J : PhaseRealization l G H) : J.Intertwines J (1 : Op H) (1 : Op G) := by
  intro v
  simpa only [one_apply_eq_self, sub_self, norm_zero] using tendsto_const_nhds (x := (0 : ℝ))

theorem Intertwines.add (h : J.Intertwines J A B) (h' : J.Intertwines J A' B') :
    J.Intertwines J (A + A') (B + B') := PhaseRealization.inducedIntertwines_add h h'

theorem Intertwines.mul (h : J.Intertwines J A B) (h' : J.Intertwines J A' B') :
    J.Intertwines J (A * A') (B * B') := PhaseRealization.inducedIntertwines_mul h h'

theorem Intertwines.sub (h : J.Intertwines J A B) (h' : J.Intertwines J A' B') :
    J.Intertwines J (A - A') (B - B') := by
  intro v
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have he := (tendsto_zero_iff_norm_tendsto_zero.mpr (h v)).sub
    (tendsto_zero_iff_norm_tendsto_zero.mpr (h' v))
  rw [sub_zero] at he
  refine he.congr fun t => ?_
  simp only [sub_apply, map_sub]
  abel

theorem Intertwines.smul (h : J.Intertwines J A B) (a : ℂ) : J.Intertwines J (a • A) (a • B) := by
  intro v
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  have he := ((continuous_const_smul a).tendsto (0 : H.E)).comp
    (tendsto_zero_iff_norm_tendsto_zero.mpr (h v))
  rw [smul_zero] at he
  refine he.congr fun t => ?_
  simp only [Function.comp_apply, smul_sub, smul_apply, map_smul]

private theorem realizingVector_unique [l.NeBot] (J : PhaseRealization l G H) {f : ι → H.E}
    {v w : G.E} (hv : Tendsto (fun t => f t - J.family t v) l (𝓝 0))
    (hw : Tendsto (fun t => f t - J.family t w) l (𝓝 0)) : v = w := by
  have h := hw.sub hv
  rw [sub_zero] at h
  have he : Tendsto (fun t => J.family t (v - w)) l (𝓝 0) := by
    refine h.congr fun t => ?_
    rw [map_sub]
    abel
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique (J.norm_tendsto (v - w))
    (tendsto_zero_iff_norm_tendsto_zero.mp he)))

theorem Intertwines.unique [l.NeBot] (h : J.Intertwines J A B) (h' : J.Intertwines J A B') : B = B' :=
  ContinuousLinearMap.ext fun v => realizingVector_unique J
    (tendsto_zero_iff_norm_tendsto_zero.mpr (h v)) (tendsto_zero_iff_norm_tendsto_zero.mpr (h' v))

theorem Intertwines.selfAdjoint [l.NeBot] (h : J.Intertwines J A B) (hA : IsSelfAdjoint A) :
    IsSelfAdjoint B :=
  J.adjoint_eq_of_intertwines J h (hA.adjoint_eq.symm ▸ h)

theorem Intertwines.projection [l.NeBot] (h : J.Intertwines J A B) (hA : IsStarProjection A) :
    IsStarProjection B := by
  have hmul : J.Intertwines J A (B * B) := hA.isIdempotentElem.eq ▸ h.mul h
  exact ⟨hmul.unique h, h.selfAdjoint hA.isSelfAdjoint⟩

/-- A bounded operator preserves the field closure exactly when it admits a
bounded induced action on the Hilbert space realizing that closure. -/
theorem fieldAction_iff {out : Bool} (J : PhaseRealization (times out) G H)
    (P : Submodule ℂ (ℝ → H.E))
    (hP : ∀ u : ℝ → H.E, u ∈ fieldClose out P ↔
      ∃ v : G.E, Tendsto (fun t => ‖u t - J.family t v‖) (times out) (𝓝 0)) (A : Op H) :
    FieldAction out P P A ↔ ∃ B : Op G, J.Intertwines J A B := by
  let _ := times_neBot out
  constructor
  · intro hA
    have hExists (v : G.E) : ∃ w : G.E,
        Tendsto (fun t => ‖A (J.family t v) - J.family t w‖) (times out) (𝓝 0) := by
      have hJ : (fun t => J.family t v) ∈ fieldClose out P := (hP _).mpr ⟨v, by
        simpa only [sub_self, norm_zero] using tendsto_const_nhds (x := (0 : ℝ))⟩
      exact (hP _).mp (hA.close hJ)
    choose b hb using hExists
    let L : G.E →ₗ[ℂ] G.E :=
      { toFun := b
        map_add' := by
          intro v w
          refine realizingVector_unique J (tendsto_zero_iff_norm_tendsto_zero.mpr (hb (v+w))) ?_
          have he := (tendsto_zero_iff_norm_tendsto_zero.mpr (hb v)).add
            (tendsto_zero_iff_norm_tendsto_zero.mpr (hb w))
          rw [add_zero] at he
          refine he.congr fun t => ?_
          simp only [map_add]
          abel
        map_smul' := by
          intro a v
          refine realizingVector_unique J (tendsto_zero_iff_norm_tendsto_zero.mpr (hb (a • v))) ?_
          have he := ((continuous_const_smul a).tendsto (0 : H.E)).comp
            (tendsto_zero_iff_norm_tendsto_zero.mpr (hb v))
          rw [smul_zero] at he
          refine he.congr fun t => ?_
          simp only [RingHom.id_apply, Function.comp_apply, smul_sub, map_smul] }
    have hBound (v : G.E) : ‖L v‖ ≤ ‖A‖ * ‖v‖ := by
      change ‖b v‖ ≤ _
      have he := ((J.norm_tendsto v).const_mul ‖A‖).add (hb v)
      rw [add_zero] at he
      apply le_of_tendsto_of_tendsto' (J.norm_tendsto (b v)) he
      intro t
      have ht := norm_sub_le (A (J.family t v)) (A (J.family t v) - J.family t (b v))
      rw [sub_sub_cancel] at ht
      exact ht.trans (add_le_add (A.le_opNorm _) le_rfl)
    exact ⟨L.mkContinuous ‖A‖ hBound, hb⟩
  · rintro ⟨B, hB⟩ u hu
    obtain ⟨v, hv⟩ := (hP u).mp (fieldClose_base out hu)
    apply (hP _).mpr
    refine ⟨B v, tendsto_zero_iff_norm_tendsto_zero.mp ?_⟩
    have h₁ := (A.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.mpr hv)
    have h₂ := tendsto_zero_iff_norm_tendsto_zero.mpr (hB v)
    rw [map_zero] at h₁
    have he := h₁.add h₂
    rw [add_zero] at he
    refine he.congr fun t => ?_
    simp only [Function.comp_apply, map_sub]
    abel

end QG.Scalar.Scattering.PhaseRealization
