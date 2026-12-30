import QG.Scalar.Integration.LocalTests.RegisteredNearbyPhase
import QG.Scalar.Scattering.Delay.FieldDelayMeshClose
import QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts

/-! Field action of the compressed sixteen-leg position multiplier. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay

open private toShell toShell_preserving positionCoord from QG.Canonical.RadialDelay
open private delayMomentumOperator
  from QG.Scalar.Scattering.Delay.FieldDelayMeshClose
open private fourier_coordinate_ae from QG.Scalar.Scattering.Delay.RadialDelayMotionCoordinates
open private fieldTrialPort_actions from QG.Scalar.Scattering.UpperClock.Operators.FieldTrialCartesianPorts
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

set_option autoImplicit false

/-- Compress the nearby-position multiplier through sector ports whose Fourier
coordinates are fixed pointwise multiples of the physical wave. -/
theorem nearbyCompression_field {c : Constants} (x : Realized c) (g : Bump) {n : ℕ} (D : ℝ)
    (S : Finset (Fin n)) (out : Bool)
    (P : Spins n → x.H.E →L[ℂ] Lp ℂ 2 (volume : Measure (Position n)))
    (a : Position n → ℂ)
    (hP : ∀ s v, (𝓕 (P s v) : Lp ℂ 2 (volume : Measure (Position n))) =ᵐ[volume]
      fun z => a z * x.F.wave n v (toShell z) s) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (∑ s : Spins n, (P s).adjoint.comp ((nearbyMultiplier c g D S).comp (P s))) := by
  let μ := (volume : Measure (Position n))
  let hq := (toShell_preserving n).measurable
  let F := Lp.fourierTransformₗᵢ (Position n) ℂ
  let M := nearbyMultiplier c g D S
  let R := delayMomentumOperator M
  let J (s : Spins n) := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (P s)
  have hR : FieldAction out (fieldTrialPackets μ c hq) (fieldTrialPackets μ c hq) R := by
    apply FieldAction.span
    rintro _ ⟨π, hp, u, rfl⟩
    let U (t : ℝ) := fieldPacketPhase μ c hq π t
    obtain ⟨v, hv⟩ := nearbyMultiplier_limit c g D S hp u
    refine fieldClose_of_sub (fieldClose_base out (fieldTrialPackets_mem μ c hq hp v)) ?_
    have h := (F.continuous.tendsto 0).comp (hv.mono_left (times_le_cocompact out))
    rw [map_zero] at h
    refine h.congr fun t => ?_
    change F (M (F.symm (U t u)) - F.symm (U t v)) = F (M (F.symm (U t u))) - U t v
    rw [map_sub, F.apply_symm_apply]
  have hJ (s : Spins n) :
      FieldAction out (fieldFamilies x) (fieldTrialPackets μ c hq) (J s) ∧
        FieldAction out (fieldTrialPackets μ c hq) (fieldFamilies x) (J s).adjoint := by
    apply fieldTrialPort_actions x hq (J s) (Equiv.refl (Fin n)) out
    · intro E hm he t v
      filter_upwards [hP s (fieldSectorPhase x hm t v), hP s v,
        (toShell_preserving n).quasiMeasurePreserving.ae
          (fieldSectorPhase_wave x hm he t v).1] with z hPhase hInput hWave
      change J s (fieldSectorPhase x hm t v) z = _ at hPhase
      change J s v z = _ at hInput
      rw [hPhase, hWave, hInput]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_left_comm _ _ _
    · intro k hk e v t
      apply Lp.ext
      filter_upwards [hP s (e.family x v t),
        (toShell_preserving n).quasiMeasurePreserving.ae (e.other x v t hk.symm),
        Lp.coeFn_zero ℂ 2 μ] with z hCoord hWave hZero
      change J s (e.family x v t) z = _ at hCoord
      rw [hCoord, hWave, hZero]
      exact mul_zero _
  have hAssembly :
      (∑ s : Spins n, (P s).adjoint.comp (M.comp (P s))) =
        ∑ s : Spins n, (J s).adjoint.comp (R.comp (J s)) := by
    ext v : 1
    simp only [sum_apply, comp_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    apply ext_inner_left ℂ
    intro w
    rw [adjoint_inner_right, adjoint_inner_right]
    change ⟪P s w, M (P s v)⟫_ℂ = ⟪F (P s w), F (M (F.symm (F (P s v))))⟫_ℂ
    rw [F.symm_apply_apply, F.inner_map_map]
  rw [hAssembly]
  exact FieldAction.sum _ _ fun s _ => (hJ s).2.comp (hR.comp (hJ s).1)

/-- The nearby-position multiplier compressed to a physical sector acts on
the split field families at either time end. -/
theorem nearbySector_field {c : Constants} (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ)
    (out : Bool) : FieldAction out (fieldFamilies x) (fieldFamilies x) (nearbySector x g n D) := by
  apply nearbyCompression_field x g D Finset.univ out (positionCoord x) (fun _ => 1)
  intro s v
  simpa only [one_mul] using fourier_coordinate_ae x s v


end QG.Scalar.Integration.RegisteredNearby
