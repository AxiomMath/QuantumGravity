import QG.Scalar.Scattering.Transport.FieldPacketAdjoint
import QG.Scalar.Scattering.Delay.FieldDelayMesh
import QG.Scalar.Scattering.Delay.RadialDelayMotion
import QG.Scalar.Scattering.Delay.RadialDelayMotionCoordinates

/-! Field action of the close-position operation and its momentum and energy compressions. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology InnerProductSpace FourierTransform

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay LogMass

open private toShell toShell_preserving positionCoord from QG.Canonical.RadialDelay
open private closeMultiplier from QG.Scalar.Scattering.Delay.RadialDelayMotion
open private fourier_coordinate_ae from QG.Scalar.Scattering.Delay.RadialDelayMotionCoordinates
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {x : Realized c} {M : UpperMesh}
set_option autoImplicit false
set_option maxHeartbeats 850000

private abbrev DelayPositionL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Position n))

private def delayMomentumOperator {n : ℕ} (T : DelayPositionL2 n →L[ℂ] DelayPositionL2 n) :
    DelayPositionL2 n →L[ℂ] DelayPositionL2 n :=
  let F := Lp.fourierTransformₗᵢ (Position n) ℂ
  F.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp F.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private def delayMomentumPhase (c : Constants) {n : ℕ} (π : SignedPhasePartition n) (t : ℝ) :
    DelayPositionL2 n ≃ₗᵢ[ℂ] DelayPositionL2 n :=
  fieldPacketPhase (volume : Measure (Position n)) c (toShell_preserving n).measurable π t

private def delayFourierCoord (x : Realized c) {n : ℕ} (s : Spins n) :
    x.H.E →L[ℂ] DelayPositionL2 n :=
  (Lp.fourierTransformₗᵢ (Position n) ℂ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (positionCoord x s)

private theorem delayFourierCoord_phase (x : Realized c) {n : ℕ} (s : Spins n)
    {E : Shell n → ℝ} (hm : Measurable E)
    (hr : ∀ (σ : Equiv.Perm (Fin n)) z, E (z ∘ σ) = E z) (t : ℝ) (v : x.H.E) :
    ⇑(delayFourierCoord x s (fieldSectorPhase x hm t v)) =ᵐ[volume] fun z =>
      cis (-(t / c.hbar) * E (toShell z)) * delayFourierCoord x s v z := by
  filter_upwards [fourier_coordinate_ae x s (fieldSectorPhase x hm t v),
    fourier_coordinate_ae x s v, (toShell_preserving n).quasiMeasurePreserving.ae
      (fieldSectorPhase_wave x hm hr t v).1] with z h₁ h₂ h₃
  change delayFourierCoord x s (fieldSectorPhase x hm t v) z = _ at h₁
  change delayFourierCoord x s v z = _ at h₂
  rw [h₁, h₃, h₂]
  rfl

private theorem delayClose_assembly (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ)
    (v : x.H.E) :
    B x g n D v = ∑ s : Spins n, (delayFourierCoord x s).adjoint
      (delayMomentumOperator (closeMultiplier c g n D) (delayFourierCoord x s v)) := by
  unfold B
  simp only [sum_apply, comp_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right, adjoint_inner_right]
  let F := Lp.fourierTransformₗᵢ (Position n) ℂ
  change ⟪positionCoord x s w, closeMultiplier c g n D (positionCoord x s v)⟫_ℂ =
    ⟪F (positionCoord x s w), F (closeMultiplier c g n D (F.symm (F (positionCoord x s v))))⟫_ℂ
  rw [F.symm_apply_apply, F.inner_map_map]

/-- Lift the scalar relative-position limit through the installed Fock coordinates. -/
theorem fieldDelayB_of_positionClose (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ)
    (out : Bool)
    (hClose : ∀ {π : SignedPhasePartition n}, FieldMany π → ∀ u : DelayPositionL2 n,
      let U (t : ℝ) := delayMomentumPhase c π t
      ∃ w : DelayPositionL2 n, Tendsto (fun t =>
        closeMultiplier c g n D (𝓕⁻ (U t u)) - 𝓕⁻ (U t w)) (cocompact ℝ) (𝓝 0)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (B x g n D) := by
  classical
  apply FieldAction.families
  intro k e v
  by_cases hk : k = n
  · subst k
    obtain ⟨A, hA, hphase, hpartition⟩ := fieldSectorPhase_cells c e.measurable e.select
    let G (π : SignedPhasePartition n) := toShell ⁻¹' A π
    let u (s : Spins n) (π : SignedPhasePartition n) := (Lp.memLp (delayFourierCoord x s v)).indicator
      (((hA π).preimage (toShell_preserving n).measurable).nullMeasurableSet)
    let a (s : Spins n) (π : SignedPhasePartition n) : DelayPositionL2 n := (u s π).toLp _
    let J (s : Spins n) := delayFourierCoord x s
    let R := delayMomentumOperator (closeMultiplier c g n D)
    let U (π : SignedPhasePartition n) (t : ℝ) := delayMomentumPhase c π t
    let I := Finset.univ.filter (FieldMany (k := n))
    have hj (s : Spins n) (t : ℝ) :
        J s (e.family x v t) = ∑ π ∈ I, U π t (a s π) := by
      apply Lp.ext
      refine (delayFourierCoord_phase x s e.measurable e.symm t v).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_fun_finsetSum I (fun π => U π t (a s π))).symm
      have ha : ∀ᵐ z ∂(volume : Measure (Position n)), ∀ π, U π t (a s π) z =
          signedPhaseFactor c π t (toShell z) * (G π).indicator (J s v) z := by
        apply ae_all_iff.mpr
        intro π
        filter_upwards [fieldPacketPhase_ae _ c (toShell_preserving n).measurable π t (a s π),
          (u s π).coeFn_toLp] with z h₁ h₂
        exact h₁.trans (congrArg (_ * ·) h₂)
      filter_upwards [ha] with z hz
      obtain ⟨π, hp, hu⟩ := hpartition (toShell z)
      have hI : π ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.g, (hphase π _ hp).1, e.two, e.split⟩
      rw [Finset.sum_eq_single_of_mem π hI]
      · rw [hz, indicator_of_mem (show z ∈ G π from hp), (hphase π _ hp).2]
        rfl
      · intro ρ _ hρ
        rw [hz, indicator_of_notMem (show z ∉ G ρ from fun h => hρ (hu ρ h)), mul_zero]
    have hout (s : Spins n) (π : SignedPhasePartition n) (hπ : π ∈ I) :
        (fun t => (J s).adjoint (R (U π t (a s π)))) ∈ fieldClose out (fieldFamilies x) := by
      have hπ' := (Finset.mem_filter.mp hπ).2
      obtain ⟨b, hb⟩ := hClose hπ' (a s π)
      let F := Lp.fourierTransformₗᵢ (Position n) ℂ
      let T := (J s).adjoint.comp F.toContinuousLinearEquiv.toContinuousLinearMap
      apply fieldClose_of_sub (fieldClose_base out
        (fieldPacketAdjoint x (toShell_preserving n).measurable (J s)
          (delayFourierCoord_phase x s) hπ' b))
      have ht := (T.continuous.tendsto 0).comp (hb.mono_left (times_le_cocompact out))
      rw [map_zero] at ht
      refine ht.congr fun t => ?_
      change T (closeMultiplier c g n D (F.symm (U π t (a s π))) - F.symm (U π t b)) = _
      rw [map_sub]
      change (J s).adjoint (R (U π t (a s π))) - (J s).adjoint (F (F.symm (U π t b))) = _
      rw [F.apply_symm_apply]
      rfl
    have he : (fun t => B x g n D (e.family x v t)) =
        ∑ s : Spins n, ∑ π ∈ I, fun t => (J s).adjoint (R (U π t (a s π))) := by
      funext t
      rw [delayClose_assembly, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      change (J s).adjoint (R (J s (e.family x v t))) = _
      rw [hj, map_sum, map_sum, Finset.sum_apply]
    rw [he]
    exact (fieldClose out (fieldFamilies x)).sum_mem fun s _ =>
      (fieldClose out (fieldFamilies x)).sum_mem (hout s)
  · have hz : (fun t => B x g n D (e.family x v t)) = 0 := by
      funext t
      have hzero (s : Spins n) : delayFourierCoord x s (e.family x v t) = 0 := by
        apply Lp.ext
        filter_upwards [fourier_coordinate_ae x s (e.family x v t),
          (toShell_preserving n).quasiMeasurePreserving.ae (e.other x v t (Ne.symm hk)),
          Lp.coeFn_zero ℂ 2 (volume : Measure (Position n))] with z h₁ h₂ h₃
        change delayFourierCoord x s (e.family x v t) z = _ at h₁
        rw [h₁, h₂, h₃]
        rfl
      rw [delayClose_assembly]
      simp only [hzero, map_zero, Finset.sum_const_zero, Pi.zero_apply]
    rw [hz]
    exact (fieldClose out (fieldFamilies x)).zero_mem

/-- The momentum sandwich preserves any field action of its position operation. -/
theorem fieldDelayLna_of_B (x : Realized c) (d : Design c M) (n : ℕ) (a : ℤ) (out : Bool)
    (hB : FieldAction out (fieldFamilies x) (fieldFamilies x) (B x d.g n (d.D n))) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (Lna x d n a) :=
  ((fieldDelayPna x d n a out).mul hB).mul (fieldDelayPna x d n a out)

/-- The upper-cell compression preserves field actions of its finitely many occupations. -/
theorem fieldDelayLI_of_B (x : Realized c) (d : Design c M) (j : ℕ) (out : Bool)
    (hB : ∀ n, FieldAction out (fieldFamilies x) (fieldFamilies x) (B x d.g n (d.D n))) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (LI x d j) := by
  have hcell : MeasurableSet ((fun e : ℝ => e / c.mass) ⁻¹' M.cell j) :=
    measurableSet_Ico.preimage (measurable_id.div_const _)
  have hP : FieldAction out (fieldFamilies x) (fieldFamilies x) (cellProjection x M j) :=
    fieldFamilies_energy x hcell out
  exact (hP.mul (FieldAction.sum _ _ fun n _ => hB n)).mul hP

end QG.Scalar.Scattering
