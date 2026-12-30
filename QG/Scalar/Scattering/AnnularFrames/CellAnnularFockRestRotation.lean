import QG.Scalar.Scattering.AnnularFrames.CellAnnularCommonMassMeasure

/-! The physical rest-Lorentz action in each weighted occupation chart. -/

noncomputable section

open Filter Function MeasureTheory

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.LogMass QG.Scalar.Binding
open BindingSourceRotation (spinMix wave_boost_rest)

open private reserve_spinMix_transport
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private velocityCartesianMomentum velocityCartesianMomentum_quasi fockVelocityLabAmbient_valid
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFockCarrier
open private ae_velocityRestLeg_ne_zero from QG.Scalar.Scattering.AnnularFrames.CellAnnularScreenedCarrier

variable {c : Constants}

theorem fockVelocityRest_rotation (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    (A : Lorentz) (hA : A.L (1,0) = (1,0)) (v : x.H.E) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      (fockVelocityRest x ϑ n (x.F.boost A v)).val (occupationVelocityAction A z) =
        WithLp.toLp 2 (transport (velocityRestRotation A z.2.1).L z.2.2
          ((fockVelocityRest x ϑ n v).val z).ofLp) := by
  let T := occupationVelocityAction A (n := n)
  let p := occupationVelocityShell ϑ (n := n)
  let R := (vacancyLorentzRotation A hA).val
  let k := velocityCartesianMomentum c ϑ (n := n)
  let G := occupationVelocityAction_measurePreserving ϑ A n
  let f := fockVelocityLabAmbient x ϑ n v
  let F : VelocityLabSpin ϑ n := ⟨f, fockVelocityLabAmbient_valid x ϑ n v⟩
  let U := fockVelocityRest x ϑ n v
  have hU := ae_velocityScreenedSpin_symm ϑ U
  have hUV : (velocityScreenedSpin ϑ n).symm U = F :=
    (velocityScreenedSpin ϑ n).symm_apply_apply F
  rw [hUV] at hU
  have hv := fockVelocityLabAmbient_valid x ϑ n v
  filter_upwards [G.quasiMeasurePreserving.ae (ae_fockVelocityRest x ϑ n (x.F.boost A v)),
    ae_fockVelocityLabAmbient x ϑ n v, hU, hv.1, U.prop.1,
    ae_velocityRestLeg_ne_zero ϑ n,
    G.quasiMeasurePreserving.ae
      ((velocityCartesianMomentum_quasi c ϑ n).ae (wave_boost_rest x.F A hA (2+n) v))]
    with z hz hf hu hs hrest hne hrot
  have hmomentum (a : Space3) : momentumMap A a = R a := by
    simp [momentumMap, vacancyLorentzRotation_apply A hA, R, nullVec]
  have hp : p (T z) = R ∘ p z := by
    change occupationVelocityShell ϑ (occupationVelocityAction A z) = _
    rw [occupationVelocityShell_action]
    exact funext fun i => hmomentum (p z i)
  have hk : k (T z) = R ∘ k z := by
    change c.hbar⁻¹ • p (T z) = R ∘ (c.hbar⁻¹ • p z)
    rw [hp]
    exact funext fun i => (R.map_smul c.hbar⁻¹ (p z i)).symm
  have hJac : jac c (p (T z)) = jac c (p z) := by
    rw [hp]
    simp [jac, R.norm_map]
  have hApre : vacancyShellIsometry R.symm (2+n) (k (T z)) = k z := by
    rw [hk]
    exact funext fun i => R.symm_apply_apply (k z i)
  have hrot' : x.F.wave (2+n) (x.F.boost A v) (k (T z)) =
      spinMix R (x.F.wave (2+n) v (k z)) := by
    funext i
    have h := hrot i
    change x.F.wave (2+n) (x.F.boost A v) (k (T z)) i = _ at h
    rw [hApre] at h
    exact h
  have hLab : invariant c (x.F.wave (2+n) (x.F.boost A v)) (p (T z)) =
      transport A.L (p z) (f z).ofLp := by
    have hl : SpinScreened (p z) (f z).ofLp := hs
    rw [← reserve_spinMix_transport A hA hl, hf]
    change (fun i => (jac c (p (T z)) : ℂ) * x.F.wave (2+n) (x.F.boost A v) (k (T z)) i) =
      spinMix R (fun i => (jac c (p z) : ℂ) * x.F.wave (2+n) v (k z) i)
    rw [hJac, hrot']
    funext i
    simp only [spinMix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  let S := velocityRestRotation A z.2.1
  let g : FixedTotalSpin n := WithLp.toLp 2 (transport S.L z.2.2 (U.val z).ofLp)
  have hg : SpinScreened (T z).2.2 g.ofLp :=
    transport_lorentz_screen S hne hrest
  have hg' : ∀ i, (T z).2.2 i ≠ 0 := fun i => momentum_ne_zero S (hne i)
  have hSpin : WithLp.toLp 2 (invariant c (x.F.wave (2+n) (x.F.boost A v)) (p (T z))) =
      velocitySpinToLab (T z) g := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_toLp, velocitySpinToLab, hLab]
    rw [show f z = velocitySpinToLab z (U.val z) from hu]
    exact occupationVelocity_transport_action ϑ A z hne _
  rw [hz, hSpin]
  exact velocitySpinToRest_toLab ϑ (T z) hg' hg

end QG.Scalar.Scattering.AnnularFrame
