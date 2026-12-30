import QG.Scalar.Scattering.AnnularFrames.CellAnnularCoherentBoost
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! Arbitrary physical Lorentz transformations of the weighted Fock occupations. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.LogMass

open private velocityCartesianMomentum velocityCartesianMomentum_quasi fockVelocityLabAmbient_valid
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularFockCarrier
open private ae_velocityRestLeg_ne_zero ae_velocityLabLeg_ne_zero transport_memLp transport_norm
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularScreenedCarrier
open private measurable_occupationTransport occupationTransport_add occupationTransport_smul
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationTransportSpin

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants}

private def outgoingSpin (ϑ : Cutoff) (A : Lorentz) {n : ℕ} (z : OccupationVelocitySpace n)
    (v : FixedTotalSpin n) : FixedTotalSpin n :=
  WithLp.toLp 2 (transport A.L (occupationVelocityShell ϑ z) v.ofLp)

private theorem outgoingSpin_norm (ϑ : Cutoff) (A : Lorentz) (n : ℕ) (f : VelocityLabSpin ϑ n) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n, ‖outgoingSpin ϑ A z (f.val z)‖ = ‖f.val z‖ := by
  filter_upwards [ae_velocityLabLeg_ne_zero ϑ n, f.prop.1] with z hz hs
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact transport_lorentz_norm_sq A hz hs

private theorem outgoingSpin_memLp (ϑ : Cutoff) (A : Lorentz) (n : ℕ) (f : VelocityLabSpin ϑ n) :
    MemLp (fun z => outgoingSpin ϑ A z (f.val z)) 2 (occupationVelocityProduct ϑ n) := by
  refine transport_memLp ?_ (outgoingSpin_norm ϑ A n f)
  apply (WithLp.measurable_toLp 2 (Spins (2+n) → ℂ)).comp
  exact Measurable.of_eval fun i => measurable_occupationTransport A
    (measurable_occupationVelocityShell ϑ n)
    (fun j => (PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) j).measurable.comp
      (Lp.stronglyMeasurable f.val).measurable) i

private def outgoingClass (ϑ : Cutoff) (A : Lorentz) (n : ℕ) (f : VelocityLabSpin ϑ n) :
    VelocitySpinAmbient ϑ n :=
  (outgoingSpin_memLp ϑ A n f).toLp _

private theorem ae_outgoingClass (ϑ : Cutoff) (A : Lorentz) (n : ℕ) (f : VelocityLabSpin ϑ n) :
    ⇑(outgoingClass ϑ A n f) =ᵐ[occupationVelocityProduct ϑ n] fun z => outgoingSpin ϑ A z (f.val z) :=
  MemLp.coeFn_toLp (outgoingSpin_memLp ϑ A n f)

private def outgoingIsometry (ϑ : Cutoff) (A : Lorentz) (n : ℕ) :
    VelocityLabSpin ϑ n →ₗᵢ[ℂ] VelocitySpinAmbient ϑ n where
  toFun := outgoingClass ϑ A n
  map_add' f g := by
    apply Lp.ext
    filter_upwards [ae_outgoingClass ϑ A n (f+g), ae_outgoingClass ϑ A n f, ae_outgoingClass ϑ A n g,
      Lp.coeFn_add f.val g.val, Lp.coeFn_add (outgoingClass ϑ A n f) (outgoingClass ϑ A n g)]
      with z hfg hf hg hi ho
    change outgoingClass ϑ A n (f+g) z = _
    rw [hfg, ho, Pi.add_apply, hf, hg]
    change outgoingSpin ϑ A z ((f.val + g.val) z) = _
    rw [hi, Pi.add_apply]
    simp only [outgoingSpin, WithLp.ofLp_add, occupationTransport_add A, WithLp.toLp_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [ae_outgoingClass ϑ A n (a • f), ae_outgoingClass ϑ A n f,
      Lp.coeFn_smul a f.val, Lp.coeFn_smul a (outgoingClass ϑ A n f)]
      with z haf hf hi ho
    change outgoingClass ϑ A n (a • f) z = (a • outgoingClass ϑ A n f) z
    rw [haf, ho, Pi.smul_apply, hf]
    change outgoingSpin ϑ A z ((a • f.val) z) = _
    rw [hi, Pi.smul_apply]
    simp only [outgoingSpin, WithLp.ofLp_smul, occupationTransport_smul A, WithLp.toLp_smul]
  norm_map' f := transport_norm (outgoingSpin_memLp ϑ A n f) (outgoingSpin_norm ϑ A n f)

private def fockLab (x : Realized c) (ϑ : Cutoff) (n : ℕ) :
    x.H.E →L[ℂ] VelocityLabSpin ϑ n := by
  let F : x.H.E →ₗ[ℂ] VelocityLabSpin ϑ n :=
    (fockVelocityLabAmbient x ϑ n).codRestrict _ (fockVelocityLabAmbient_valid x ϑ n)
  refine F.mkContinuous 1 fun v => ?_
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : ‖F v‖ = ‖fockVelocityRest x ϑ n v‖ :=
    ((velocityScreenedSpin ϑ n).norm_map (F v)).symm
  rw [h, fockVelocityRest_norm_sq]
  have hs := fock_sector_diagonal_hasSum x.F v
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum (2+n) fun m _ => sectorInner_diag_nonneg _

private theorem ae_fockLab_coherent (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    {f : Amp} (hf : Amplitude f) :
    ⇑(fockVelocityLabAmbient x ϑ n (x.F.expVec f)) =ᵐ[occupationVelocityProduct ϑ n]
      fun z => WithLp.toLp 2 (invariant c (exponentialSector f (2+n)) (occupationVelocityShell ϑ z)) := by
  filter_upwards [ae_fockVelocityLabAmbient x ϑ n (x.F.expVec f),
    (velocityCartesianMomentum_quasi c ϑ n).ae (x.F.exponential f hf (2+n))] with z hz hm
  rw [hz]
  change x.F.wave (2+n) (x.F.expVec f) (c.hbar⁻¹ • occupationVelocityShell ϑ z) =
    exponentialSector f (2+n) (c.hbar⁻¹ • occupationVelocityShell ϑ z) at hm
  apply congrArg (WithLp.toLp 2)
  funext i
  exact congrArg (fun w : Spins (2+n) → ℂ => (jac c (occupationVelocityShell ϑ z) : ℂ) * w i) hm

/-- In invariant lab momentum coordinates, an arbitrary Lorentz transformation
pulls back by the physical shell map and applies the full product spin transport. -/
theorem fockVelocityLab_boost (x : Realized c) (ϑ : Cutoff) (n : ℕ) (A : Lorentz) (v : x.H.E) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      fockVelocityLabAmbient x ϑ n (x.F.boost A v) (occupationVelocityAction A z) =
        outgoingSpin ϑ A z (fockVelocityLabAmbient x ϑ n v z) := by
  let G := occupationVelocityAction_measurePreserving ϑ A n
  let T : VelocitySpinAmbient ϑ n →ₗᵢ[ℂ] VelocitySpinAmbient ϑ n :=
    Lp.compMeasurePreservingₗᵢ ℂ (occupationVelocityAction A (n := n)) G
  let F := fockLab x ϑ n
  let L := (T.toContinuousLinearMap.comp
    ((velocitySpinSpace ϑ (occupationVelocityShell ϑ)).subtypeL.comp F)).comp
      (x.F.boost A).toLinearIsometry.toContinuousLinearMap
  let R := (outgoingIsometry ϑ A n).toContinuousLinearMap.comp F
  have hL (v : x.H.E) : ⇑(L v) =ᵐ[occupationVelocityProduct ϑ n]
      fun z => fockVelocityLabAmbient x ϑ n (x.F.boost A v) (occupationVelocityAction A z) :=
    Lp.coeFn_compMeasurePreserving (fockVelocityLabAmbient x ϑ n (x.F.boost A v)) G
  have hR (v : x.H.E) : ⇑(R v) =ᵐ[occupationVelocityProduct ϑ n]
      fun z => outgoingSpin ϑ A z (fockVelocityLabAmbient x ϑ n v z) := ae_outgoingClass ϑ A n (F v)
  have h : L = R := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨f, hf, rfl⟩
    apply Lp.ext
    have ho := G.quasiMeasurePreserving.ae (ae_fockLab_coherent x ϑ n (transform_valid A hf))
    rw [← x.F.helicity A f hf] at ho
    filter_upwards [hL (x.F.expVec f), hR (x.F.expVec f), ho, ae_fockLab_coherent x ϑ n hf,
      ae_velocityLabLeg_ne_zero ϑ n] with z hl hr ho hi hz
    change L (x.F.expVec f) z = R (x.F.expVec f) z
    rw [hl, hr, hi]
    change fockVelocityLabAmbient x ϑ n (x.F.boost A (x.F.expVec f)) (occupationVelocityAction A z) = _ at ho
    rw [ho, occupationVelocityShell_action]
    exact congrArg (WithLp.toLp 2) (invariant_coherentBoost c A f hz)
  exact (hL v).symm.trans (h ▸ hR v)

/-- In unit-rest coordinates the physical Fock boost is the residual rotation. -/
theorem fockVelocityRest_boost (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    (A : Lorentz) (v : x.H.E) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n,
      (fockVelocityRest x ϑ n (x.F.boost A v)).val (occupationVelocityAction A z) =
        WithLp.toLp 2 (transport (velocityRestRotation A z.2.1).L z.2.2
          ((fockVelocityRest x ϑ n v).val z).ofLp) := by
  let T := occupationVelocityAction A (n := n)
  let G := occupationVelocityAction_measurePreserving ϑ A n
  let f := fockVelocityLabAmbient x ϑ n v
  let F : VelocityLabSpin ϑ n := ⟨f, fockVelocityLabAmbient_valid x ϑ n v⟩
  let U := fockVelocityRest x ϑ n v
  have hU := ae_velocityScreenedSpin_symm ϑ U
  rw [show (velocityScreenedSpin ϑ n).symm U = F from (velocityScreenedSpin ϑ n).symm_apply_apply F] at hU
  filter_upwards [G.quasiMeasurePreserving.ae (ae_fockVelocityRest x ϑ n (x.F.boost A v)),
    G.quasiMeasurePreserving.ae (ae_fockVelocityLabAmbient x ϑ n (x.F.boost A v)),
    hU, U.prop.1, ae_velocityRestLeg_ne_zero ϑ n, fockVelocityLab_boost x ϑ n A v]
    with z hz hl hu hs hn hb
  let S := velocityRestRotation A z.2.1
  let g : FixedTotalSpin n := WithLp.toLp 2 (transport S.L z.2.2 (U.val z).ofLp)
  have hg : SpinScreened (T z).2.2 g.ofLp := transport_lorentz_screen S hn hs
  have hg' : ∀ i, (T z).2.2 i ≠ 0 := fun i => momentum_ne_zero S (hn i)
  have ht : outgoingSpin ϑ A z (f z) = velocitySpinToLab (T z) g := by
    apply WithLp.ofLp_injective 2
    change transport A.L (occupationVelocityShell ϑ z) (f z).ofLp = _
    rw [show f z = velocitySpinToLab z (U.val z) from hu]
    exact occupationVelocity_transport_action ϑ A z hn _
  change fockVelocityLabAmbient x ϑ n (x.F.boost A v) (T z) = _ at hl
  rw [hz, ← hl, hb, ht]
  exact velocitySpinToRest_toLab ϑ (T z) hg' hg

end QG.Scalar.Scattering.AnnularFrame
