import QG.Scalar.Scattering.AnnularFrames.CellAnnularCartesianCarrier
import QG.Scalar.Scattering.AnnularFrames.CellAnnularScreenedCarrier
import QG.Scalar.Scattering.Radial.Injections
import QG.Boson.Completion

/-! The actual Fock occupation and its onto screened invariant velocity representation. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Function
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.LogMass

set_option maxHeartbeats 950000

open private packWave packWave_memLp sectorOfWave_norm_sq from QG.Boson.Completion
open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections
open private packet_ac_volume packet_volume_ac
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularCartesianCarrier
open private occupationVelocityShell_perm from QG.Scalar.Scattering.AnnularFrames.CellAnnularScreenedCarrier

variable {c : Constants} {n : ℕ}

private def velocityCartesianMomentum (c : Constants) (ϑ : Cutoff) (z : OccupationVelocitySpace n) :
    Shell (2+n) :=
  c.hbar⁻¹ • occupationVelocityShell ϑ z

private theorem velocityCartesianMomentum_quasi (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    QuasiMeasurePreserving (velocityCartesianMomentum c ϑ (n := n))
      (occupationVelocityProduct ϑ n) (volume : Measure (Shell (2+n))) := by
  let h := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    (inv_ne_zero c.quantum.ne')
  exact h.comp ((measurePreserving_occupationVelocityShell ϑ n).quasiMeasurePreserving.mono
    (AbsolutelyContinuous.refl _) (packet_ac_volume n))

private def cartesianVelocityCoordinates (c : Constants) (ϑ : Cutoff) (k : Shell (2+n)) :
    OccupationVelocitySpace n :=
  occupationVelocityCoordinates ϑ (c.hbar • k)

private theorem cartesianVelocityCoordinates_quasi (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    QuasiMeasurePreserving (cartesianVelocityCoordinates c ϑ (n := n))
      (volume : Measure (Shell (2+n))) (occupationVelocityProduct ϑ n) := by
  let h := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n))) c.quantum.ne'
  exact (measurePreserving_occupationVelocityCoordinates ϑ n).quasiMeasurePreserving.comp
    (h.mono (AbsolutelyContinuous.refl _) (packet_volume_ac n))

private theorem cartesianVelocityCoordinates_perm (c : Constants) (ϑ : Cutoff)
    (σ : Equiv.Perm (Fin (2+n))) (k : Shell (2+n)) :
    cartesianVelocityCoordinates c ϑ (k ∘ σ) =
      velocityPacketPerm σ (cartesianVelocityCoordinates c ϑ k) := by
  have hp (p : Shell (2+n)) : total (p ∘ σ) = total p := by
    unfold total
    exact Equiv.sum_comp σ (fun i => nullVec (p i))
  have hk : c.hbar • (k ∘ σ) = (c.hbar • k) ∘ σ := rfl
  unfold cartesianVelocityCoordinates occupationVelocityCoordinates occupationLogMassCoordinates
    velocityFromLog velocityPacketPerm
  have hr (p : Shell (2+n)) : restShape (p ∘ σ) = restShape p ∘ σ := by
    funext i
    unfold restShape
    rw [hp]
    rfl
  rw [hk, hp, hr]

private theorem ae_velocityCartesianMomentum_inverse (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure (Shell (2+n))),
      velocityCartesianMomentum c ϑ (cartesianVelocityCoordinates c ϑ k) = k := by
  have h := (ae_occupationVelocityShell_coordinates c ϑ n).filter_mono (packet_volume_ac n).ae_le
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n))) c.quantum.ne'
  filter_upwards [hq.ae h] with k hk
  have he : occupationVelocityShell ϑ (cartesianVelocityCoordinates c ϑ k) = c.hbar • k := hk
  rw [velocityCartesianMomentum, he, inv_smul_smul₀ c.quantum.ne']

private theorem jac_perm (c : Constants) (σ : Equiv.Perm (Fin (2+n))) (p : Shell (2+n)) :
    jac c (p ∘ σ) = jac c p := by
  unfold jac
  exact Equiv.prod_comp σ (fun l => Real.sqrt ((2 * Real.pi) ^ 3 * 2 * ‖p l‖ / c.hbar ^ 3))

private abbrev CartesianOccupationLp (n : ℕ) :=
  Lp (FixedTotalSpin n) 2 (volume : Measure (Shell (2+n)))

private def cartesianVelocityLp (c : Constants) (ϑ : Cutoff) (n : ℕ) :
    CartesianOccupationLp n ≃ₗᵢ[ℂ] VelocitySpinAmbient ϑ n :=
  (cartesianPacketLp c n).trans (occupationVelocityLp c ϑ n)

private theorem ae_cartesianVelocityLp (c : Constants) (ϑ : Cutoff)
    (f : CartesianOccupationLp n) :
    ⇑(cartesianVelocityLp c ϑ n f) =ᵐ[occupationVelocityProduct ϑ n]
      fun z => (jac c (occupationVelocityShell ϑ z) : ℂ) • f (velocityCartesianMomentum c ϑ z) :=
  (occupationVelocityLp_ae c ϑ n (cartesianPacketLp c n f)).trans
    ((measurePreserving_occupationVelocityShell ϑ n).quasiMeasurePreserving.ae
      (ae_cartesianPacketLp c f))

private theorem ae_cartesianVelocityLp_symm (c : Constants) (ϑ : Cutoff)
    (f : VelocitySpinAmbient ϑ n) :
    ⇑((cartesianVelocityLp c ϑ n).symm f) =ᵐ[volume]
      fun k => (jac c (c.hbar • k) : ℂ)⁻¹ • f (cartesianVelocityCoordinates c ϑ k) := by
  let G := (occupationVelocityLp c ϑ n).symm f
  have hG : ⇑G =ᵐ[occupationPacketMeasure n] f ∘ occupationVelocityCoordinates ϑ :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_occupationVelocityCoordinates ϑ n)
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n))) c.quantum.ne'
  filter_upwards [ae_cartesianPacketLp_symm c G, hq.ae (hG.filter_mono (packet_volume_ac n).ae_le)]
    with k hk h
  change (cartesianPacketLp c n).symm G k = _
  exact hk.trans (congrArg ((jac c (c.hbar • k) : ℂ)⁻¹ • ·) h)

private def fockCartesian (x : Realized c) (n : ℕ) (v : x.H.E) : CartesianOccupationLp n :=
  (packWave_memLp (x.F.wave (2+n) v) (x.F.valid (2+n) v)).toLp _

private theorem ae_fockCartesian (x : Realized c) (n : ℕ) (v : x.H.E) :
    ⇑(fockCartesian x n v) =ᵐ[volume] packWave (x.F.wave (2+n) v) :=
  MemLp.coeFn_toLp _

private def fockCartesianLinear (x : Realized c) (n : ℕ) :
    x.H.E →ₗ[ℂ] CartesianOccupationLp n where
  toFun := fockCartesian x n
  map_add' v w := by
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    apply Lp.ext
    filter_upwards [ae_fockCartesian x n (v + w), ae_fockCartesian x n v, ae_fockCartesian x n w,
      Lp.coeFn_add (fockCartesian x n v) (fockCartesian x n w), S.wave_add (2+n) v w]
      with k hvw hv hw ha h
    change fockCartesian x n (v + w) k = (fockCartesian x n v + fockCartesian x n w) k
    rw [hvw, ha, Pi.add_apply, hv, hw]
    change WithLp.toLp 2 (x.F.wave (2+n) (v + w) k) = _
    change x.F.wave (2+n) (v + w) k = _ at h
    rw [h]
    rfl
  map_smul' a v := by
    let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    apply Lp.ext
    filter_upwards [ae_fockCartesian x n (a • v), ae_fockCartesian x n v,
      Lp.coeFn_smul a (fockCartesian x n v), S.wave_smul (2+n) a v] with k hav hv ha h
    change fockCartesian x n (a • v) k = (a • fockCartesian x n v) k
    rw [hav, ha, Pi.smul_apply, hv]
    change WithLp.toLp 2 (x.F.wave (2+n) (a • v) k) = _
    change x.F.wave (2+n) (a • v) k = _ at h
    rw [h]
    rfl

/-- The realized Fock wave, with the physical Jacobian and the total velocity
coordinates, as an element of the ambient lab spin L² space. -/
def fockVelocityLabAmbient (x : Realized c) (ϑ : Cutoff) (n : ℕ) :
    x.H.E →ₗ[ℂ] VelocitySpinAmbient ϑ n :=
  (cartesianVelocityLp c ϑ n).toLinearEquiv.toLinearMap.comp (fockCartesianLinear x n)

theorem ae_fockVelocityLabAmbient (x : Realized c) (ϑ : Cutoff) (n : ℕ) (v : x.H.E) :
    ⇑(fockVelocityLabAmbient x ϑ n v) =ᵐ[occupationVelocityProduct ϑ n]
      fun z => WithLp.toLp 2 (invariant c (x.F.wave (2+n) v) (occupationVelocityShell ϑ z)) := by
  change ⇑(cartesianVelocityLp c ϑ n (fockCartesian x n v)) =ᵐ[occupationVelocityProduct ϑ n] _
  filter_upwards [ae_cartesianVelocityLp c ϑ (fockCartesian x n v),
    (velocityCartesianMomentum_quasi c ϑ n).ae (ae_fockCartesian x n v)]
    with z hf hg
  rw [hf, hg]
  rfl

private theorem fockVelocityLabAmbient_valid (x : Realized c) (ϑ : Cutoff) (n : ℕ) (v : x.H.E) :
    VelocitySpinValid ϑ (occupationVelocityShell ϑ) (fockVelocityLabAmbient x ϑ n v) := by
  constructor
  · filter_upwards [ae_fockVelocityLabAmbient x ϑ n v,
      (velocityCartesianMomentum_quasi c ϑ n).ae (x.F.valid (2+n) v).2.2] with z hz hs
    rw [hz]
    change SpinScreened (occupationVelocityShell ϑ z)
      (invariant c (x.F.wave (2+n) v) (occupationVelocityShell ϑ z))
    apply spinScreened_const_mul
    apply (spinScreened_smul_momenta_iff (inv_ne_zero c.quantum.ne')).mp
    exact fun l i => hs i l
  · intro σ
    let p := velocityCartesianMomentum c ϑ (n := n)
    filter_upwards [ae_fockVelocityLabAmbient x ϑ n v,
      (velocityPacketPerm_measurePreserving ϑ σ).quasiMeasurePreserving.ae (ae_fockVelocityLabAmbient x ϑ n v),
      (velocityCartesianMomentum_quasi c ϑ n).ae ((x.F.valid (2+n) v).2.1 σ)]
      with z hz hσ hs i
    rw [hz, hσ]
    simp only [invariant, occupationVelocityShell_perm, jac_perm]
    change (jac c (occupationVelocityShell ϑ z) : ℂ) *
        x.F.wave (2+n) v (p z ∘ σ) (i ∘ σ) =
      (jac c (occupationVelocityShell ϑ z) : ℂ) * x.F.wave (2+n) v (p z) i
    rw [hs i]

/-- The Fock wave as a linear map into the unit-rest, spin-screened Bose space. -/
def fockVelocityRest (x : Realized c) (ϑ : Cutoff) (n : ℕ) :
    x.H.E →ₗ[ℂ] VelocityRestSpin ϑ n :=
  (velocityScreenedSpin ϑ n).toLinearEquiv.toLinearMap.comp
    ((fockVelocityLabAmbient x ϑ n).codRestrict _ (fockVelocityLabAmbient_valid x ϑ n))

theorem ae_fockVelocityRest (x : Realized c) (ϑ : Cutoff) (n : ℕ) (v : x.H.E) :
    ⇑(fockVelocityRest x ϑ n v).val =ᵐ[occupationVelocityProduct ϑ n]
      fun z => velocitySpinToRest ϑ z
        (WithLp.toLp 2 (invariant c (x.F.wave (2+n) v) (occupationVelocityShell ϑ z))) := by
  let f : VelocityLabSpin ϑ n :=
    ⟨fockVelocityLabAmbient x ϑ n v, fockVelocityLabAmbient_valid x ϑ n v⟩
  exact (ae_velocityScreenedSpin ϑ f).trans
    ((ae_fockVelocityLabAmbient x ϑ n v).mono fun z hz => congrArg (velocitySpinToRest ϑ z) hz)

theorem fockVelocityRest_norm_sq (x : Realized c) (ϑ : Cutoff) (n : ℕ) (v : x.H.E) :
    ‖fockVelocityRest x ϑ n v‖ ^ 2 = (sectorInner (x.F.wave (2+n) v) (x.F.wave (2+n) v)).re := by
  let f : VelocityLabSpin ϑ n :=
    ⟨fockVelocityLabAmbient x ϑ n v, fockVelocityLabAmbient_valid x ϑ n v⟩
  change ‖velocityScreenedSpin ϑ n f‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  change ‖cartesianVelocityLp c ϑ n (fockCartesian x n v)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  exact sectorOfWave_norm_sq (x.F.wave (2+n) v) (x.F.valid (2+n) v)

/-- A measurable Cartesian Bose wave covers every member of the screened lab
product submodule. -/
theorem exists_fockVelocityLab (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    (f : VelocityLabSpin ϑ n) :
    ∃ v : x.H.E, fockVelocityLabAmbient x ϑ n v = f.val ∧
      ∀ m, 2+n ≠ m → x.F.wave m v =ᵐ[volume] 0 := by
  let u := (cartesianVelocityLp c ϑ n).symm f.val
  let a : Sector (2+n) := fun k => (u k).ofLp
  have hu : ⇑u =ᵐ[volume] fun k =>
      (jac c (c.hbar • k) : ℂ)⁻¹ • f.val (cartesianVelocityCoordinates c ϑ k) :=
    ae_cartesianVelocityLp_symm c ϑ f.val
  let Q := cartesianVelocityCoordinates_quasi c ϑ n
  have ha : SymmetricSector a := by
    refine ⟨fun i => (PiLp.proj 2 (fun _ : Spins (2+n) => ℂ) (𝕜 := ℂ) i).comp_memLp u, ?_, ?_⟩
    · intro σ
      filter_upwards [hu, (shell_perm_preserving σ).quasiMeasurePreserving.ae hu,
        Q.ae (f.prop.2 σ)] with k hk hkσ hs i
      have hσ : u (k ∘ σ) = _ := hkσ
      have hid : c.hbar • (k ∘ σ) = (c.hbar • k) ∘ σ := rfl
      change (u (k ∘ σ)).ofLp (i ∘ σ) = (u k).ofLp i
      rw [hσ, hk, hid, jac_perm, cartesianVelocityCoordinates_perm]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, hs i]
    · filter_upwards [hu, Q.ae f.prop.1, ae_velocityCartesianMomentum_inverse c ϑ n] with k hk hs hi i l
      change Screen (k l) (fun b => (u k).ofLp (Function.update i l b))
      rw [hk, WithLp.ofLp_smul]
      apply screen_smul
      have hscaled := (spinScreened_smul_momenta_iff (inv_ne_zero c.quantum.ne')).mpr hs
      have he : c.hbar⁻¹ • occupationVelocityShell ϑ (cartesianVelocityCoordinates c ϑ k) = k := hi
      rw [he] at hscaled
      exact hscaled l i
  obtain ⟨v, hv, hothers⟩ := exists_singleOccupation x ha
  refine ⟨v, ?_, hothers⟩
  have hcart : fockCartesian x n v = u := by
    apply Lp.ext
    filter_upwards [ae_fockCartesian x n v, hv] with k hk hw
    rw [hk, packWave, hw]
  change cartesianVelocityLp c ϑ n (fockCartesian x n v) = f.val
  rw [hcart, LinearIsometryEquiv.apply_symm_apply]

theorem exists_fockVelocityRest (x : Realized c) (ϑ : Cutoff) (n : ℕ)
    (f : VelocityRestSpin ϑ n) :
    ∃ v : x.H.E, fockVelocityRest x ϑ n v = f ∧
      ∀ m, 2+n ≠ m → x.F.wave m v =ᵐ[volume] 0 := by
  obtain ⟨v, hv, hothers⟩ := exists_fockVelocityLab x ϑ n ((velocityScreenedSpin ϑ n).symm f)
  refine ⟨v, ?_, hothers⟩
  let w : VelocityLabSpin ϑ n :=
    ⟨fockVelocityLabAmbient x ϑ n v, fockVelocityLabAmbient_valid x ϑ n v⟩
  have he : w = (velocityScreenedSpin ϑ n).symm f := Subtype.ext hv
  change velocityScreenedSpin ϑ n w = f
  rw [he, LinearIsometryEquiv.apply_symm_apply]

end QG.Scalar.Scattering.AnnularFrame
