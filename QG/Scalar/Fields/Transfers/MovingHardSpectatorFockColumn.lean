import QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The original screened Fock column in the ambient labelled sector.
Hilbert adjunction restores the original physical space after a collision. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Recognition Canonical.LogMass
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly
open private hardModePermutation_ae from QG.Scalar.Fields.Transfers.MovingHardSpectatorBose
open private permModes_apply permModes_preserving from QG.Boson.Removal
open private hardMomentumEvent hardMomentumEvent_measurable
  from QG.Scalar.Fields.Transfers.MovingHardSpectatorConservation

variable {H : Hilbert} {h : ℝ} (F : Fock H h) (j : ℕ)

private def hardFockColumnVector (v : H.E) : Lp ℂ 2 (dm j) :=
  (sector_memLp (F.valid j v)).toLp (fun p : Modes j => F.wave j v p.1 p.2)

private theorem hardFockColumnVector_ae (v : H.E) :
    ⇑(hardFockColumnVector F j v) =ᵐ[dm j] fun p => F.wave j v p.1 p.2 :=
  (sector_memLp (F.valid j v)).coeFn_toLp

private theorem hardFockColumnVector_norm_sq (v : H.E) :
    ‖hardFockColumnVector F j v‖ ^ 2 = (sectorInner (F.wave j v) (F.wave j v)).re := by
  let u := hardFockColumnVector F j v
  have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  rw [L2.inner_def] at hi
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have h' : (∫ z, ((‖u z‖ ^ 2 : ℝ) : ℂ) ∂dm j) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact hi
  rw [integral_complex_ofReal] at h'
  refine (Complex.ofReal_injective h').symm.trans ((integral_congr_ae ?_).trans (sector_integral_sq (F.valid j v)))
  exact (hardFockColumnVector_ae F j v).mono fun _ hz => congrArg (fun z : ℂ => ‖z‖ ^ 2) hz

private theorem hardFockColumnVector_norm_le (v : H.E) : ‖hardFockColumnVector F j v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hardFockColumnVector_norm_sq, ← (fock_sector_diagonal_hasSum F v).tsum_eq]
  exact (fock_sector_diagonal_hasSum F v).summable.le_tsum _ (fun n _ => sectorInner_diag_nonneg _)

/-- The physical Fock slot in the ambient Lebesgue–spin carrier, with
the literal full screened tensor components at each momentum. -/
def hardFockColumn : H.E →L[ℂ] Lp ℂ 2 (dm j) := by
  refine LinearMap.mkContinuous
    { toFun := hardFockColumnVector F j, map_add' := fun u v => ?_,
      map_smul' := fun z v => ?_ } 1 ?_
  · apply Lp.ext
    have hW := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins j)))).ae ((fockSectorCoordinates F).wave_add j u v)
    filter_upwards [hardFockColumnVector_ae F j (u+v), hardFockColumnVector_ae F j u,
      hardFockColumnVector_ae F j v,
      Lp.coeFn_add (hardFockColumnVector F j u) (hardFockColumnVector F j v), hW] with p h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    exact congrFun h₅ p.2
  · apply Lp.ext
    have hW := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins j)))).ae ((fockSectorCoordinates F).wave_smul j z v)
    filter_upwards [hardFockColumnVector_ae F j (z • v), hardFockColumnVector_ae F j v,
      Lp.coeFn_smul z (hardFockColumnVector F j v), hW] with p h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂]
    exact congrFun h₄ p.2
  · intro v
    change ‖hardFockColumnVector F j v‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact hardFockColumnVector_norm_le F j v

theorem hardFockColumn_ae (v : H.E) :
    ⇑(hardFockColumn F j v) =ᵐ[dm j] fun p => F.wave j v p.1 p.2 :=
  hardFockColumnVector_ae F j v

theorem hardFockColumn_norm : ‖hardFockColumn F j‖ ≤ 1 := by
  unfold hardFockColumn
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem hardFockColumn_norm_sq (v : H.E) :
    ‖hardFockColumn F j v‖ ^ 2 = (sectorInner (F.wave j v) (F.wave j v)).re :=
  hardFockColumnVector_norm_sq F j v

theorem hardFockColumn_bose (v : H.E) : hardBoseSymmetrizer j (hardFockColumn F j v) = hardFockColumn F j v := by
  rw [hardBoseSymmetrizer_eq_self_iff]
  intro σ
  apply Lp.ext
  have hSym := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins j)))).ae ((F.valid j v).2.1 σ)
  filter_upwards [hardModePermutation_ae σ (hardFockColumn F j v), hardFockColumn_ae F j v,
    (permModes_preserving σ).quasiMeasurePreserving.ae (hardFockColumn_ae F j v), hSym]
    with p h₁ h₂ h₃ h₄
  rw [h₁, Function.comp_apply, h₃, h₂, permModes_apply]
  exact h₄ p.2

/-- The full measured spatial-charge projection restricts the actual
labelled column, with the same Planck parameter and no scalar rescaling. -/
theorem hardFockColumn_momentum {B : Set Space3} (hB : MeasurableSet B) (v : H.E) :
    hardFockColumn F j (F.charge.P (Prod.snd ⁻¹' B) v) = hardMomentumCut hB h j (hardFockColumn F j v) := by
  apply Lp.ext
  have hW := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins j)))).ae
    (F.particles _ (measurable_snd hB) j v)
  filter_upwards [hardFockColumn_ae F j (F.charge.P (Prod.snd ⁻¹' B) v), hardFockColumn_ae F j v,
    hardModeCut_ae (hardMomentumEvent_measurable hB h j) (hardFockColumn F j v), hW]
    with p h₁ h₂ h₃ h₄
  rw [h₁, hardMomentumCut, h₃]
  have hP := congrFun h₄ p.2
  by_cases hp : p ∈ hardMomentumEvent h j B
  · rw [indicator_of_mem hp, h₂, hP]
    have he : freeTotal h p.1 ∈ Prod.snd ⁻¹' B := hp
    simp [he]
  · rw [indicator_of_notMem hp, hP]
    have he : freeTotal h p.1 ∉ Prod.snd ⁻¹' B := hp
    simp [he]

/-- The incoming labelled free orbit is exactly the original physical
one-parameter group on the corresponding completed Fock sector. -/
theorem hardFockColumn_free (c : Constants) (F : Fock H c.hbar) (t : ℝ) (v : H.E) :
    hardFockColumn F j (F.free t v) =
      hardSpectatorOriginalFree c j t (hardFockColumn F j v) := by
  apply Lp.ext
  have hW := (Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins j)))).ae
    (fock_energy_bounded_wave F (forwardBB c.hbar t) j v)
  filter_upwards [hardFockColumn_ae F j (F.free t v), hardFockColumn_ae F j v,
    hardSpectatorOriginalFree_ae c j t (hardFockColumn F j v), hW] with p h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₂]
  change F.wave j (F.free t v) p.1 = forward c.hbar t (freeTotal c.hbar p.1).1 • F.wave j v p.1 at h₄
  rw [h₄, Pi.smul_apply, smul_eq_mul, forward, cis]
  simp [neg_mul]

/-- Compress a labelled transfer through the exact physical columns.
The adjoint restores the screened Bose carrier on the outgoing end. -/
def hardFockCollision {o i : ℕ} (A : Lp ℂ 2 (dm i) →L[ℂ] Lp ℂ 2 (dm o)) : Op H :=
  (hardFockColumn F o).adjoint.comp (A.comp (hardFockColumn F i))

theorem hardFockCollision_norm {o i : ℕ} (A : Lp ℂ 2 (dm i) →L[ℂ] Lp ℂ 2 (dm o)) :
    ‖hardFockCollision F A‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖(hardFockColumn F o).adjoint‖ * ‖A.comp (hardFockColumn F i)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 1 * (‖A‖ * 1) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      gcongr
      · exact hardFockColumn_norm F o
      · exact (A.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hardFockColumn_norm F i) (norm_nonneg _))
    _ = ‖A‖ := by rw [one_mul, mul_one]

theorem hardFockCollision_adjoint {o i : ℕ} (A : Lp ℂ 2 (dm i) →L[ℂ] Lp ℂ 2 (dm o)) :
    (hardFockCollision F A).adjoint = hardFockCollision F A.adjoint := by
  simp [hardFockCollision, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

/-- A two-ended limit of the ambient row transfers to the actual Fock
operator on every incident physical column. -/
theorem hardFockCollision_decay (c : Constants) (G : Fock H c.hbar) {o i : ℕ}
    (A : Lp ℂ 2 (dm i) →L[ℂ] Lp ℂ 2 (dm o))
    (hA : ∀ w, Tendsto (fun t => A (hardSpectatorOriginalFree c i t w)) (cocompact ℝ) (𝓝 0))
    (v : H.E) :
    Tendsto (fun t => hardFockCollision G A (G.free t v))
      (cocompact ℝ) (𝓝 0) := by
  let O := (hardFockColumn G o).adjoint
  have h := (O.continuous.tendsto 0).comp (hA (hardFockColumn G i v))
  rw [map_zero] at h
  exact h.congr fun t => by rw [hardFockCollision, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hardFockColumn_free]; rfl

end QG.Scalar.Fields
