import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
import QG.Scalar.Scattering.Reserves.ReturnedCellSplice
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

/-! The global physical symmetries in the same momentum chart as the
positive Fock embedding. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation spatial)
open BindingSourceRotation (spinMix spinWeight)
open CellFrame (atSpatial)
open private trialSpatialChart_quasi trialNormalization trialPositive_wave trialSectors
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private shellNeg_measurePreserving from QG.Scalar.Scattering.Reserves.FourReserveInternalMate
open private atSpatial_rotate spinMix_const_mul from QG.Scalar.Scattering.Reserves.FourReserveCartesianSymmetry

variable {c : Constants} (x : Realized c)

private theorem mem_trialPositive_iff_wave_zero (v : x.H.E) :
    v ∈ trialPositive x ↔ x.F.wave 0 v =ᵐ[volume] 0 := by
  refine ⟨fun hv => trialPositive_wave x ⟨v, hv⟩, fun hv => ?_⟩
  change x.F.number.P {(0 : ℝ)} v = 0
  apply wave_extensionality x.F
  intro n
  have hz : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [zero_smul, trialSectors] using (trialSectors x).wave_smul n 0 (0 : x.H.E)
  by_cases hn : n = 0
  · subst n
    filter_upwards [x.F.count {(0 : ℝ)} (measurableSet_singleton _) 0 v, hv, hz] with q h₁ h₂ h₃
    rw [h₁, h₂, h₃, Nat.cast_zero, ite_eq_left (mem_singleton 0)]
  · filter_upwards [x.F.count {(0 : ℝ)} (measurableSet_singleton _) n v, hz] with q h₁ h₂
    rw [h₁, h₂]
    have hn' : (n : ℝ) ∉ ({0} : Set ℝ) := fun h => hn (by exact_mod_cast (show (n : ℝ) = 0 from h))
    exact ite_eq_right hn'

private theorem rotation_vacuum_wave (g : VacancySO3) (v : x.H.E) :
    x.F.wave 0 (x.F.boost (physicalRotationLorentz g) v) =ᵐ[volume] x.F.wave 0 v := by
  filter_upwards [BindingSourceRotation.wave_boost_rest x.F (physicalRotationLorentz g)
    (physicalRotationLorentz_rest g) 0 v] with q hq
  funext σ
  rw [hq σ, Subsingleton.elim (vacancyShellIsometry _ 0 q) q]
  simp only [spinMix, spinWeight, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have hsingle : (Finset.univ : Finset (Spins 0)) = {σ} := by
    ext τ
    exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim τ σ), fun _ => Finset.mem_univ _⟩
  rw [hsingle, Finset.sum_singleton]

private theorem sign_vacuum_wave (v : x.H.E) :
    x.F.wave 0 (x.θ.boundary.symmetry.sign v) =ᵐ[volume] x.F.wave 0 v := by
  filter_upwards [RowSign.wave_sign x.θ.boundary.symmetry 0 v] with q hq
  funext σ
  simpa [RowSign.weight] using hq σ

private theorem mate_vacuum_zero (v : x.H.E) (hv : x.F.wave 0 v =ᵐ[volume] 0) :
    x.F.wave 0 (x.θ.boundary.symmetry.mate v) =ᵐ[volume] 0 := by
  filter_upwards [vacancyFock_wave_mate x.F x.θ.boundary.symmetry v 0,
    (shellNeg_measurePreserving 0).quasiMeasurePreserving.ae hv] with q hq hm
  change x.F.wave 0 v (-q) = 0 at hm
  rw [hq]
  funext σ
  change conj (x.F.wave 0 v (-q) σ) = 0
  rw [hm]
  exact map_zero _

/-- The rotation induced on the physical positive sector. -/
def trialPositiveRotation (g : VacancySO3) (v : trialPositive x) : trialPositive x :=
  ⟨x.F.boost (physicalRotationLorentz g) v.val,
    (mem_trialPositive_iff_wave_zero x _).mpr ((rotation_vacuum_wave x g v).trans (trialPositive_wave x v))⟩

/-- The scalar reflection induced on the physical positive sector. -/
def trialPositiveSign (v : trialPositive x) : trialPositive x :=
  ⟨x.θ.boundary.symmetry.sign v.val,
    (mem_trialPositive_iff_wave_zero x _).mpr ((sign_vacuum_wave x v).trans (trialPositive_wave x v))⟩

/-- Returning conjugation induced on the physical positive sector. -/
def trialPositiveMate (v : trialPositive x) : trialPositive x :=
  ⟨x.θ.boundary.symmetry.mate v.val,
    (mem_trialPositive_iff_wave_zero x _).mpr (mate_vacuum_zero x v (trialPositive_wave x v))⟩

theorem trialPositiveRotation_surjective (g : VacancySO3) : Function.Surjective (trialPositiveRotation x g) := by
  intro w
  obtain ⟨v, hv⟩ := (x.F.boost (physicalRotationLorentz g)).surjective w.val
  have hzero := (rotation_vacuum_wave x g v).symm.trans (hv.symm ▸ trialPositive_wave x w)
  exact ⟨⟨v, (mem_trialPositive_iff_wave_zero x v).mpr hzero⟩, Subtype.ext hv⟩

theorem trialPositiveSign_surjective : Function.Surjective (trialPositiveSign x) := by
  intro w
  obtain ⟨v, hv⟩ := x.θ.boundary.symmetry.sign.surjective w.val
  have hzero := (sign_vacuum_wave x v).symm.trans (hv.symm ▸ trialPositive_wave x w)
  exact ⟨⟨v, (mem_trialPositive_iff_wave_zero x v).mpr hzero⟩, Subtype.ext hv⟩

theorem trialPositiveMate_surjective : Function.Surjective (trialPositiveMate x) :=
  (show Function.Involutive (trialPositiveMate x) from fun v =>
    Subtype.ext (x.θ.boundary.symmetry.involutive v.val)).surjective

set_option maxHeartbeats 650000 in
/-- The actual Lorentz rotation is the rotation of the internal vector and
the inverse rotation of the base momentum. -/
theorem trialPositiveBundle_rotation (g : VacancySO3) (v : trialPositive x) :
    trialPositiveBundle x (trialPositiveRotation x g v) =ᵐ[volume]
      fun P => representation g (trialPositiveBundle x v ((spatial g).symm P)) := by
  let R := spatial g
  let w := trialPositiveRotation x g v
  let u := trialPositiveBundle x v
  let a := physicalRotationLorentz g
  have hWave (n : ℕ) := BindingSourceRotation.wave_boost_rest x.F a (physicalRotationLorentz_rest g) (n+1) v.val
  have hCart (n : ℕ) := Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae (hWave n))
  have hAt (n : ℕ) (P : Space3) (q : Shell n) :
      vacancyShellIsometry R.symm (n+1) (atSpatial c P q) =
        atSpatial c (R.symm P) (vacancyShellIsometry R.symm n q) := (atSpatial_rotate c R.symm P q).symm
  have hU (n : ℕ) :=
    R.symm.measurePreserving.quasiMeasurePreserving.ae (ae_all_iff.mpr (trialPositiveBundle_ae x v n))
  filter_upwards [ae_all_iff.mpr hCart, ae_all_iff.mpr hU,
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (trialPositiveBundle_ae x w n))] with P h₁ h₂ h₃
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  have hQ := (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae (ae_all_iff.mpr (h₂ n))
  filter_upwards [h₁ n, hQ, h₃ n σ, BindingInternalRotation.representation_ae g (u (R.symm P)) n σ]
    with q hW hV hw hRep
  have hW' := hW σ
  change x.F.wave (n+1) (x.F.boost a v.val) (atSpatial c P q) σ =
    spinMix (vacancyLorentzRotation a (physicalRotationLorentz_rest g)).val
      (x.F.wave (n+1) v.val (vacancyShellIsometry
        (vacancyLorentzRotation a (physicalRotationLorentz_rest g)).val.symm (n+1) (atSpatial c P q))) σ at hW'
  rw [physicalRotationLorentz_spatial g, hAt n P q] at hW'
  change x.F.wave (n+1) w.val (atSpatial c P q) σ = _ at hW'
  rw [hw, hRep, hW']
  have he (τ : Spins (n+1)) : u (R.symm P) n τ (vacancyShellIsometry R.symm n q) =
      (trialNormalization c : ℂ) * x.F.wave (n+1) v.val
        (atSpatial c (R.symm P) (vacancyShellIsometry R.symm n q)) τ := hV τ
  change (trialNormalization c : ℂ) *
      spinMix R (x.F.wave (n+1) v.val (atSpatial c (R.symm P) (vacancyShellIsometry R.symm n q))) σ =
    spinMix R (fun τ => u (R.symm P) n τ (vacancyShellIsometry R.symm n q)) σ
  rw [funext he]
  exact (congrFun (spinMix_const_mul R (trialNormalization c : ℂ) _) σ).symm

/-- The actual scalar reflection acts pointwise on the internal vector. -/
theorem trialPositiveBundle_sign (v : trialPositive x) :
    trialPositiveBundle x (trialPositiveSign x v) =ᵐ[volume] fun P => internalScalarSign (trialPositiveBundle x v P) := by
  let w := trialPositiveSign x v
  have hWave (n : ℕ) := RowSign.wave_sign x.θ.boundary.symmetry (n+1) v.val
  have hCart (n : ℕ) := Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae (hWave n))
  filter_upwards [ae_all_iff.mpr hCart, ae_all_iff.mpr (fun n => ae_all_iff.mpr (trialPositiveBundle_ae x v n)),
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (trialPositiveBundle_ae x w n))] with P h₁ h₂ h₃
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  rw [internalScalarSign_apply]
  filter_upwards [h₁ n, h₂ n σ, h₃ n σ, Lp.coeFn_smul (RowSign.weight σ) (trialPositiveBundle x v P n σ)]
    with q hW hv hw hS
  change _ = RowSign.weight σ * trialPositiveBundle x v P n σ q at hS
  have hW' := hW σ
  change x.F.wave (n+1) w.val (atSpatial c P q) σ =
    RowSign.weight σ * x.F.wave (n+1) v.val (atSpatial c P q) σ at hW'
  rw [hw, hS, hv, hW']
  ring

/-- The actual returning mate reflects the base momentum and acts on the
negative free coordinates by internal conjugation. -/
theorem trialPositiveBundle_mate (v : trialPositive x) :
    trialPositiveBundle x (trialPositiveMate x v) =ᵐ[volume]
      fun P => internalFibreMate (trialPositiveBundle x v (-P)) := by
  let w := trialPositiveMate x v
  have hWave (n : ℕ) := vacancyFock_wave_mate x.F x.θ.boundary.symmetry v.val (n+1)
  have hCart (n : ℕ) := Measure.ae_ae_of_ae_prod ((trialSpatialChart_quasi c n).ae (hWave n))
  have hNeg (n : ℕ) := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
    (ae_all_iff.mpr (trialPositiveBundle_ae x v n))
  filter_upwards [ae_all_iff.mpr hCart, ae_all_iff.mpr hNeg,
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (trialPositiveBundle_ae x w n))] with P h₁ h₂ h₃
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  filter_upwards [h₁ n, (shellNeg_measurePreserving n).quasiMeasurePreserving.ae (h₂ n σ), h₃ n σ,
    internalFibreMate_ae (trialPositiveBundle x v (-P)) n σ] with q hW hv hw hM
  have hAt : atSpatial c (-P) (-q) = -(atSpatial c P q) :=
    atSpatial_rotate c (LinearIsometryEquiv.neg ℝ) P q
  change trialPositiveBundle x v (-P) n σ (-q) =
    (trialNormalization c : ℂ) * x.F.wave (n+1) v.val (atSpatial c (-P) (-q)) σ at hv
  have hW' : x.F.wave (n+1) w.val (atSpatial c P q) σ =
    conj (x.F.wave (n+1) v.val (-(atSpatial c P q)) σ) := congrFun hW σ
  rw [hw, hM, hv, hW', hAt, map_mul, Complex.conj_ofReal]

end QG.Scalar.Scattering
