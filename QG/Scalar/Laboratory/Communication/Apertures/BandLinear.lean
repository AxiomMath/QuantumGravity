import QG.Scalar.Laboratory.Communication.Apertures.BandProfile
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis

/-! The band-read relation determines a linear position profile on the
subspace of vectors for which a read exists. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open private labelSectors splitHigh_pull from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem bandRead_zero : BandRead x j 0 0 := by
  refine ⟨integrable_zero _ _ _, MemLp.zero, fun m => ?_⟩
  have hz (n : ℕ) : x.F.wave n 0 =ᵐ[volume] 0 := by
    simpa only [labelSectors, zero_smul] using (labelSectors x).wave_smul n 0 0
  have hHigh := splitHigh_pull (m := m) (hz (40 + m))
  filter_upwards [hHigh] with p hp
  filter_upwards [hp, hz m] with k hpk hk
  change x.F.wave m 0 k = _
  rw [hk, Pi.zero_apply]
  split_ifs with hLow
  · funext a
    simp only [splitHigh, hpk, Pi.zero_apply, mul_zero, ite_self]
  · rfl

private theorem bandRead_add {v w : x.H.E} {u t : Forty → x.H.E}
    (hu : BandRead x j v u) (ht : BandRead x j w t) : BandRead x j (v + w) (u + t) := by
  refine ⟨hu.1.add ht.1, hu.2.1.add ht.2.1, fun m => ?_⟩
  have hHigh := splitHigh_pull (m := m) ((labelSectors x).wave_add (40 + m) v w)
  filter_upwards [hu.2.2 m, ht.2.2 m, hHigh] with p hu ht hHigh
  have h := (labelSectors x).wave_add m (u p) (t p)
  filter_upwards [hu, ht, hHigh, h] with k hu ht hHigh h
  simp only [labelSectors] at h hHigh
  change x.F.wave m (u p + t p) k = _
  rw [h, Pi.add_apply, hu, ht]
  split_ifs with hLow
  · funext a
    simp only [splitHigh, hHigh, Pi.add_apply]
    split_ifs
    · rw [mul_add]
    · simp only [add_zero]
  · exact add_zero _

private theorem bandRead_smul (a : ℂ) {v : x.H.E} {u : Forty → x.H.E}
    (hu : BandRead x j v u) : BandRead x j (a • v) (a • u) := by
  refine ⟨Integrable.smul a hu.1, MemLp.const_smul hu.2.1 a, fun m => ?_⟩
  have hHigh := splitHigh_pull (m := m) ((labelSectors x).wave_smul (40 + m) a v)
  filter_upwards [hu.2.2 m, hHigh] with p hu hHigh
  have h := (labelSectors x).wave_smul m a (u p)
  filter_upwards [hu, hHigh, h] with k hu hHigh h
  simp only [labelSectors] at h hHigh
  change x.F.wave m (a • u p) k = _
  rw [h, Pi.smul_apply, hu]
  split_ifs with hLow
  · funext b
    simp only [splitHigh, hHigh, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact mul_left_comm _ _ _
    · simp only [mul_zero]
  · exact smul_zero _

private theorem bandRead_ae_unique {v : x.H.E} {u t : Forty → x.H.E}
    (hu : BandRead x j v u) (ht : BandRead x j v t) : u =ᵐ[volume] t := by
  have hSector (m : ℕ) : ∀ᵐ p ∂volume, x.F.wave m (u p) =ᵐ[volume] x.F.wave m (t p) := by
    filter_upwards [hu.2.2 m, ht.2.2 m] with p hu ht
    filter_upwards [hu, ht] with k huk htk
    exact huk.trans htk.symm
  exact (ae_all_iff.mpr hSector).mono fun p hp => (labelSectors x).ext hp

private theorem bandPositionRow_integrable {u : Forty → x.H.E} (hu : Integrable u) (X : Forty) :
    Integrable (fun p => positionRow c (physicalS j) p X • u p) := by
  let q := physicalS j * c.length / (2 * Real.pi)
  have hm : AEStronglyMeasurable (fun p => positionRow c (physicalS j) p X) volume := by
    apply Continuous.aestronglyMeasurable
    unfold positionRow cis
    fun_prop
  refine (hu.norm.const_mul ‖q ^ 60‖).mono' (hm.smul hu.aestronglyMeasurable)
    (ae_of_all _ fun p => ?_)
  have hPhase : ‖cis (physicalS j * c.length * ∑ i, ⟪p i,X i⟫_ℝ)‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  simp only [positionRow, norm_smul, norm_mul, Complex.norm_real, hPhase, q, mul_one, le_refl]

private theorem bandProfile_add {u t : Forty → x.H.E} (hu : Integrable u) (ht : Integrable t)
    (X : Forty) : bandProfile c j (u + t) X = bandProfile c j u X + bandProfile c j t X := by
  simp only [bandProfile, Pi.add_apply, smul_add]
  exact integral_add (bandPositionRow_integrable hu X) (bandPositionRow_integrable ht X)

private theorem bandProfile_smul (a : ℂ) (u : Forty → x.H.E) (X : Forty) :
    bandProfile c j (a • u) X = a • bandProfile c j u X := by
  simp only [bandProfile, ← integral_smul, Pi.smul_apply]
  exact integral_congr_ae (ae_of_all _ fun p => smul_comm (positionRow c (physicalS j) p X) a (u p))

/-- The subspace on which the literal coefficient read is available. -/
def bandReadDomain (x : Realized c) (j : ℕ) : Submodule ℂ x.H.E where
  carrier := {v | ∃ u, BandRead x j v u}
  zero_mem' := ⟨0, bandRead_zero⟩
  add_mem' := fun ⟨u, hu⟩ ⟨t, ht⟩ => ⟨u + t, bandRead_add hu ht⟩
  smul_mem' := fun a _ ⟨u, hu⟩ => ⟨a • u, bandRead_smul a hu⟩

private def bandReadMomentum (v : bandReadDomain x j) : Forty → x.H.E := Classical.choose v.property

private theorem bandReadMomentum_spec (v : bandReadDomain x j) :
    BandRead x j (v : x.H.E) (bandReadMomentum v) := Classical.choose_spec v.property

private def bandReadProfile (v : bandReadDomain x j) : FrameSpace x.H :=
  bandProfileLp c j (bandReadMomentum v) (bandReadMomentum_spec v).1 (bandReadMomentum_spec v).2.1

private theorem bandReadProfile_ae_eq (v : bandReadDomain x j) {u : Forty → x.H.E}
    (hu : BandRead x j (v : x.H.E) u) :
    (⇑(bandReadProfile v)) =ᵐ[volume] bandProfile c j u := by
  refine (bandProfileLp_ae_eq c j _ _ _).trans (ae_of_all _ fun X => ?_)
  exact integral_congr_ae ((bandRead_ae_unique (bandReadMomentum_spec v) hu).mono
    fun p hp => congrArg (positionRow c (physicalS j) p X • ·) hp)

/-- The position read is linear on all readable vectors. -/
def bandReadLinear (x : Realized c) (j : ℕ) : bandReadDomain x j →ₗ[ℂ] FrameSpace x.H where
  toFun := bandReadProfile
  map_add' v w := by
    let u := bandReadMomentum v
    let t := bandReadMomentum w
    have hu : BandRead x j (v : x.H.E) u := bandReadMomentum_spec v
    have ht : BandRead x j (w : x.H.E) t := bandReadMomentum_spec w
    apply Lp.ext
    filter_upwards [bandReadProfile_ae_eq (v + w) (bandRead_add hu ht),
      bandReadProfile_ae_eq v hu, bandReadProfile_ae_eq w ht,
      Lp.coeFn_add (bandReadProfile v) (bandReadProfile w)] with X hvw hv hw hadd
    rw [hvw, hadd, Pi.add_apply, hv, hw]
    exact bandProfile_add hu.1 ht.1 X
  map_smul' a v := by
    have hu := bandReadMomentum_spec v
    apply Lp.ext
    filter_upwards [bandReadProfile_ae_eq (a • v) (bandRead_smul a hu), bandReadProfile_ae_eq v hu,
      Lp.coeFn_smul a (bandReadProfile v)] with X hav hv hsmul
    rw [hav, RingHom.id_apply, hsmul, Pi.smul_apply, hv]
    exact bandProfile_smul a (bandReadMomentum v) X

theorem bandReadLinear_ae_eq (v : bandReadDomain x j) {u : Forty → x.H.E}
    (hu : BandRead x j (v : x.H.E) u) :
    (⇑(bandReadLinear x j v)) =ᵐ[volume] bandProfile c j u :=
  bandReadProfile_ae_eq v hu

theorem bandReadLinear_norm_le
    (hBound : ∀ v u, BandRead x j v u → (∫ p, ‖u p‖ ^ 2) ≤ ‖v‖ ^ 2)
    (v : bandReadDomain x j) : ‖bandReadLinear x j v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := bandReadMomentum_spec v
  exact (bandProfileLp_norm_sq c j _ h.1 h.2.1).le.trans (hBound _ _ h)

end QG.Scalar.Measurements.Laboratory
