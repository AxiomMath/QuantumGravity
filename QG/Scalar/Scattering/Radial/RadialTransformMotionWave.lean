import QG.Scalar.Scattering.Radial.RadialMotion
import QG.Scalar.Scattering.Reserves.ReserveMate
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The radial motions on the invariant representatives of Fock waves. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Recognition QG.Scalar.Binding
open BindingSourceRotation (spinMix spinWeight)
open private reserve_wave_mate from QG.Scalar.Scattering.Reserves.ReserveMate

variable {n : ℕ}

theorem onSector_zero (S : RadialMotion) (c : Constants) :
    S.onSector c (0 : Sector n) = 0 := by
  cases S <;> funext p i <;> simp [onSector, spinMix]

theorem onSector_congr (S : RadialMotion) (c : Constants) {u v : Sector n}
    (h : u =ᵐ[volume] v) :
    S.onSector c u =ᵐ[volume] S.onSector c v := by
  cases S with
  | sign => filter_upwards [h] with p hp using by simp only [onSector, hp]
  | mate => exact Boson.mateSector_congr h
  | spatial y => filter_upwards [h] with p hp using by simp only [onSector, hp]
  | rotate A hA =>
    filter_upwards [(vacancyShellIsometry_measurePreserving
      (vacancyLorentzRotation A hA).val.symm n).quasiMeasurePreserving.ae h]
      with p hp using by simp only [onSector, hp]

theorem invariant_wave (S : RadialMotion) {c : Constants} (x : Realized c)
    (n : ℕ) (v : x.H.E) :
    invariant c (x.F.wave n (S.act x v)) =ᵐ[volume] S.onSector c (invariant c (x.F.wave n v)) := by
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')
  cases S with
  | sign =>
    filter_upwards [hscale.ae (RowSign.wave_sign x.θ.boundary.symmetry n v)] with p hp
    funext i
    simp only [act, onSector, invariant, hp i]
    ring
  | mate =>
    filter_upwards [hscale.ae (reserve_wave_mate x v n)] with p hp
    have hj : jac c (-p) = jac c p := by simp [jac]
    funext i
    simp [act, onSector, invariant, hp, Boson.mateSector, hj, smul_neg]
  | spatial y =>
    let F := x.F
    let D : Boson.Sectors x.H := ⟨F.wave, F.valid, F.inner, F.full⟩
    let q (i : Boson.WaveIndex) (k : Shell i.1) := freeTotal c.hbar k
    have hq (i : Boson.WaveIndex) : Measurable (q i) :=
      (Boson.ShellObservable.charge c.hbar).measurable i.1
    have hproj (B : Set Four) (hB : MeasurableSet B) (w : x.H.E) (i : Boson.WaveIndex) :
        ∀ᵐ k ∂Boson.waveMeasure i,
          D.coordinate i (F.charge.P B w) k =
            if q i k ∈ B then D.coordinate i w k else 0 := by
      filter_upwards [F.particles B hB i.1 w, D.coordinate_ae i (F.charge.P B w),
        D.coordinate_ae i w] with k hk hu hv
      rw [hu]
      by_cases h : q i k ∈ B
      · rw [ite_eq_left h, hv]
        exact congrFun (hk.trans (ite_eq_left h)) i.2
      · rw [ite_eq_right h]
        exact congrFun (hk.trans (ite_eq_right h)) i.2
    let b := character c.hbar (0,y)
    have hw : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ i : Spins n,
        F.wave n (freeTranslation x (0,y) v) k i = b (freeTotal c.hbar k) * F.wave n v k i := by
      apply ae_all_iff.mpr
      intro i
      filter_upwards [QG.Spectral.sectorBounded D.coordinate_sum hq hproj (charBB c.hbar (0,y))
        v ⟨n,i⟩, D.coordinate_ae ⟨n,i⟩ (F.charge.bounded b v), D.coordinate_ae ⟨n,i⟩ v]
        with k hk hu hv
      exact hu.symm.trans (hk.trans (congrArg (b (freeTotal c.hbar k) * ·) hv))
    filter_upwards [hscale.ae hw] with p hp
    funext i
    have he : freeTotal c.hbar (c.hbar⁻¹ • p) = total p := by
      rw [freeTotal_eq_total, smul_inv_smul₀ c.quantum.ne']
    change (jac c p : ℂ) * F.wave n (freeTranslation x (0,y) v) (c.hbar⁻¹ • p) i =
      b (total p) * ((jac c p : ℂ) * F.wave n v (c.hbar⁻¹ • p) i)
    rw [hp i, he]
    ring
  | rotate A hA =>
    let R := (vacancyLorentzRotation A hA).val
    filter_upwards [hscale.ae (BindingSourceRotation.wave_boost_rest x.F A hA n v)] with p hp
    have hk : c.hbar⁻¹ • vacancyShellIsometry R.symm n p =
        vacancyShellIsometry R.symm n (c.hbar⁻¹ • p) := by
      funext l
      simp only [Pi.smul_apply, vacancyShellIsometry_apply, map_smul]
    have hj : jac c (vacancyShellIsometry R.symm n p) = jac c p := by
      simp [jac, R.symm.norm_map]
    funext i
    change (jac c p : ℂ) * x.F.wave n (x.F.boost A v) (c.hbar⁻¹ • p) i =
      spinMix R (invariant c (x.F.wave n v) (vacancyShellIsometry R.symm n p)) i
    rw [hp i]
    simp only [spinMix, Finset.mul_sum, invariant, hk, hj, R]
    exact Finset.sum_congr rfl fun _ _ => by ring

end QG.Scalar.Scattering.RadialMotion
