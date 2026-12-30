import QG.Canonical.BlackHoles.ClockChart
import QG.Boson.Diagonal

/-! The joint spectral resolution of the physical carrier clock charge. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.Boson
open QG.ScalarModel.BH (frequency)
open QG.ScalarModel.BH.IdleLaw (clockGroup clockParticles carrierE carrierP)

private def clockCharge (c : Constants) (R : ℝ) {n : ℕ} (k : Shell n) (j : Spins n) : Four :=
  (carrierE c R k j, carrierP c R k j)

private theorem clockCharge_measurable (c : Constants) (R : ℝ) {n : ℕ} (j : Spins n) :
    Measurable (fun k : Shell n => clockCharge c R k j) := by
  have hfreq (i : Fin n) : Measurable (fun k : Shell n => frequency c (k i)) := by
    unfold frequency
    exact measurable_const.mul (measurable_pi_apply i).norm
  have hm (i : Fin n) : Measurable (fun k : Shell n => clockGroup R (j i) (frequency c (k i))) := by
    unfold clockGroup
    exact (measurable_const.and (measurable_const.lt (hfreq i))).or
      (measurable_const.and (measurableSet_Icc.preimage (hfreq i)).mem)
  unfold clockCharge carrierE carrierP clockParticles
  simp only [Finset.sum_filter]
  have hp : Measurable (fun k : Shell n => ∑ i : Fin n,
      if clockGroup R (j i) (frequency c (k i)) then k i else 0) :=
    Finset.measurable_sum _ fun i _ =>
      Measurable.ite (hm i).setOf (measurable_pi_apply i) measurable_const
  exact (Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hm i).setOf (hfreq i) measurable_const).prodMk
    ((measurable_const (a := c.length)).smul hp)

private theorem clockCharge_perm (c : Constants) (R : ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) (j : Spins n) :
    clockCharge c R (k ∘ σ) (j ∘ σ) = clockCharge c R k j := by
  unfold clockCharge carrierE carrierP clockParticles
  simp only [Finset.sum_filter, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => if clockGroup R (j i) (frequency c (k i))
    then frequency c (k i) else 0),
    Equiv.sum_comp σ (fun i => if clockGroup R (j i) (frequency c (k i)) then k i else 0)]

private theorem clockCharge_update_tt (c : Constants) (R : ℝ) {n : ℕ}
    (k : Shell n) (j : Spins n) (v : Fin n) (p q p' q' : Fin 3) :
    clockCharge c R k (Function.update j v (tt p q)) =
      clockCharge c R k (Function.update j v (tt p' q')) := by
  have hpart : clockParticles c R k (Function.update j v (tt p q)) =
      clockParticles c R k (Function.update j v (tt p' q')) := by
    ext i
    by_cases hi : i = v
    · subst i
      simp [clockParticles, clockGroup, sc, tt]
    · simp [clockParticles, Function.update_of_ne hi]
  unfold clockCharge carrierE carrierP
  rw [hpart]

private def clockSectorMask (c : Constants) (R : ℝ) (S : Set Four) {n : ℕ}
    (v : Sector n) : Sector n :=
  fun k j => if clockCharge c R k j ∈ S then v k j else 0

private theorem clockSectorMask_valid (c : Constants) (R : ℝ) {S : Set Four}
    (hS : MeasurableSet S) {n : ℕ} {v : Sector n} (hv : SymmetricSector v) :
    SymmetricSector (clockSectorMask c R S v) := by
  refine ⟨fun j => ?_, fun σ => ?_, ?_⟩
  · exact (hv.1 j).indicator ((clockCharge_measurable c R j) hS).nullMeasurableSet
  · filter_upwards [hv.2.1 σ] with k hk j
    simp only [clockSectorMask, clockCharge_perm, hk]
  · filter_upwards [hv.2.2] with k hk j i
    have h := hk j i
    have he (p q : Fin 3) := clockCharge_update_tt c R k j i p q 0 0
    unfold Screen clockSectorMask at *
    simp_rw [he]
    split_ifs with hmem
    · exact h
    · simp

private def clockFockSectors (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem clockSectorMask_bound (c : Constants) (R : ℝ) (S : Set Four)
    (hS : MeasurableSet S) {n : ℕ} {v : Sector n} (hv : SymmetricSector v) :
    (sectorInner (clockSectorMask c R S v) (clockSectorMask c R S v)).re ≤
      (sectorInner v v).re := by
  have hu := clockSectorMask_valid c R hS hv
  rw [← sectorMass_univ hu, ← sectorMass_univ hv,
    sectorMass_real hu MeasurableSet.univ, sectorMass_real hv MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  exact integral_mono (sectorMass_integrable hu) (sectorMass_integrable hv) fun k =>
    Finset.sum_le_sum fun j _ => by by_cases hk : clockCharge c R k j ∈ S <;>
      simp [clockSectorMask, hk]

private theorem clockSectorMask_exists {c : Constants} (x : Realized c) (R : ℝ)
    (S : Set Four) (hS : MeasurableSet S) (v : x.H.E) :
    ∃ w, ∀ n, x.F.wave n w =ᵐ[volume] clockSectorMask c R S (x.F.wave n v) := by
  apply x.F.full _ (fun n => clockSectorMask_valid c R hS (x.F.valid n v))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n =>
    clockSectorMask_bound c R S hS (x.F.valid n v)) (Complex.hasSum_re (x.F.inner v v)).summable
  rw [← sectorMass_univ (clockSectorMask_valid c R hS (x.F.valid n v))]
  exact measureReal_nonneg

private theorem clockSpectrum_exists {c : Constants} (x : Realized c) (R : ℝ) :
    ∃ P : Spectral x.H Four, ∀ S, MeasurableSet S → ∀ v n, ∀ᵐ k ∂volume, ∀ j,
      x.F.wave n (P.P S v) k j = if clockCharge c R k j ∈ S then x.F.wave n v k j else 0 := by
  let Q := clockFockSectors x
  let charge (q : WaveIndex) (k : Shell q.1) := clockCharge c R k q.2
  obtain ⟨P, hP⟩ := QG.Spectral.sectorSpectral waveMeasure Q.coordinate Q.coordinate_sum charge
    (fun q => clockCharge_measurable c R q.2) (by
      intro S hS v
      obtain ⟨w, hw⟩ := clockSectorMask_exists x R S hS v
      refine ⟨w, fun q => ?_⟩
      filter_upwards [Q.coordinate_ae q w, Q.coordinate_ae q v, hw q.1] with k hW hV hm
      rw [hW, hV]
      change x.F.wave q.1 w k q.2 = _
      rw [hm]
      rfl)
  refine ⟨P, fun S hS v n => ae_all_iff.mpr fun j => ?_⟩
  filter_upwards [hP S hS v ⟨n,j⟩, Q.coordinate_ae ⟨n,j⟩ (P.P S v),
    Q.coordinate_ae ⟨n,j⟩ v] with k h hw hv
  rw [hw, hv] at h
  exact h

/-- The joint clock measurement on the physical Fock space reads energy and
momentum of just the particles in the canonical clock groups at radius R. -/
def balanceClockSpectrum {c : Constants} (x : Realized c) (R : ℝ) : Spectral x.H Four :=
  (clockSpectrum_exists x R).choose

/-- The energy–momentum event is the exact mask on every spin coordinate. -/
theorem balanceClockSpectrum_event {c : Constants} (x : Realized c) (R : ℝ)
    (S : Set Four) (hS : MeasurableSet S) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ j,
      x.F.wave n ((balanceClockSpectrum x R).P S v) k j =
        if (carrierE c R k j, carrierP c R k j) ∈ S then x.F.wave n v k j else 0 :=
  (clockSpectrum_exists x R).choose_spec S hS v n

/-- Exact event mass as the sum over Cartesian Fock sectors in Lebesgue
momentum and counting spin. -/
theorem balanceClockSpectrum_sector_sum {c : Constants} (x : Realized c) (R : ℝ)
    {S : Set Four} (hS : MeasurableSet S) (v : x.H.E) :
    HasSum (fun n => ∫ k : Shell n, ∑ j : Spins n,
      if (carrierE c R k j, carrierP c R k j) ∈ S then ‖x.F.wave n v k j‖ ^ 2 else 0)
      (‖(balanceClockSpectrum x R).P S v‖ ^ 2) := by
  let u := (balanceClockSpectrum x R).P S v
  apply (ShellObservable.mass_sum (clockFockSectors x) u).congr_fun
  intro n
  change _ = (sectorMass (x.F.wave n u)).real univ
  rw [sectorMass_real (x.F.valid n u) MeasurableSet.univ, Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [balanceClockSpectrum_event x R S hS v n] with k hk
  apply Finset.sum_congr rfl
  intro j _
  rw [hk]
  by_cases h : (carrierE c R k j, carrierP c R k j) ∈ S <;> simp [h]

section Polygon

open QG.ScalarModel.BH (Barrier r)
open QG.Canonical.BH.IdleLaw (Live Opening PolygonRead detector)

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {s : Live B} {R : ℝ}

/-- A detected vector has the same joint carrier event at the apparatus
radius as at the setting radius. The equality retains all spin coordinates
and uses exactly the clock-particle equality from the detector. -/
theorem balanceClockSpectrum_of_detector {S : Set Four} (hS : MeasurableSet S)
    {v : x.H.E} (hv : detector R s v) :
    (balanceClockSpectrum x R).P S v = (balanceClockSpectrum x (r s.val.1)).P S v := by
  apply ext_inner_left ℂ
  intro z
  apply (x.F.inner z ((balanceClockSpectrum x R).P S v)).unique
  refine (x.F.inner z ((balanceClockSpectrum x (r s.val.1)).P S v)).congr_fun fun n => ?_
  apply sectorInner_congr EventuallyEq.rfl
  filter_upwards [balanceClockSpectrum_event x R S hS v n,
    balanceClockSpectrum_event x (r s.val.1) S hS v n, hv n] with k hR hs hk
  funext j
  rw [hR, hs]
  by_cases hzero : x.F.wave n v k j = 0
  · simp [hzero]
  have he := (hk j hzero).2.2.2.1
  have hcharge : (carrierE c R k j, carrierP c R k j) =
      (carrierE c (r s.val.1) k j, carrierP c (r s.val.1) k j) := by
    unfold carrierE carrierP
    rw [he]
  by_cases hS' : (carrierE c (r s.val.1) k j, carrierP c (r s.val.1) k j) ∈ S
  · rw [ite_eq_left (hcharge ▸ hS'), ite_eq_left hS']
  · rw [ite_eq_right (hcharge ▸ hS'), ite_eq_right hS']

/-- On a detected vector in the polygon focus the physical clock spectrum
has exactly the canonical joint energy–momentum mass summed over all slots. -/
theorem balanceClockSpectrum_polygon (P : Opening B s.val) (G : PolygonRead P)
    {S : Set Four} (hS : MeasurableSet S) {v : x.H.E} (hv : detector R s v)
    (hf : G.focus v = v) :
    ‖(balanceClockSpectrum x R).P S v‖ ^ 2 =
      ∑' z, ∫ g, ∫ k, ∫ ζ, ∫ y,
        if (ζ,k) ∈ S then ‖G.view z v (g,k,ζ,y)‖ ^ 2 else 0
        ∂volume ∂volume ∂volume ∂P.frame.μ := by
  rw [balanceClockSpectrum_of_detector hS hv]
  exact (balanceClockSpectrum_sector_sum x (r s.val.1) hS v).unique (G.resolve v hf S hS)

end Polygon

end QG.Scalar.Evaporation
