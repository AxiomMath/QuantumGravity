import QG.Scalar.Laboratory.Dials.DialStrictGapSector
import QG.Scalar.Laboratory.Dials.ClockSupply
import QG.Scalar.Laboratory.Dials.LabCapTail

/-! Sector support sufficient for preserving every installed clock vacuum under
the original sharp sum-of-radii energy projection. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Boson Recognition QG.Scalar.Microscopic Canonical.InstalledSupply
open Canonical.Timing (Preset)

open private visitRemainderSubmodule from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private labEnergyProjection_wave from QG.Scalar.Laboratory.Controls.LabPacketEnergy

variable {c : Constants} {x : Realized c} {r : ℕ}

/-- Every occupied momentum and spin coordinate of the original waves
obeys the one-particle support condition. The vacuum imposes no condition. -/
def DialSectorLegSupport (allowed : Space3 → Component → Prop) (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ a : Spins n,
    x.F.wave n v k a ≠ 0 → ∀ j, allowed (k j) (a j)

/-- A sharp spectral projection multiplies the entire original sector row
by its one joint sum-of-radii indicator, preserving its coordinate support. -/
theorem DialSectorLegSupport.energyProjection
    {allowed : Space3 → Component → Prop} {v : x.H.E}
    (hv : DialSectorLegSupport allowed v) {E : Set ℝ} (hE : MeasurableSet E) :
    DialSectorLegSupport allowed (x.F.energy.P E v) := by
  intro n
  filter_upwards [hv n, labEnergyProjection_wave x hE n v] with k hk hProj a ha j
  rw [hProj] at ha
  by_cases hEnergy : (freeTotal c.hbar k).1 ∈ E
  · exact hk a (by simpa only [ite_eq_left hEnergy] using ha) j
  · exact (ha (by simp only [ite_eq_right hEnergy, Pi.zero_apply])).elim

private theorem expVec_inner_eq_of_legSupport
    {allowed : Space3 → Component → Prop} {v : x.H.E} (hv : DialSectorLegSupport allowed v)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hAgree : ∀ᵐ p ∂volume, ∀ a, allowed p a → f p a = g p a) :
    ⟪x.F.expVec f, v⟫_ℂ = ⟪x.F.expVec g, v⟫_ℂ := by
  rw [← (x.F.inner (x.F.expVec f) v).tsum_eq, ← (x.F.inner (x.F.expVec g) v).tsum_eq]
  apply tsum_congr
  intro n
  rw [sectorInner_congr (x.F.exponential f hf n) EventuallyEq.rfl,
    sectorInner_congr (x.F.exponential g hg n) EventuallyEq.rfl]
  apply integral_congr_ae
  have hEval (j : Fin n) := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure Space3)) j).ae hAgree
  filter_upwards [hv n, ae_all_iff.mpr hEval] with k hk hLocal
  apply Finset.sum_congr rfl
  intro a _
  by_cases hRow : x.F.wave n v k a = 0
  · simp only [hRow, mul_zero]
  · have hTest : exponentialSector f n k a = exponentialSector g n k a := by
      unfold exponentialSector
      rw [Finset.prod_congr rfl (fun j _ => hLocal j (a j) (hk a hRow j))]
    rw [hTest]

private theorem visitCoherentSubspace_none {ι : Type} (e : ι → Amp) :
    visitCoherentSubspace (visitSectors x) e (fun _ => False) =
      dialOrthogonalCoherentSpan (visitSectors x) e := by
  unfold visitCoherentSubspace dialOrthogonalCoherentSpan visitRemainderSubmodule
  refine congrArg (fun A : Set x.H.E => (Submodule.span ℂ A).topologicalClosure) ?_
  ext v
  constructor
  · rintro ⟨f, hf, he, rfl⟩
    exact ⟨⟨⟨f, hf⟩, fun i => he i id⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.val.val, f.val.property, fun i _ => f.property i, rfl⟩

/-- If all clock amplitudes vanish on allowed legs, a vector supported on such
legs belongs to the closed physical remainder of the entire clock list. -/
theorem DialSectorLegSupport.mem_dialOrthogonalCoherentSpan {ι : Type} [DecidableEq ι]
    (e : ι → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    {allowed : Space3 → Component → Prop} {v : x.H.E}
    (hv : DialSectorLegSupport allowed v)
    (hClock : ∀ᵐ p ∂volume, ∀ a, allowed p a → ∀ i, e i p a = 0) :
    v ∈ dialOrthogonalCoherentSpan (visitSectors x) e := by
  let S := visitSectors x
  let none : ι → Prop := fun _ => False
  rw [← visitCoherentSubspace_none e]
  change v ∈ visitCoherentSubspace S e none
  apply (visitCoherentProjection_eq_self S e none v).mp
  apply eqByTotal (physicalCoherent_total e he S)
  rintro ⟨z, f⟩
  rw [← visitCoherentProjection_inner, visitCoherentProjection_filter S e he ho]
  have hFilter (decision : DecidablePred none) : @Finsupp.filter ι ℂ _ none decision z = 0 := by
    ext i
    simp [none]
  have hf := f.val.property
  have hg := amplitude_add (portSum_valid e he z) hf
  simp only [physicalCoherent]
  rw [hFilter, map_zero, zero_add]
  dsimp only [S]
  rw [visitSectors_expVec x _ hf, visitSectors_expVec x _ hg]
  apply expVec_inner_eq_of_legSupport hv hf hg
  filter_upwards [hClock] with p hp a ha
  have hPort : portSum e z p a = 0 := by
    simp only [portSum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, hp a ha, smul_zero, Finset.sum_const_zero]
  simp only [Pi.add_apply, hPort, zero_add]

/-- A componentwise support certificate gives preservation in the actual
installed zero-clock range under any measurable free-energy cut. -/
theorem DialSectorLegSupport.energyProjection_mem_zeroClockRange
    (B : Canonical.Timing.DialBank x r) (T : Columns x.H (Clock r → ℕ))
    (hRange : range (T.V 0) =
      (dialOrthogonalCoherentSpan (visitSectors x) (clockAmp B) : Set x.H.E))
    {allowed : Space3 → Component → Prop} {v : x.H.E}
    (hv : DialSectorLegSupport allowed v)
    (hClock : ∀ᵐ p ∂volume, ∀ a, allowed p a → ∀ i, clockAmp B i p a = 0)
    {E : Set ℝ} (hE : MeasurableSet E) :
    x.F.energy.P E v ∈ range (T.V 0) := by
  rw [hRange]
  exact (hv.energyProjection hE).mem_dialOrthogonalCoherentSpan (clockAmp B)
    (fun i => (clockAmp_valid B i).1) (clockAmp_pair B) hClock

/-- Both orientations of the installed clock vanish on the scalar
component and on any radial set from which the original clock is absent. -/
theorem clockAmp_ae_zero_of_scalar_or_radial (B : Canonical.Timing.DialBank x r)
    (R : Set ℝ)
    (hRadial : ∀ s k, ∀ᵐ p ∂volume, ‖p‖ ∈ R → B.f s k p = 0) :
    ∀ᵐ p ∂volume, ∀ a, (a = sc ∨ ‖p‖ ∈ R) → ∀ i, clockAmp B i p a = 0 := by
  let _ : Finite Preset := Fields.preset_finite
  have hZero (i : Clock r) : ∀ᵐ p ∂volume, ‖p‖ ∈ R → clockAmp B i p = 0 := by
    rcases i with ⟨⟨s, k⟩, b⟩
    cases b
    · exact hRadial s k
    · have hMate := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae
        (hRadial s k)
      filter_upwards [hMate] with p hp hR
      have hz := hp (by simpa only [norm_neg] using hR)
      funext a
      simp [clockAmp, realMate, hz]
  have hScalar (i : Clock r) : ∀ᵐ p ∂volume, clockAmp B i p sc = 0 :=
    (clockAmp_valid B i).2
  filter_upwards [ae_all_iff.mpr hZero, ae_all_iff.mpr hScalar] with p hp hs a ha i
  rcases ha with rfl | hR
  · exact hs i
  · exact congrFun (hp i hR) a

/-- On rows whose occupied legs are scalar or have radii in a set disjoint
from the clock support, the original sharp cap projection retains the
installed clock vacuum. The reflected modes are included by radial symmetry. -/
theorem energyProjection_mem_zeroClockRange_of_scalar_or_radial
    (B : Canonical.Timing.DialBank x r) (T : Columns x.H (Clock r → ℕ))
    (hRange : range (T.V 0) =
      (dialOrthogonalCoherentSpan (visitSectors x) (clockAmp B) : Set x.H.E))
    {R : Set ℝ} (hRadial : ∀ s k, ∀ᵐ p ∂volume, ‖p‖ ∈ R → B.f s k p = 0)
    {v : x.H.E} (hv : DialSectorLegSupport (fun p a => a = sc ∨ ‖p‖ ∈ R) v) (d : ℝ) :
    x.F.energy.P (Iic d) v ∈ range (T.V 0) :=
  hv.energyProjection_mem_zeroClockRange B T hRange
    (clockAmp_ae_zero_of_scalar_or_radial B R hRadial) measurableSet_Iic

/-- Disjoint closed radial annuli certify the clock vanishing condition.
The original and reflected branch use the same radial interval. -/
theorem clockAmp_ae_zero_of_scalar_or_disjointAnnulus
    (B : Canonical.Timing.DialBank x r) {l u : ℝ}
    (hApart : ∀ s k, ∃ a b : ℝ, Disjoint (Icc l u) (Icc a b) ∧
      (∀ᵐ p ∂volume, ‖p‖ ∉ Icc a b → B.f s k p = 0)) :
    ∀ᵐ p ∂volume, ∀ a, (a = sc ∨ ‖p‖ ∈ Icc l u) → ∀ i, clockAmp B i p a = 0 := by
  apply clockAmp_ae_zero_of_scalar_or_radial
  intro s k
  obtain ⟨a, b, hDisjoint, hSupport⟩ := hApart s k
  exact hSupport.mono fun p hp hR => hp (fun hpR => Set.disjoint_left.mp hDisjoint hR hpR)

/-- The scalar or disjoint-annulus subclass has exactly the original
above-cap mass as its squared distance to the installed capped space. -/
theorem zeroClockCapProjection_error_sq_of_scalar_or_disjointAnnulus
    (B : Canonical.Timing.DialBank x r) (T : Columns x.H (Clock r → ℕ))
    (hRange : range (T.V 0) =
      (dialOrthogonalCoherentSpan (visitSectors x) (clockAmp B) : Set x.H.E))
    {l u : ℝ} (hApart : ∀ s k, ∃ a b : ℝ, Disjoint (Icc l u) (Icc a b) ∧
      (∀ᵐ p ∂volume, ‖p‖ ∉ Icc a b → B.f s k p = 0))
    {v : x.H.E} (hv : DialSectorLegSupport (fun p a => a = sc ∨ ‖p‖ ∈ Icc l u) v) (d : ℝ) :
    ‖v - zeroClockCapProjection T d v‖ ^ 2 = (x.F.energy.law v).real (Ioi d) :=
  zeroClockCapProjection_error_sq_of_preserved T d v
    (hv.energyProjection_mem_zeroClockRange B T hRange
      (clockAmp_ae_zero_of_scalar_or_disjointAnnulus B hApart) measurableSet_Iic)

private theorem symmetrizedProduct_legSupport {n : ℕ}
    {allowed : Space3 → Component → Prop} (f : Fin n → Amp)
    (hf : ∀ j, ∀ᵐ p ∂volume, ∀ a, f j p a ≠ 0 → allowed p a) :
    ∀ᵐ k : Shell n ∂volume, ∀ a : Spins n,
      symmetrize (productSector f) k a ≠ 0 → ∀ j, allowed (k j) (a j) := by
  have hEval (j : Fin n) := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure Space3)) j).ae (hf j)
  have hOrd : ∀ᵐ k : Shell n ∂volume, ∀ a : Spins n,
      productSector f k a ≠ 0 → ∀ j, allowed (k j) (a j) := by
    filter_upwards [ae_all_iff.mpr hEval] with k hk a hProduct j
    apply hk j (a j)
    intro hz
    exact hProduct (Finset.prod_eq_zero (Finset.mem_univ j) hz)
  have hPerm (σ : Equiv.Perm (Fin n)) := (shell_perm_preserving σ).quasiMeasurePreserving.ae hOrd
  filter_upwards [ae_all_iff.mpr hPerm] with k hk a hSym j
  by_contra hForbidden
  apply hSym
  unfold symmetrize
  rw [Finset.sum_eq_zero]
  · exact zero_div _
  · intro σ _
    by_contra hProduct
    have hAllowed := hk σ (a ∘ σ) hProduct (σ.symm j)
    exact hForbidden (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hAllowed)

/-- A realized single-sector mixed packet carries the leg support of its
one-particle factors through the full bosonic symmetrization. -/
theorem DialSectorLegSupport.of_mixedSector {n : ℕ}
    {allowed : Space3 → Component → Prop} {v : x.H.E} (f : Fin n → Amp)
    (hf : ∀ j, ∀ᵐ p ∂volume, ∀ a, f j p a ≠ 0 → allowed p a)
    (hWave : x.F.wave n v =ᵐ[volume] symmetrize (productSector f))
    (hOther : ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) :
    DialSectorLegSupport allowed v := by
  intro m
  by_cases hm : m = n
  · subst m
    filter_upwards [hWave, symmetrizedProduct_legSupport f hf] with k hk hSupport a ha j
    rw [hk] at ha
    exact hSupport a ha j
  · filter_upwards [hOther m hm] with k hk a ha _
    exact (ha (by rw [hk]; rfl)).elim

/-- Scalar-only factors and factors supported on the same radial set may
be mixed in the physical sector product. -/
theorem DialSectorLegSupport.of_scalar_or_radialMixedSector {n : ℕ}
    {R : Set ℝ} {v : x.H.E} (f : Fin n → Amp)
    (hf : ∀ j, ScalarOnly (f j) ∨ (∀ᵐ p ∂volume, ‖p‖ ∉ R → f j p = 0))
    (hWave : x.F.wave n v =ᵐ[volume] symmetrize (productSector f))
    (hOther : ∀ m, m ≠ n → x.F.wave m v =ᵐ[volume] 0) :
    DialSectorLegSupport (fun p a => a = sc ∨ ‖p‖ ∈ R) v := by
  apply DialSectorLegSupport.of_mixedSector f _ hWave hOther
  intro j
  rcases hf j with hScalar | hRadial
  · filter_upwards [hScalar] with p hp a ha
    left
    rcases a with ⟨i, l⟩ | ⟨⟩
    · exact (ha (hp i l)).elim
    · rfl
  · filter_upwards [hRadial] with p hp a ha
    right
    exact not_not.mp (fun h => ha (congrFun (hp h) a))

end QG.Scalar.Laboratory
