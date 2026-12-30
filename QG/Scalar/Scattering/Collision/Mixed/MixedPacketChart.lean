import QG.Scalar.Scattering.Collision.Mixed.MixedPacketDisintegration
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedWickChart
import QG.Scalar.Scattering.Collision.Angular.MixedChartCoefficient
import QG.Scalar.Scattering.Clustering.NoSpectators

/-! The mixed angular chart of an injected physical mass-cut packet. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame

open ScalarModel Boson Canonical.CellFrame Canonical.LogMass

open private ae_invariant_congr from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private ae_velocityMassBase_of_occupation
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularMassCutSectionActions
open private invariant_symmetrize_cartesian from QG.Scalar.Scattering.Clustering.NoSpectators
open private symmetrize_mixedChartLabel_spin_zero
  from QG.Scalar.Scattering.Collision.Angular.MixedChartCoefficient
open private exchangePair exchangePair_spin from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedWickChart

/-- The invariant label's support in the original mass event puts the injection
in the fixed space of the physical mass-cut projection. -/
theorem mixedChartLabel_inject_mem_massCutFock {c : Constants} {x : Realized c}
    (p : Packets x) {massFloor : ℝ} {f : Four → Angular}
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hSupport : ∀ P ∈ futureCone, P ∉ massEvent (c := c) massFloor → f P = 0) :
    p.inject 2 (mixedChartLabel f) ∈ massCutFock x massFloor := by
  classical
  let v := p.inject 2 (mixedChartLabel f)
  let B := massEvent (c := c) massFloor
  have hB : MeasurableSet B := massEvent_measurable (c := c) massFloor
  change x.F.charge.P B v = v
  apply wave_extensionality x.F
  intro n
  by_cases hn : 2 = n
  · subst n
    filter_upwards [x.F.particles B hB 2 v, p.same 2 (mixedChartLabel f) hf,
      ae_timelike_freeTotal c (n := 2) le_rfl] with k hk hw hT
    rw [hk]
    split_ifs with hEvent
    · rfl
    · rw [hw]
      have hZero : f (total (c.hbar • k)) = 0 :=
        hSupport _ ((freeTotal_eq_total c k) ▸ hT) ((freeTotal_eq_total c k) ▸ hEvent)
      funext i
      change (0 : ℂ) = symmetrize (cartesian c (mixedChartLabel f)) k i
      unfold symmetrize
      have hPerm (σ : Equiv.Perm (Fin 2)) :
          cartesian c (mixedChartLabel f) (k ∘ σ) (i ∘ σ) = 0 := by
        have he : total (c.hbar • (k ∘ σ)) = total (c.hbar • k) :=
          total_perm σ (c.hbar • k)
        cases h₀ : i (σ 0) <;> cases h₁ : i (σ 1) <;>
          simp [cartesian, mixedChartLabel, Function.comp_apply, h₀, h₁, he, hZero]
      simp [hPerm]
  · filter_upwards [x.F.particles B hB n v, p.others 2 (mixedChartLabel f) hf n hn]
      with k hk hw
    rw [hk, hw]
    split_ifs <;> rfl

private theorem ae_invariant_mixedChartInjection {c : Constants} {x : Realized c}
    (p : Packets x) (ϑ : Cutoff) {f : Four → Angular}
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    {v : x.H.E} (hv : v = p.inject 2 (mixedChartLabel f)) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      invariant c (x.F.wave 2 v) =ᵐ[occupationFibreMeasure 0 (massVelocityTotal ϑ t)]
        symmetrize (mixedChartLabel f) := by
  have hCartesian : x.F.wave 2 v =ᵐ[volume] symmetrize (cartesian c (mixedChartLabel f)) :=
    hv ▸ p.same 2 (mixedChartLabel f) hf
  have hInvariant : invariant c (x.F.wave 2 v) =ᵐ[occupationPacketMeasure 0]
      symmetrize (mixedChartLabel f) := by
    have hLegs := (ae_shell_leg_ne_zero 2).filter_mono
      (withDensity_absolutelyContinuous (volume : Measure (Shell 2))
        (fun q => ENNReal.ofReal (onShell q))).ae_le
    filter_upwards [ae_invariant_congr c 0 hCartesian, hLegs] with q hq hqLegs
    exact hq.trans (invariant_symmetrize_cartesian (mixedChartLabel f) q hqLegs)
  have hBase := ae_velocityMassBase_of_occupation ϑ
    ((measurePreserving_occupationVelocityShell ϑ 0).quasiMeasurePreserving.ae hInvariant)
  filter_upwards [hBase] with t ht
  let P := massVelocityTotal ϑ t
  let hP : P ∈ futureCone := massVelocityTotal_future ϑ t
  let e := fixedTotalShellEquiv 0 P hP
  have hMass : invariantMass P = massAt ϑ t.1 := invariantMass_mass_velocity ϑ t.1 t.2
  filter_upwards [(quasiMeasurePreserving_fixedTotalShellEquiv_symm 0 P hP).ae ht] with q hq
  have hShell : occupationVelocityShell ϑ (t.1,t.2,e.symm q) = q := by
    have he : fixedTotalShellEquiv 0 P hP (e.symm q) = q := e.apply_symm_apply q
    rw [fixedTotalShellEquiv_apply, hMass] at he
    rw [occupationVelocityShell_formula]
    change shellAt (e.symm q) (massAt ϑ t.1) P = q
    exact he
  rw [hShell] at hq
  exact hq

private theorem mixedChartLabel_symmetrize_scalarFirst (f : Four → Angular)
    {P : Four} (hP : P ∈ futureCone) (a : Angle) (i : Hel) :
    symmetrize (mixedChartLabel f) (boostedRestPair P a) ![sc, Sum.inl i] =
      ((Real.sqrt 2 : ℂ) * f P a i) / 2 := by
  rw [symmetrize_two_slots, mixedChartLabel_boosted f hP]
  change (_ + mixedChartLabel f (boostedRestPair P a ∘ exchangePair)
    (![sc, Sum.inl i] ∘ exchangePair)) / 2 = _
  rw [exchangePair_spin]
  simp [mixedChartLabel]

/-- The physical two-particle rest section of the injection has only mixed
spin slots and the angular wave carries precisely the common mass scale. -/
theorem ae_massCutRestSections_mixedChartInjection {c : Constants} {x : Realized c}
    (p : Packets x) (ϑ : Cutoff) {massFloor : ℝ} (hFloor : 0 < massFloor)
    {f : Four → Angular} (hf : Ordered (cartesian c (mixedChartLabel f)))
    (v : massCutFock x massFloor) (hv : v.val = p.inject 2 (mixedChartLabel f)) :
    ∀ᵐ t ∂velocityMassBaseMeasure,
      let P := massVelocityTotal ϑ t
      let u := fixedTotalOccupationSumUnitary P (massVelocityTotal_future ϑ t)
        (massCutRestSections x ϑ hFloor v t)
      (∀ᵐ q ∂occupationFibreMeasure 0 P, ∀ i : Spins 2,
        ¬ mixedPair i → fixedTotalOccupationWave (u 0) q i = 0) ∧
      fixedTotalMixedAngularWave (u 0) =ᵐ[angularPhase]
        fun a => (velocityMassScale ϑ 0 t.1 : ℂ) * f P a.1 a.2 := by
  filter_upwards [ae_massCutRestSections_invariant x ϑ hFloor v,
    ae_invariant_mixedChartInjection p ϑ hf hv] with t ht hSym
  let P := massVelocityTotal ϑ t
  let hP : P ∈ futureCone := massVelocityTotal_future ϑ t
  let u := fixedTotalOccupationSumUnitary P hP (massCutRestSections x ϑ hFloor v t)
  change ∃ hP : P ∈ futureCone, _ at ht
  obtain ⟨hP', ht⟩ := ht
  have hw : ∀ᵐ q ∂occupationFibreMeasure 0 P, ∀ i : Spins 2,
      fixedTotalOccupationWave (u 0) q i =
        (velocityMassScale ϑ 0 t.1 : ℂ) * symmetrize (mixedChartLabel f) q i := by
    filter_upwards [ht 0, hSym] with q hq hs i
    exact (hq i).trans (congrArg (fun z : Spins 2 → ℂ =>
      (velocityMassScale ϑ 0 t.1 : ℂ) * z i) hs)
  change (∀ᵐ q ∂occupationFibreMeasure 0 P, ∀ i : Spins 2,
    ¬ mixedPair i → fixedTotalOccupationWave (u 0) q i = 0) ∧
    fixedTotalMixedAngularWave (u 0) =ᵐ[angularPhase]
      fun a => (velocityMassScale ϑ 0 t.1 : ℂ) * f P a.1 a.2
  constructor
  · filter_upwards [hw] with q hq i hi
    rw [hq, symmetrize_mixedChartLabel_spin_zero f q i hi, mul_zero]
  · have hPair : MeasurePreserving (boostedRestPair P) phaseTwo (occupationFibreMeasure 0 P) :=
      ⟨measurable_boostedRestPair.of_uncurry_left, by rw [occupationFibreMeasure, ite_eq_left hP]⟩
    have hProj := Measure.quasiMeasurePreserving_fst (μ := phaseTwo) (ν := (Measure.count : Measure Hel))
    filter_upwards [hProj.ae (hPair.quasiMeasurePreserving.ae hw)] with a ha
    change (Real.sqrt 2 : ℂ) *
      fixedTotalOccupationWave (u 0) (boostedRestPair P a.1) ![sc, Sum.inl a.2] =
        (velocityMassScale ϑ 0 t.1 : ℂ) * f P a.1 a.2
    rw [ha ![sc, Sum.inl a.2], mixedChartLabel_symmetrize_scalarFirst f hP]
    have hSq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
    linear_combination hSq * (velocityMassScale ϑ 0 t.1 : ℂ) * f P a.1 a.2 / 2

end QG.Scalar.Scattering.AnnularFrame
