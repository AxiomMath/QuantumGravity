import QG.Scalar.Scattering.LateTime.Groups.LateRadialBox
import QG.Scalar.Scattering.LateTime.Groups.LateCartesianPull
import QG.Scalar.Scattering.LateTime.Groups.LateSpinPull

/-! Identify the almost-everywhere radial sections of the two boxed columns. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lateCartesianCoordinates lateCartesianCoordinates_quasi
  from QG.Scalar.Scattering.LateTime.Groups.LateCartesianPull

private theorem lateBoxSection_good (m n : ℕ) :
    ∀ᵐ z ∂activeSpectatorRestMeasure m n, total z.2.2 = (1,0) ∧ ∀ l, z.2.2 l ≠ 0 := by
  let : IsFiniteMeasure (occupationRestMeasure m) := finite_occupationRestMeasure m
  let : SFinite ((volume : Measure Space3).prod (occupationRestMeasure m)) := Measure.prod.instSFinite
  unfold activeSpectatorRestMeasure
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
    ((ae_occupationRestMeasure_total m).and ((ae_occupationRestMeasure_massShell m).mono fun _ h => h.1)))

private theorem lateBoxSection_of_ae (ϑ : Cutoff) (m n : ℕ)
    (V : Spins (2+m) → RadialProductL2 (activeSpectatorRestMeasure m n))
    (f : Spins (2+m) → ActiveSpectatorRestBase m n → ℝ → ℂ) (μ D : ℝ)
    (he : ∀ i, ⇑(V i) =ᵐ[(activeSpectatorRestMeasure m n).prod (volume : Measure ℝ)]
      fun z => f i z.1 z.2)
    (h : ∀ i z, total z.2.2 = (1,0) → (∀ l, z.2.2 l ≠ 0) →
      ContDiff ℝ 1 (f i z) ∧ ∀ y,
        (f i z y ≠ 0 → ‖z.1‖ ≤ 1 ∧ ‖z.2.1‖ ≤ 1 ∧ massAt ϑ y ∈ Icc μ 1) ∧
        ‖f i z y‖ ≤ D ∧ ‖deriv (f i z) y‖ ≤ D) : LateRadialBox ϑ m n V μ D := by
  intro i
  filter_upwards [ae_radialSection_coe (Lp.memLp (V i)), Measure.ae_ae_eq_curry_of_prod (he i),
    lateBoxSection_good m n] with z hs hr hz
  obtain ⟨hf, hbox⟩ := h i z hz.1 hz.2
  exact ⟨f i z, hf, hs.trans hr, hbox⟩

/-- A pointwise box for an incident wave supplies the boxed incident radial section. -/
theorem late_incident_box {c : Constants} {x : Realized c} (ϑ : Cutoff) {m n : ℕ}
    {u : x.H.E} {U : Sector (2+m+n)} (hu : x.F.wave (2+m+n) u =ᵐ[volume] U)
    (a : Spins n) {μ D : ℝ}
    (h : ∀ (i : Spins (2+m)) (k : Shell n) (v : Space3) (q : Shell (2+m)),
      total q = (1,0) → (∀ l, q l ≠ 0) →
      let f := fun y => restWave ϑ v q
        (invariant c (fun r j => U (Fin.append r k) (Fin.append j a))) y i
      ContDiff ℝ 1 f ∧ ∀ y, (f y ≠ 0 → ‖k‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ massAt ϑ y ∈ Icc μ 1) ∧
        ‖f y‖ ≤ D ∧ ‖deriv f y‖ ≤ D) :
    LateRadialBox ϑ m n (activeSpectatorRestHalfDensity ϑ m n u a) μ D := by
  let F (i : Spins (2+m)) (z : ActiveSpectatorRestBase m n) (y : ℝ) :=
    restWave ϑ z.2.1 z.2.2 (invariant c (fun r j => U (Fin.append r z.1) (Fin.append j a))) y i
  refine lateBoxSection_of_ae ϑ m n _ F μ D ?_ (fun i z hq hlegs => h i z.1 z.2.1 z.2.2 hq hlegs)
  intro i
  have hAppend := (append_swap_volume_preserving (2+m) n).quasiMeasurePreserving.ae hu
  have hCoordinates := (lateCartesianCoordinates_quasi c ϑ m n).ae hAppend
  filter_upwards [activeSpectatorRestHalfDensity_ae ϑ m n u a i, hCoordinates] with z hRest hWave
  dsimp only [lateCartesianCoordinates, occupationLogMassShell] at hWave
  let P := momentumAt ϑ z.1.2.1 z.2
  let q := shellAt z.1.2.2 (massAt ϑ z.2) P
  have hs : spectator (r := 2+m) x u z.1.1 a q =
      invariant c (fun r j => U (Fin.append r z.1.1) (Fin.append j a)) q := by
    funext j
    simp only [spectator, invariant, q, P, hWave]
  exact hRest.trans (congrArg
    (fun g : Spins (2+m) → ℂ =>
      (halfDensity (2+m) (massAt ϑ z.2) P.1 : ℂ) * transport (rest P) q g i) hs)

/-- A pointwise Cartesian row box supplies the boxed angular radial section after spin pullback. -/
theorem late_angular_box (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    {u : LowerClockCartesianL2 m n} {U : Shell n × Shell (2+m) → ℂ}
    (hu : ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] U)
    (j : Spins (2+m)) {μ D : ℝ}
    (h : ∀ (i : Spins (2+m)) (k : Shell n) (v : Space3) (q : Shell (2+m)),
      total q = (1,0) → (∀ l, q l ≠ 0) →
      let f := fun y =>
        let p := shellAt q (massAt ϑ y) (momentumAt ϑ v y)
        star (fixedTotalSpinCoeff (momentumAt ϑ v y) q i j) *
          ((halfDensity (2+m) (massAt ϑ y) (momentumAt ϑ v y).1 : ℂ) *
            ((jac c p : ℂ) * U (k,c.hbar⁻¹ • p)))
      ContDiff ℝ 1 f ∧ ∀ y, (f y ≠ 0 → ‖k‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ massAt ϑ y ∈ Icc μ 1) ∧
        ‖f y‖ ≤ D ∧ ‖deriv f y‖ ≤ D) :
    LateRadialBox ϑ m n (fun i => lateSpinPull ϑ m n i j (lateCartesianPull c ϑ m n u)) μ D := by
  let F (i : Spins (2+m)) (z : ActiveSpectatorRestBase m n) (y : ℝ) :=
    let p := shellAt z.2.2 (massAt ϑ y) (momentumAt ϑ z.2.1 y)
    star (fixedTotalSpinCoeff (momentumAt ϑ z.2.1 y) z.2.2 i j) *
      ((halfDensity (2+m) (massAt ϑ y) (momentumAt ϑ z.2.1 y).1 : ℂ) *
        ((jac c p : ℂ) * U (z.1,c.hbar⁻¹ • p)))
  refine lateBoxSection_of_ae ϑ m n _ F μ D ?_ (fun i z hq hlegs => h i z.1 z.2.1 z.2.2 hq hlegs)
  intro i
  have hCoordinates := (lateCartesianCoordinates_quasi c ϑ m n).ae hu
  filter_upwards [lateSpinPull_ae ϑ m n i j (lateCartesianPull c ϑ m n u),
    lateCartesianPull_ae c ϑ m n u, hCoordinates] with z hSpin hCart hRow
  dsimp only [lateCartesianCoordinates, occupationLogMassShell] at hRow
  refine hSpin.trans ((congrArg
    (fun v : ℂ => star (fixedTotalSpinCoeff (momentumAt ϑ z.1.2.1 z.2) z.1.2.2 i j) * v)
    hCart).trans ?_)
  simp only [F, occupationLogMassShell, hRow]

end QG.Scalar.Scattering
