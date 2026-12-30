import QG.ScalarModel.BlackHoles.Material

/-! The classical continuation and the one-sided junction use the same material tensor and
the same old branch. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Canonical.MaterialDomain

open ScalarModel ScalarModel.BH

/-- These choices enter the absolute response before either experiment chooses
its settings. The powered and idle radius floors are supplied separately. -/
structure Controls where
  centre : ℝ
  width : ℝ
  inner : ℝ
  outer : ℝ
  keep : ℝ → ℝ
  bridge : ℝ → ℝ
  average : ℝ → ℝ
  shell : 0 < width ∧ width < 0.002 ∧ centre ∈ Set.Ioo 1.9694 1.9709 ∧
    1.98 < inner ∧ inner < outer ∧ outer < 2
  switches : step keep inner outer ∧ step bridge (1/3) (2/3)
  averageLaw : smoothDensity average (-0.002) 0.002 ∧ Function.Even average
  debitFall : ℝ → ℝ
  debitReturn : ℝ → ℝ
  debit : step (fun t => 1-debitFall t) 5 6 ∧ smoothDensity debitReturn (1/3) (2/3)
  poweredScale : ℝ
  poweredRamp : ℝ → ℝ
  powered : 0 < poweredScale ∧ step poweredRamp 1 2
  idleWidth : ℝ
  idleRamp : ℝ → ℝ
  idle : 0 < idleWidth ∧ step idleRamp 1 2

def Controls.shellMatches {b : Radius} (C : Controls) (j : ScalarModel.BH.Late.Shell b) : Prop :=
  j.x = C.centre ∧ j.η = C.width ∧ j.x₀ = C.inner ∧ j.x₁ = C.outer ∧
    j.keep = C.keep ∧ j.β = C.bridge ∧
    j.avg = fun t => C.average (t/j.floor)/j.floor

def Controls.poweredOn (C : Controls) (R m : ℝ) := C.poweredRamp (m/(C.poweredScale*R))

def Controls.idleOn (C : Controls) (R endpoint θ u m : ℝ) :=
  C.idleRamp ((u/R^3-endpoint)/C.idleWidth) * C.idleRamp (m/(θ*R)-2)

def lateDomain (t₀ : ℝ) : Set Plane := {p | t₀ < p.1 ∧ 0 < p.2}

theorem isOpen_lateDomain (t₀ : ℝ) : IsOpen (lateDomain t₀) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

structure Branch where
  mass : Radial
  sign : Radial
  tilt : Radial
  lapse : Radial
  stress : Plane → Stress

def Branch.metric (G : Branch) : Base := baseMetric G.lapse G.sign G.tilt

/-- The undifferentiated quantity inside the time derivative of V.lapse. -/
def Branch.angularFlux (G : Branch) (p : Plane) : ℝ :=
  G.lapse p * p.2^2 * ((G.metric p)⁻¹ * (G.stress p).1) 0 1

/-- At a zero of the lapse sign the shift is locally the advanced value.
Thus the quotients used by the metric and lapse have genuine zero extensions. -/
structure Regular (t₀ : ℝ) (G : Branch) (entries : Plane → Plane) : Prop where
  mass : ContDiffOn ℝ 2 G.mass (lateDomain t₀)
  sign : ContDiffOn ℝ 2 G.sign (lateDomain t₀)
  tilt : ContDiffOn ℝ 2 G.tilt (lateDomain t₀)
  lapse : ContDiffOn ℝ 2 G.lapse (lateDomain t₀)
  entries : ContDiffOn ℝ 1 entries (lateDomain t₀)
  zero : ∀ p ∈ lateDomain t₀, G.sign p = 0 → G.tilt =ᶠ[𝓝 p] (1 : Radial)

theorem Regular.quotientAtZero {t₀ : ℝ} {G : Branch} {entries : Plane → Plane}
    (H : Regular t₀ G entries) {p : Plane} (hp : p ∈ lateDomain t₀) (hz : G.sign p = 0) :
    (fun q => (1-G.tilt q^2)/G.sign q) =ᶠ[𝓝 p] (0 : Radial) := by
  filter_upwards [H.zero p hp hz] with q hq
  simp [hq]

theorem Regular.timeTiltAtZero {t₀ : ℝ} {G : Branch} {entries : Plane → Plane}
    (H : Regular t₀ G entries) {p : Plane} (hp : p ∈ lateDomain t₀) (hz : G.sign p = 0) :
    dv G.tilt p = 0 := by
  unfold dv
  rw [(H.zero p hp hz).fderiv_eq]
  simp

/-- Both derivatives of the weighted radial tail used in the material current
are actual derivatives on the classical side. -/
structure TailJet (t₀ : ℝ) (density tail : Radial) : Prop where
  integrable : ∀ p ∈ lateDomain t₀,
    IntegrableOn (fun r => 4*Real.pi*r^2*density (p.1,r)) (Set.Ioi p.2) ∧
    IntegrableOn (fun r => 4*Real.pi*r^2*dv density (p.1,r)) (Set.Ioi p.2)
  time : ∀ p ∈ lateDomain t₀, HasDerivAt (fun t => tail (t,p.2))
    (∫ r in Set.Ioi p.2, 4*Real.pi*r^2*dv density (p.1,r)) p.1
  radial : ∀ p ∈ lateDomain t₀, HasDerivAt (fun r => tail (p.1,r))
    (-4*Real.pi*p.2^2*density p) p.2

/-- The old density jet and the actual mass primitive used by the bridge have
the indicated left derivatives. They are tested on every sampled old radius. -/
structure OldJet (t₀ : ℝ) (r : ℝ) (density mass : Radial) (ret : ℝ → ℝ) : Prop where
  integrable : IntegrableOn (fun a => 4*Real.pi*a^2*density (t₀,a)) (Set.Ioi r) ∧
    IntegrableOn (fun a => 4*Real.pi*a^2*dv density (t₀,a)) (Set.Ioi r)
  time : ∀ a ≥ r, HasDerivWithinAt (fun t => density (t,a)) (dv density (t₀,a)) (Set.Iic t₀) t₀
  massTime : HasDerivWithinAt (fun t => mass (t,r))
    (deriv ret t₀ + ∫ a in Set.Ioi r, 4*Real.pi*a^2*dv density (t₀,a)) (Set.Iic t₀) t₀

def glued {α : Type*} (t₀ : ℝ) (left right : ℝ → α) (t : ℝ) :=
  if t < t₀ then left t else right t

theorem glued_continuous {α : Type*} [TopologicalSpace α] {t₀ : ℝ} {left right : ℝ → α}
    (hl : ContinuousWithinAt left (Set.Iic t₀) t₀) (hr : ContinuousWithinAt right (Set.Ici t₀) t₀)
    (same : left t₀ = right t₀) : ContinuousAt (glued t₀ left right) t₀ := by
  have leftTrace : Set.EqOn (glued t₀ left right) left (Set.Iic t₀) := by
    intro t ht
    rcases lt_or_eq_of_le (Set.mem_Iic.mp ht) with h | rfl
    · simp [glued, h]
    · simpa [glued] using same.symm
  have rightTrace : Set.EqOn (glued t₀ left right) right (Set.Ici t₀) := by
    intro t ht
    simp [glued, not_lt_of_ge (Set.mem_Ici.mp ht)]
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]
  exact (hl.congr leftTrace (leftTrace (Set.mem_Iic.mpr le_rfl))).union
    (hr.congr rightTrace (rightTrace (Set.mem_Ici.mpr le_rfl)))

/-- The radial lapse derivative at the join is the derivative along the
physical radius. The continuity of the angular flux removes a jump term from
its distributional time derivative. -/
structure Junction (t₀ inner : ℝ) (old next : Branch) : Prop where
  time : ∀ a > inner,
    let p := (t₀,a)
    old.mass p = next.mass p ∧ old.tilt p = next.tilt p ∧
    ∃ m b,
      HasDerivWithinAt (fun t => old.mass (t,a)) m (Set.Iic t₀) t₀ ∧
      HasDerivWithinAt (fun t => next.mass (t,a)) m (Set.Ici t₀) t₀ ∧
      HasDerivWithinAt (fun t => old.tilt (t,a)) b (Set.Iic t₀) t₀ ∧
      HasDerivWithinAt (fun t => next.tilt (t,a)) b (Set.Ici t₀) t₀
  lapseTrace : ∀ a > inner,
    ∃ nOld nNext,
      HasDerivWithinAt (fun t => old.lapse (t,a)) nOld (Set.Iic t₀) t₀ ∧
      HasDerivWithinAt (fun t => next.lapse (t,a)) nNext (Set.Ici t₀) t₀
  radius : ∀ a > inner,
    old.lapse (t₀,a) = next.lapse (t₀,a) ∧
    ∃ n m,
      HasDerivAt (fun r => old.lapse (t₀,r)) n a ∧ HasDerivAt (fun r => next.lapse (t₀,r)) n a ∧
      HasDerivAt (fun r => old.mass (t₀,r)) m a ∧ HasDerivAt (fun r => next.mass (t₀,r)) m a
  base : ∀ a > inner,
    let left := fun t => (old.stress (t,a)).1
    let right := fun t => (next.stress (t,a)).1
    left t₀ = right t₀ ∧ ContinuousWithinAt left (Set.Iic t₀) t₀ ∧
      ContinuousWithinAt right (Set.Ici t₀) t₀
  flux : ∀ a > inner,
    let left := fun t => old.angularFlux (t,a)
    let right := fun t => next.angularFlux (t,a)
    left t₀ = right t₀ ∧ ContinuousWithinAt left (Set.Iic t₀) t₀ ∧
      ContinuousWithinAt right (Set.Ici t₀) t₀

theorem Junction.angularFluxContinuous {t₀ inner : ℝ} {old next : Branch}
    (H : Junction t₀ inner old next) {a : ℝ} (ha : inner < a) :
    ContinuousAt (glued t₀ (fun t => old.angularFlux (t,a)) (fun t => next.angularFlux (t,a))) t₀ :=
  let ⟨same, left, right⟩ := H.flux a ha
  glued_continuous left right same

theorem Junction.lapseContinuous {t₀ inner : ℝ} {old next : Branch}
    (H : Junction t₀ inner old next) {a : ℝ} (ha : inner < a) :
    ContinuousAt (glued t₀ (fun t => old.lapse (t,a)) (fun t => next.lapse (t,a))) t₀ :=
  let ⟨_, _, left, right⟩ := H.lapseTrace a ha
  glued_continuous left.continuousWithinAt right.continuousWithinAt (H.radius a ha).1

end QG.Canonical.MaterialDomain
