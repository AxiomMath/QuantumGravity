import QG.Canonical.BlackHoles.Capture
import QG.Canonical.BlackHoles.ReferenceShell

/-! The spatial source test at the two actual bare marks. The selected scalar group retains
all other particles as spectators. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology

namespace QG.Canonical.BareSource
open ScalarModel ScalarModel.BH

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} (B : QG.Canonical.BH.System w f J F)

def state (i l : Bool) (R : ℝ) : x.H.E :=
  QG.Canonical.BH.actual B.pair w i R (BareCut.date l R)

def hardMean (i l : Bool) (R : ℝ) :=
  QG.Canonical.BH.means B i R (BareCut.date l R)

theorem hardMean_actual (i l : Bool) (R : ℝ) :
    hardMean B i l R = rawMean B.prices.hard (ordinary x (state B i l R)) := rfl

def travellingMean (i l : Bool) (R : ℝ) :=
  rawMean (B.prices.travelling R) (ordinary x (state B i l R))

def held (i l : Bool) (R : ℝ) :=
  QG.Canonical.BH.S_hold B.wave (QG.Canonical.BH.labels B i R) (BareCut.date l R)

def distant (i l : Bool) (R : ℝ) := travellingMean B i l R + held B i l R

def retained (i l : Bool) (R : ℝ) := hardMean B i l R - held B i l R

theorem massBookkeeping (i l : Bool) (R : ℝ) :
    retained B i l R + distant B i l R = hardMean B i l R + travellingMean B i l R := by
  unfold retained distant
  ring

def hardIndices (edge : ℝ) {n : ℕ} (k : Shell n) (s : Spins n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => s j = sc ∧ edge < frequency c (k j))

def accepts (edge m : ℝ) {n : ℕ} (k : Shell n) (s : Spins n) : Prop :=
  let hard := hardIndices (c := c) edge k s
  (hard.card = 8 ∨ hard.card = 9) ∧
    ∀ j, if j ∈ hard then frequency c (k j) ∈ Body.hardBand m
      else frequency c (k j) ≤ edge ∧ frequency c (k j) ≤ m / 25

theorem readsExactGroup {edge m : ℝ} {n : ℕ} {k : Shell n} {s : Spins n}
    (h : accepts (c := c) edge m k s) (j : Fin n) :
    j ∈ hardIndices (c := c) edge k s ↔
      s j = sc ∧ frequency c (k j) ∈ Body.hardBand m := by
  by_cases hj : j ∈ hardIndices (c := c) edge k s
  · have hs := (Finset.mem_filter.mp hj).2.1
    have hi := h.2 j
    rw [ite_eq_left hj] at hi
    exact ⟨fun _ => ⟨hs, hi⟩, fun _ => hj⟩
  · have hi := h.2 j
    rw [ite_eq_right hj] at hi
    exact ⟨fun hmem => (hj hmem).elim, fun hr => (not_lt_of_ge hi.2 hr.2.1).elim⟩

theorem groupEnergy {edge m : ℝ} {n : ℕ} {k : Shell n} {s : Spins n}
    (h : accepts (c := c) edge m k s) :
    (∑ j, if s j = sc ∧ frequency c (k j) ∈ Body.hardBand m then frequency c (k j) else 0) =
      BareCut.fixed c edge n k s := by
  unfold BareCut.fixed sectorCharge
  apply Finset.sum_congr rfl
  intro j _
  simp [← readsExactGroup h j, hardIndices]

def selected (i l : Bool) (R : ℝ) (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ s,
    x.F.wave n (ordinary x v) k s =
      if accepts (c := c) B.prices.edge (hardMean B i l R) k s
      then x.F.wave n (ordinary x (state B i l R)) k s else 0

def rejected (i l : Bool) (R : ℝ) : ℝ≥0∞ :=
  BareCut.chance x (state B i l R)
    (fun _ k s => ¬ accepts (c := c) B.prices.edge (hardMean B i l R) k s)

def read (i l : Bool) (R : ℝ) (v : x.H.E) (g : ℝ → ℝ) (j : Fin 4) :=
  ReferenceShell.radialTest x v (hardMean B i l R) g j

def rowWeights : Fin 4 → ℝ := ![1/2, 1/2, 0, 1]

def weakRows (b : Radius) (v : Bool → Bool → ℝ → x.H.E) : Prop :=
  ∀ i l, ∀ g : ℝ → ℝ, Continuous g → (∃ C, ∀ r, |g r| ≤ C) → ∀ j : Fin 4,
    (∀ᶠ R in atTop, Integrable (read B i l R (v i l R) g j)) ∧
    Tendsto (fun R => (∫ r, read B i l R (v i l R) g j r) / hardMean B i l R) atTop
      (𝓝 (rowWeights j * g b.b))

def collarTail (b : Radius) (i l : Bool) (R η : ℝ) (v : x.H.E) (j : Fin 4) :=
  (∫ r : Space3 in {r | η ≤ |‖r‖ / hardMean B i l R - b.b|},
     |ReferenceShell.radialRow x v (hardMean B i l R) r j|) / hardMean B i l R

def farRadius (κ R : ℝ) := κ * R^(3/2:ℝ)

/-- The first radial moment at the outer match. The truncation matters for
the signed momentum because bounded profiles alone do not test this moment. -/
def inwardMoment (i l : Bool) (R κ : ℝ) (v : x.H.E) :=
  let m := hardMean B i l R
  (∫ r : Space3 in Metric.closedBall 0 (farRadius κ R),
    ‖r‖ * ReferenceShell.radialRow x v m r 3) / m^2

/-- Fix the measured branch, the spatial inversion, and the outer radius
before the resolution profiles and before taking large sizes. The equations
use the inward hard source once, and the separately measured exterior
travelling and signed hold contributions. -/
structure Measurements (b : Radius) where
  packets : Bool → Bool → ℝ → x.H.E
  masses : ∃ a > (0:ℝ), ∃ C > a, ∀ᶠ R in atTop, ∀ i l,
    a*R ≤ hardMean B i l R ∧ hardMean B i l R ≤ C*R
  coefficients : ∀ᶠ R in atTop, ∀ i l, selected B i l R (packets i l R)
  rapidRejection : ∀ q > (0:ℝ), ∀ᶠ R in atTop, ∀ i l,
    rejected B i l R ≤ ENNReal.ofReal (R^(-q))
  rows : weakRows B b packets
  tight : ∀ i l, ∀ η > (0:ℝ), ∀ j,
    Tendsto (fun R => collarTail B b i l R η (packets i l R) j) atTop (𝓝 0)
  scale : ℝ
  positiveScale : 0 < scale
  momentum : ∀ i l, Tendsto (fun R => inwardMoment B i l R scale (packets i l R)) atTop (𝓝 b.b)
  geometry : Bool → ℝ → OpticalGeometry.Geometry
  source : Bool → ℝ → Plane → OpticalGeometry.Rows
  bound : ℝ
  positiveBound : 0 < bound
  constraints : ∀ i, ∀ᶠ R in atTop,
    OpticalGeometry.Constrained f (QG.Canonical.BH.pulse B.pair w i R) R 1 (farRadius scale R)
      bound (geometry i R) (source i R) ∧ ∀ l, BareCut.date l R ∈ OpticalGeometry.dates R 1
  outerConformal : ∀ i l, Tendsto
    (fun R => (geometry i R).ψ (BareCut.date l R, farRadius scale R)) atTop (𝓝 1)
  outerSubtraction : ∀ i l, Tendsto (fun R =>
    ((geometry i R).conformalMass (BareCut.date l R, farRadius scale R) -
      (OpticalGeometry.endMass (QG.Canonical.BH.pulse B.pair w i R) - distant B i l R)) /
      hardMean B i l R) atTop (𝓝 0)
  chargeSum : ∀ i l, Tendsto (fun R =>
    (OpticalGeometry.endMass (QG.Canonical.BH.pulse B.pair w i R) -
      (hardMean B i l R + travellingMean B i l R)) / hardMean B i l R) atTop (𝓝 0)
  smallHold : ∀ i l, Tendsto (fun R => held B i l R / hardMean B i l R) atTop (𝓝 0)

def Calibration (b : Radius) := Nonempty (Measurements B b)

theorem Measurements.outerMass {b : Radius} (H : Measurements B b) (i l : Bool) :
    Tendsto (fun R => ((H.geometry i R).conformalMass (BareCut.date l R, farRadius H.scale R) -
      hardMean B i l R) / hardMean B i l R) atTop (𝓝 0) := by
  have ht := ((H.outerSubtraction i l).add (H.chargeSum i l)).sub (H.smallHold i l)
  simp only [add_zero, sub_zero] at ht
  convert ht using 1
  ext R
  unfold distant
  simp only [← add_div, ← sub_div]
  congr 1
  ring

theorem Measurements.fixedResolution {b : Radius} (H : Measurements B b) (i l : Bool)
    (η r : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (hbound : ∃ C, ∀ u, |g u| ≤ C) (j : Fin 4) :
    let profile := fun u => g ((u-r)/η)
    (∀ᶠ R in atTop, Integrable (read B i l R (H.packets i l R) profile j)) ∧
    Tendsto (fun R => (∫ y, read B i l R (H.packets i l R) profile j y) / hardMean B i l R)
      atTop (𝓝 (rowWeights j * g ((b.b-r)/η))) := by
  obtain ⟨C, hC⟩ := hbound
  exact H.rows i l _ (hg.comp ((continuous_id.sub continuous_const).div_const η))
    ⟨C, fun u => hC ((u-r)/η)⟩ j

/-- Exterior slopes in area radius divided by the measured hard mass.
At the marginal sphere the vacuum constraint gives the positive square root. -/
def exteriorSlopes (b area : ℝ) : ℝ × ℝ :=
  (Real.sqrt (1 - 2/area + b^2/area^4), -b/area^2)

def normalizedExpansions (b area : ℝ) : ℝ × ℝ :=
  let slopes := exteriorSlopes b area
  (2*(slopes.2 + slopes.1)/area, 2*(slopes.2 - slopes.1)/area)

theorem sphereSlopes (b : Radius) : exteriorSlopes b.b 2 = (b.b/4, -b.b/4) := by
  have hb : 0 ≤ b.b := by linarith [b.shot.1.1.1]
  have hrad : 1 - 2/(2:ℝ) + b.b^2/(2:ℝ)^4 = (b.b/4)^2 := by ring
  unfold exteriorSlopes
  rw [hrad, Real.sqrt_sq (by positivity : 0 ≤ b.b/4)]
  norm_num

theorem exteriorMarginalArea (b : Radius) {area : ℝ} (ha : 0 < area)
    (h : (exteriorSlopes b.b area).1 + (exteriorSlopes b.b area).2 = 0) : area = 2 := by
  have hb : 0 < b.b := by linarith [b.shot.1.1.1]
  have hroot : Real.sqrt (1 - 2/area + b.b^2/area^4) = b.b / area^2 := by
    apply sub_eq_zero.mp
    simpa only [exteriorSlopes, neg_div, ← sub_eq_add_neg] using h
  have hrad : 0 ≤ 1 - 2/area + b.b^2/area^4 :=
    (Real.sqrt_pos.mp (hroot.symm ▸ div_pos hb (sq_pos_of_pos ha))).le
  have hsq := Real.sq_sqrt hrad
  rw [hroot, div_pow, ← pow_mul] at hsq
  norm_num at hsq
  have he : (2:ℝ) / area = 1 := by linarith
  simpa using ((div_eq_iff (ne_of_gt ha)).mp he).symm

theorem sphereExpansions (b : Radius) : normalizedExpansions b.b 2 = (0, -b.b/2) := by
  rw [normalizedExpansions, sphereSlopes b]
  ext <;> simp <;> ring

end QG.Canonical.BareSource
