import QG.ScalarModel.BlackHoles.Cover

/-! Volume IV · Aperture design at the measured mass before dyadic averaging, with
block-specific opening times. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Canonical.Aperture

open ScalarModel ScalarModel.BH ScalarModel.Null

def massRange (j : ℕ) := Set.Icc (0.45*r j) (2.1*r j)

def supportWindow (c : ℝ) := Set.Icc (2*(growth c)^6)⁻¹ (2*(growth c)^6)

def enlargedPlateau (c : ℝ) := Set.Icc (((5/4:ℝ)*(growth c)^6)⁻¹) ((5/4:ℝ)*(growth c)^6)

def promptBand (l : Tag) := Set.Icc (growth (total l))⁻¹ (growth (total l))

def error (d : Taper) : ℝ :=
  sSup ((fun ρ => |accepted d ρ - statRate d / ρ^2|) '' Set.Icc (0.97:ℝ) 1.01)

def finiteRate (F : Barrier) (L : Finset Multiplet) : ℝ :=
  ∑ i ∈ L, (multiplicity i : ℝ) *
    ∫ k in Set.Ioi (0:ℝ), k * Γ F i.1 i.2 k * thermal k / (2*Real.pi)

/-- Fixed angular stage. Remove the spatial taper before passing to the
next angular list. -/
def Untapering (F : Barrier) (L : Finset Multiplet) : Prop :=
  ∃ d : ℕ → Taper, (∀ n, (d n).list = L) ∧
    Tendsto (fun n => (d n).D) atTop atTop ∧
    Tendsto (fun n => statRate (d n)) atTop (𝓝 (finiteRate F L))

/-- On each interval the old multiplets remain fixed while the radial taper
recedes. The added multiplets enter only after the taper is ready for both lists. -/
structure Stages (F : Barrier) (design : ℝ → Taper) where
  lists : ℕ → Finset Multiplet
  nested : Monotone lists
  start : ℕ → ℝ
  join : ℕ → ℝ
  ordered : ∀ n, 0 < start n ∧ start n < join n ∧ join n < start (n+1)
  ends : Tendsto start atTop atTop
  ready : ℕ → ℝ
  tolerance : ℕ → ℝ
  accuracy : Tendsto tolerance atTop (𝓝 0)
  fixedList : ∀ n, Untapering F (lists n)
  adequate : ∀ n, ∀ d : Taper, d.list ∈ ({lists n, lists (n+1)} : Set (Finset Multiplet)) →
    ready n ≤ d.D → |statRate d - finiteRate F d.list| ≤ tolerance n
  radius : ∀ n, ready n ≤ (design (join n)).D ∧
    ∀ m ∈ ({n,n+1} : Set ℕ),
      (∑ i ∈ lists m, (multiplicity i : ℝ)) ≤ (design (join n)).D
  before : ∀ n, ∀ c ∈ Set.Ico (start n) (join n), (design c).list = lists n
  after : ∀ n, ∀ c ∈ Set.Ico (join n) (start (n+1)),
    (design c).list = lists (n+1) ∧ ∀ i ∈ lists n, (design c).angle i = Real.pi/2
  introduce : ∀ n, ∀ i ∈ lists (n+1) \ lists n,
    step (fun x => (2/Real.pi)*(design (Real.exp x)).angle i)
      (Real.log (join n)) (Real.log (start (n+1)))

/-- The two switches in the static pressure correction. The inner blend
is constant near both join radii. The outer multiplier is one through
the taper radius and vanishes before twice that radius. -/
structure PressureSteps where
  inner : ℝ → ℝ
  outer : ℝ → ℝ
  innerMargins : ∃ a b, 3 < a ∧ b < 5 ∧ step inner a b
  outerMargin : ∃ b, b < 2 ∧ step outer 1 b

def PressureSteps.matches (P : PressureSteps) {d : Taper} (S : Static d) : Prop :=
  ∀ x > (2:ℝ),
    let h := (1-P.inner x) • (S.referenceH x-S.radial .hartle x).1 +
      P.inner x • (S.referenceB x-S.radial .ground x).1
    (S.Z x).1 = (1-P.outer (x/d.D)) • h

theorem PressureSteps.matches_transport (P : PressureSteps) {d d' : Taper}
    (h : d = d') (S : Static d) : P.matches (h ▸ S) ↔ P.matches S := by
  subst d'
  rfl

structure Family (F : Barrier) where
  design : ℝ → Taper
  static : ∀ c, Static (design c)
  pressureSteps : PressureSteps
  pressureStepsMatch : ∀ c > (0:ℝ), pressureSteps.matches (static c)
  profile : ℝ → ℝ
  cutoff : step (fun y => 1-profile y) (1/2) (3/4)
  fixedProfile : ∀ c > (0:ℝ), ∀ x > (0:ℝ), (design c).ζ (1-2/x) = profile (x/(design c).D)
  reference : Exhaustion F
  referenceMatch : ∀ j, ∃ h : design (r j) = reference.design j,
    h ▸ static (r j) = reference.static j
  edge : Bool → ℝ → ℝ
  flatEdge : ∀ b, step (edge b) (1/2) (4/5)
  frequency : ∀ c > (0:ℝ), ∀ k,
    let w := (growth c)^6
    let a := Real.pi/2 * edge false (w*|k|) * edge true (w/|k|)
    (design c).σ k = Real.sin a ∧ (design c).cosPort k = Real.cos a
  smooth : ∀ n : ℕ,
    ContDiff ℝ n (fun x => (design (Real.exp x)).D) ∧
    ContDiff ℝ n (fun p : Plane => (design (Real.exp p.1)).ζ p.2) ∧
    ContDiff ℝ n (fun p : Plane => (design (Real.exp p.1)).σ p.2) ∧
    ContDiff ℝ n (fun p : Plane => (design (Real.exp p.1)).cosPort p.2) ∧
    ∀ i, ContDiff ℝ n (fun x => (design (Real.exp x)).angle i)
  exhaustion : Tendsto (fun c => (design c).D) atTop atTop ∧
    ∀ i : Multiplet, validMode i.1 i.2 → ∀ᶠ c in atTop,
      i ∈ (design c).list ∧ (design c).angle i = Real.pi/2
  taper : MonotoneOn (fun c => (design c).D) (Set.Ioi (0:ℝ))
  stages : Stages F design
  removeTaper : Tendsto (fun c => statRate (design c) - finiteRate F (design c).list)
    atTop (𝓝 0)
  rate : ∃ u > (0:ℝ), ∀ᶠ c in atTop,
    let d := design c
    statRate d ∈ Set.Ioo u 0.0001 ∧ discrepancy d (0.0001*statRate d)
  accuracy : Tendsto (fun c => statRate (design c)) atTop (𝓝 (alpha F)) ∧
    ∀ ε > (0:ℝ), ∀ᶠ c in atTop, discrepancy (design c) ε

theorem Family.referencePressureSteps {F : Barrier} (E : Family F) (j : ℕ) :
    E.pressureSteps.matches (E.reference.static j) := by
  obtain ⟨hd, hs⟩ := E.referenceMatch j
  have hj : 0 < r j := by unfold r; positivity
  rw [← hs, E.pressureSteps.matches_transport hd]
  exact E.pressureStepsMatch _ hj

/-- The shared late calibration uses the restriction of this family
to the original dyadic reference. -/
instance {F : Barrier} : Coe (Family F) (Exhaustion F) := ⟨Family.reference⟩

def Family.Margins {F : Barrier} (E : Family F) (s : Schedule) : Prop :=
  ∀ j ≥ s.floor, ∀ c ∈ massRange j,
    let d := E.design c
    (∀ k, 0 ≤ d.σ k ∧ 0 ≤ d.cosPort k) ∧
    (∀ k ∈ plateau (r j) 6, d.σ k = 1) ∧
    (∀ k ∈ enlargedPlateau c, d.σ k = 1) ∧
    tsupport d.σ ∩ Set.Ioi (0:ℝ) ⊆ supportWindow c ∧
    spin monopole ∈ d.list ∧ ∀ i ∈ d.list, (i.2 : ℝ) < Real.sqrt (Real.log (r j))

/-- The aperture uses `Mh`, the count covering uses `Rh`, and the
exterior chart uses `rh`. All three tests therefore rescale the same
positive physical frequency before comparing their bounds. -/
def chartBand (l : Tag) (k : ℝ) : Prop := r l.1 * (k/M l) ∈ plateau (r l.1) 16

def Covered {F : Barrier} (E : Family F) (R : ℝ) (A : Cover R) (l : Tag) : Prop :=
  ∀ m : ModeIndex, spin m ∈ (E.design (total l)).list →
    m ∈ A.indices ∧ (∀ k ∈ tsupport (amplitudeOpen (E.design (total l)) (spin m)),
      0 < k → R*(k/M l) ∈ plateau R 12) ∧
    ∀ k ∈ tsupport (A.ζ m), chartBand l (M l*(k/R))

/-- The supremum includes the interpolating masses in every contributing
dyadic block. The diffraction rates are evaluated on the common design. -/
def Family.errorOn {F : Barrier} (E : Family F) (R : ℝ) : ℝ :=
  sSup ((fun c => error (E.design c)) '' {c | ∃ j, active R j ∧ c ∈ massRange j})

def missing (d : Taper) (ρ : ℝ) := spectralSum d fun i k =>
  k*(1-amplitudeOpen d i k^2)*capped d i (ρ*k)

def GapBounds (R δ ε lower upper B : ℝ) : Prop :=
  lower * R^(-2:ℤ) * (growth R)^(-18:ℤ) ≤ B ∧
  B ≤ upper * R^(-2:ℤ) * (δ + R^(-2+ε))

theorem GapBounds.positive {R δ ε lower upper B : ℝ} (h : GapBounds R δ ε lower upper B)
    (hR : 0 < R) (hlower : 0 < lower) (hW : 0 < growth R) : 0 < B :=
  (mul_pos (mul_pos hlower (zpow_pos hR _)) (zpow_pos hW _)).trans_le h.1

theorem growth_pos {R : ℝ} (hR : 0 ≤ R) : 0 < growth R := by
  have hlog : 1 < Real.log (Real.exp (Real.exp 1)+R) := calc
    1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    _ = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
    _ ≤ Real.log (Real.exp (Real.exp 1)+R) :=
      Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hR)
  exact add_pos (by norm_num) (Real.log_pos hlog)

structure Travel {F : Barrier} (E : Family F) (s : Schedule) where
  density : ℝ → ℝ → ℝ
  evolution : ∀ j ≥ s.floor, ∀ c ∈ massRange j, density c 0 = 1 ∧
    ∀ y ∈ Set.Icc (0:ℝ) 200, HasDerivAt (density c)
      (-accepted (E.design c) (density c y)) y

variable {F : Barrier} {E : Family F} {s : Schedule}

def Travel.weightedRate (b : Travel E s) (c y : ℝ) :=
  ∑' j, s.χ j c ^ 2 * accepted (E.design c) (b.density c y)

theorem Travel.weightedRate_eq (b : Travel E s) {c : ℝ} (y : ℝ) (hc : 0 ≤ c)
    (hfloor : 2*r s.floor ≤ c) : b.weightedRate c y = accepted (E.design c) (b.density c y) := by
  have hz := s.inactive.2.2.2.1 c hfloor
  have hs := s.inactive.2.2.2.2 c hc
  rw [hz, zero_pow (by decide : 2 ≠ 0), sub_zero] at hs
  simpa only [Travel.weightedRate, one_mul] using
    (hs.mul_right (accepted (E.design c) (b.density c y))).tsum_eq

def lightSource (b : Travel E s) (e z q : ℝ) :=
  let m := e*(1-z)
  let kernel := smooth (Real.sqrt m)
  e*z/m*kernel q + (∫ v in (0:ℝ)..200*m^2, kernel (q-v) * b.weightedRate e (v/m^2))/m^2

def opticalShift (b : Travel E s) (e z v p : ℝ) :=
  let m := e*(1-z)
  let b₀ := e^(5/2:ℝ)/m
  2*e/m*Real.log (p/b₀) + ∫ q, (ahead p (v-q)-ahead b₀ (v-q))*lightSource b e z q

def path (b : Travel E s) (l : Tag) (U v : ℝ) :=
  opticalShift b (total l) (prompt l) v (U-v)

def lossRate (b : Travel E s) (l : Tag) (U v : ℝ) := -deriv (path b l U) v

structure Optics (b : Travel E s) (l : Tag) where
  shut : ℝ → ℝ
  stage : ℝ → ℝ
  η : ℝ → ℝ
  smooth : (∀ n : ℕ, ContDiff ℝ n shut ∧ ContDiff ℝ n stage) ∧ step η 1 2
  window : tsupport shut ⊆ Set.Icc (K l/8) ((M l)^(5/2:ℝ)) ∧
    tsupport stage ⊆ Set.Icc (K l/4) ((M l)^(5/2:ℝ)/2) ∧
    (∀ p ∈ Set.Icc (K l/4) ((M l)^(5/2:ℝ)/2), shut p = 1) ∧
    ∀ p ∈ Set.Icc (K l/2) ((M l)^(5/2:ℝ)/3), stage p = 1
  slope : ∀ U v, stage (U-v) ≠ 0 → 1/(U-v) ≤ lossRate b l U v

variable {b : Travel E s} {l : Tag}

def Optics.coordinate (y : Optics b l) (U v : ℝ) :=
  v - y.shut (U-v)*y.η (U/(M l)^(3/2:ℝ))^2 * path b l U v

def optics (y : Optics b l) (U : ℝ) (g : Wave) (v : ℝ) :=
  let A := y.stage (U-v)*Real.arctan (y.η (U/(M l)^(3/2:ℝ))*Real.sqrt (lossRate b l U v))
  let a := Real.sqrt (deriv (y.coordinate U) v) • g (y.coordinate U v)
  (Real.cos A • a,Real.sin A • a)

def lossless (y : Optics b l) :=
  ∀ U ∈ Set.Icc (0:ℝ) (last l+2), (∀ v, 0 < deriv (y.coordinate U) v) ∧
    ∀ g : Wave, MemLp g 2 volume →
      (∫ v, ‖(optics y U g v).1‖^2 + ‖(optics y U g v).2‖^2) = ∫ v, ‖g v‖^2

end QG.Canonical.Aperture
