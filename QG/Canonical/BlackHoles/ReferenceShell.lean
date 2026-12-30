import QG.ScalarModel.BlackHoles.Cells
import QG.ScalarModel.BlackHoles.PrivateWrite
import QG.ScalarModel.BlackHoles.Recoil

/-! Volume V · The isolated infalling reference is the eight-scalar packet before insertion
into the assigned true energy window. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace Topology ComplexConjugate

namespace QG.Canonical.ReferenceShell

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Body

variable {c : Constants}

def coefficient (c : Constants) (b : Radius) (g : Shell 8 → ℝ) (k : Shell 8) : ℂ :=
  cis (b.b * energy c k ^ 2 / 2) * g k

/-- The same momentum packet, Fourier transformed in all eight legs.
The position coordinates are in Planck lengths. -/
def position (c : Constants) (b : Radius) (g : Shell 8 → ℝ) (y : Shell 8) : ℂ :=
  (((c.length/(2*Real.pi))^12 : ℝ) : ℂ) *
    ∫ k : Shell 8, cis (c.length * ∑ j, ⟪k j,y j⟫_ℝ) * coefficient c b g k

structure Packet (x : Realized c) (b : Radius) (z : Narrow) (m C : ℝ)
    (v : x.H.E) (g : Shell 8 → ℝ) : Prop where
  positive : 0 < m
  unit : ‖ordinary x v‖ = 1
  scalarSinglet : singlet x v
  eight : ∀ n, n ≠ 8 → x.F.wave n (ordinary x v) =ᵐ[volume] 0
  smooth : ∀ n : ℕ, ContDiff ℝ n g
  bounded : HasCompactSupport g
  symmetric : ∀ k (p : Equiv.Perm (Fin 8)), g (k ∘ p) = g k
  support : ∀ k ∈ tsupport g,
    (∀ j, frequency c (k j)/m ∈ Set.Icc (1/25+1/C) (1/3-1/C)) ∧
      |energy c k-m| + ‖momentum c k‖ ≤ C*m^(-1+z.τ)
  normalized : (∫ k, (g k)^2) = 1
  energyMean : (∫ k, energy c k * (g k)^2) = m
  actual : ∀ᵐ k ∂volume, ∀ i, x.F.wave 8 (ordinary x v) k i =
    if ∀ j, i j = sc then coefficient c b g k else 0

variable {x : Realized c} {b : Radius} {z : Narrow} {m C : ℝ}
variable {v : x.H.E} {g : Shell 8 → ℝ}

theorem Packet.hardShape (P : Packet x b z m C v g) : hardShape x b z m C v :=
  ⟨P.unit, P.scalarSinglet, P.eight, g, P.smooth, P.support, P.actual⟩

theorem Packet.physicalNorm (P : Packet x b z m C v g) : ‖v‖ = 1 := by
  simpa only [ordinary, LinearIsometryEquiv.norm_map] using P.unit

def collarTail (c : Constants) (b : Radius) (m η : ℝ) (g : Shell 8 → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in {y : Shell 8 | ∃ j, η ≤ |‖y j‖/m-b.b|},
    ENNReal.ofReal (‖position c b g y‖^2)

theorem legTail_le (j : Fin 8) (η : ℝ) :
    (∫⁻ y in {y : Shell 8 | η ≤ |‖y j‖/m-b.b|},
      ENNReal.ofReal (‖position c b g y‖^2)) ≤ collarTail c b m η g :=
  lintegral_mono_set (fun _ hy => ⟨j, hy⟩)

theorem collarInside (b : Radius) : ∃ η > (0 : ℝ), b.b + η < dagger b.b := by
  have hb := b.shot.1.1.2
  have hd := b.limit.1
  refine ⟨(dagger b.b - b.b)/2, ?_, ?_⟩ <;> linarith

def Localized (c : Constants) (b : Radius) (g : ℝ → Shell 8 → ℝ) : Prop :=
  (∀ᶠ m in atTop, (∫ y, ‖position c b (g m) y‖^2) = 1) ∧
  ∀ η q : ℝ, 0 < η → 0 < q → ∀ᶠ m in atTop,
    collarTail c b m η (g m) ≤ ENNReal.ofReal (m^(-q))

theorem Localized.outsideBall {g : ℝ → Shell 8 → ℝ} (P : Localized c b g)
    (q : ℝ) (hq : 0 < q) :
    ∀ᶠ m in atTop, ∀ j : Fin 8,
      (∫⁻ y in {y : Shell 8 | dagger b.b*m ≤ ‖y j‖},
        ENNReal.ofReal (‖position c b (g m) y‖^2)) ≤ ENNReal.ofReal (m^(-q)) := by
  obtain ⟨η, hη, margin⟩ := collarInside b
  filter_upwards [P.2 η q hη hq, eventually_gt_atTop (0 : ℝ)] with m ht hm j
  refine le_trans (lintegral_mono_set ?_) ((legTail_le (j := j) η).trans ht)
  intro y hy
  have h := (le_div_iff₀ hm).mpr hy
  exact (show η ≤ ‖y j‖ / m - b.b by linarith).trans (le_abs_self _)

/-- The sealed six-phase reading prices the total gradient in row one.
Subtract its separately measured transverse part to read the radial square. -/
def radialRow (x : Realized c) (v : x.H.E) (m : ℝ) (r : Space3) (j : Fin 4) : ℝ :=
  let row := ScalarModel.BH.IdleLaw.shellRow x (ordinary x v) m r
  if j = 1 then row 1 - row 2 else row j

def radialTest (x : Realized c) (v : x.H.E) (m : ℝ) (f : ℝ → ℝ) (j : Fin 4) :
    Space3 → ℝ :=
  fun r => f (‖r‖/m) * radialRow x v m r j

def Radial (x : Realized c) (b : Radius) (v : ℝ → x.H.E) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ B, ∀ r, |f r| ≤ B) → ∀ j : Fin 4,
    (∀ᶠ m in atTop, Integrable (radialTest x (v m) m f j)) ∧
    Tendsto (fun m => (∫ r, radialTest x (v m) m f j r)/m) atTop
      (𝓝 (![1/2, 1/2, 0, 1] j * f b.b))

def VacuumOutside (x : Realized c) (b : Radius) (v : ℝ → x.H.E) : Prop :=
  Tendsto (fun m => halfDist (outside x (dagger b.b*m)) (v m) x.o) atTop (𝓝 0)

/-- Select the family once for the specified exterior. All asymptotic
tests use the same vectors and the Fourier transforms of their own
ordinary eight-particle coefficients. -/
def Witness (x : Realized c) (b : Radius) (z : Narrow) (v : ℝ → x.H.E)
    (C : ℝ) (g : ℝ → Shell 8 → ℝ) : Prop :=
  (∀ᶠ m in atTop, Packet x b z m C (v m) (g m)) ∧
    Localized c b g ∧ Radial x b v ∧ VacuumOutside x b v

def Family (x : Realized c) (b : Radius) (z : Narrow) (v : ℝ → x.H.E) : Prop :=
  ∃ C > (0 : ℝ), ∃ g : ℝ → Shell 8 → ℝ, Witness x b z v C g

/-- The uniform derivative estimate of the book's four-pair construction
is an additional bound on the unphased amplitudes supplied for this family. -/
def BookDerivative (c : Constants) (z : Narrow) (g : ℝ → Shell 8 → ℝ) : Prop :=
  ∀ j : ℕ, ∃ B > (0 : ℝ), ∀ᶠ m in atTop,
    let a := fun k : Shell 8 => g m (c.length⁻¹ • k)
    eLpNorm (fun k => iteratedFDeriv ℝ j a k) 2 volume ≤
      ENNReal.ofReal (B*m^((1-z.τ)*j)) * eLpNorm a 2 volume

def BookFamily (x : Realized c) (b : Radius) (z : Narrow) (v : ℝ → x.H.E) : Prop :=
  ∃ C > (0 : ℝ), ∃ g : ℝ → Shell 8 → ℝ, Witness x b z v C g ∧ BookDerivative c z g

theorem BookFamily.family {v : ℝ → x.H.E} (P : BookFamily x b z v) : Family x b z v := by
  obtain ⟨C, hC, g, tests, _⟩ := P
  exact ⟨C, hC, g, tests⟩

theorem Family.exteriorVacuum {v : ℝ → x.H.E} (P : Family x b z v) : VacuumOutside x b v := by
  obtain ⟨_, _, _, _, _, _, vac⟩ := P
  exact vac

theorem Family.hardShape {v : ℝ → x.H.E} (P : Family x b z v) :
    ∃ C > (0 : ℝ), ∀ᶠ m in atTop, hardShape x b z m C (v m) := by
  obtain ⟨C, hC, _, packets, _, _, _⟩ := P
  exact ⟨C, hC, packets.mono fun _ h => h.hardShape⟩

end QG.Canonical.ReferenceShell
