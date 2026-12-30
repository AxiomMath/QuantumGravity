import QG.ScalarModel.BlackHoles.Interior

/-! Volume V · Translation coordinates of the actual contraction. Old and fresh radiation
are combined before the recoil transform. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

variable {s : Setting} (P : Opening B s)
def angularFrame (x : Realized c) (g : Mat3) (U : Unitary x.H x.H) :=
  ∃ A : Lorentz, A.L (1,0) = (1,0) ∧
    (∀ v i, (A.L (0,v)).2 i = g.mulVec v i) ∧ U = x.F.boost A

def carrierP {n : ℕ} (c : Constants) (R : ℝ) (k : Shell n) (j : Spins n) :=
  c.length • ∑ i ∈ clockParticles c R k j, k i
def carrierE {n : ℕ} (c : Constants) (R : ℝ) (k : Shell n) (j : Spins n) :=
  ∑ i ∈ clockParticles c R k j, frequency c (k i)

def residentCut (_P : Opening B s) (v : x.H.E) :=
  ∀ n, ∀ᵐ k ∂volume, x.F.wave n v k ≠ 0 →
    (n:ℝ) ≤ r s.1^(17/8:ℝ) ∧ |Body.energy c k-stopped B s| ≤ r s.1^(1/4:ℝ)

structure Feed (p : Body.Calibration b) (P : Opening B s) where
  bodies : Bodies p P
  E : Exit P
  old : Four → Fin P.orient → Op x.H
  frozen : ∀ q j v, residentCut P (old q j v)
  switch : ∀ v, Integrable (fun q => ∑ j, ‖old q j v‖^2) ∧
    (∫ q, ∑ j, ‖old q j v‖^2) ≤ ‖v‖^2
  rotate : Mat3 → Unitary x.H x.H
  physical : ∀ g, spinFrame g → angularFrame x g (rotate g)
  pack : Slot → Op x.H
  permitted : Slot → Op x.H
  level : ∀ z, Body.project (permitted z) ∧ ‖pack z‖ ≤ 1 ∧
    ∀ v, joinBody P bodies z (permitted z v) (pack z v)
  emptyShape : Option ℕ → Shape41 → ℂ
  unit : ∀ a, (∫ y, ‖emptyShape a y‖^2) = 1 ∧
    ∀ j : ℕ, ContDiff ℝ j (emptyShape a)

variable {P} (G : Feed p P)
def seed (g h : Mat3) (j : Fin P.orient) :=
  ∑ l, (oriented P.frame g h (ket j) l) • P.walk.body P.initial l x.o

def travelling (v : x.H.E) (g h : Mat3) (z : Slot) (q : Four) :=
  let u := q.1
  let b := u - opens s
  ∑ j, let old := x.F.free (c.length*u) (G.old q j v)
       let new := G.rotate g (moving P G.E z b (seed (P := P) g h j))
       P.join.mix b (P.join.joint.pair old new)

def fieldContinued (v : x.H.E) (g h : Mat3) (z : Slot) (q : Four) :=
  P.radial q.1 • restore x 0 q.2 (G.pack z (travelling G v g h z q))

def clockRadial (z : Slot) (f : Wave) (ζ : ℝ) (y : Shape41) :=
  let Q := fun w : Wave => ∑ j, waveGram (P.packed.key j) w • P.packed.key j
  match z with
  | .resident _ _ _ => clockShape P.packed (Q f) ζ y
  | .departed _ a => clockLeave P.d a ζ * Q f ζ * G.emptyShape a y

def waveCoefficient (v w : x.H.E) (g h : Mat3) (z : Slot) (k : Space3) : Wave :=
  fun η => if ‖k‖ ≤ r s.1^(3/4:ℝ) then
    ⟪w, recoilFourier (H := x.H) (fieldContinued G v g h z) η k⟫_ℂ else 0

/-- Half-density coordinates on the clock polygons. The norm test
fixes their measure and the physical total frequency and momentum. -/
structure PolygonRead (P : Opening B s) where
  view : Slot → Mat3 → Mat3 → Space3 → ℝ → Shape41 → Op x.H
  focus : Op x.H
  projection : Body.project focus
  resolve : ∀ v, focus v = v → ∀ S : Set Four, MeasurableSet S →
    HasSum (fun n => ∫ k : Shell n, ∑ j : Spins n,
      if (carrierE c (r s.1) k j,carrierP c (r s.1) k j) ∈ S
      then ‖x.F.wave n v k j‖^2 else 0)
    (∑' z, ∫ g, ∫ h, ∫ k, ∫ ζ, ∫ y,
       if (ζ,k) ∈ S then ‖view z g h k ζ y v‖^2 else 0
       ∂volume ∂volume ∂volume ∂P.frame.μ ∂P.frame.μ)

def places (J : PolygonRead P) (v y : x.H.E) :=
  J.focus y = y ∧ ∀ z w, ∀ᵐ g ∂P.frame.μ, ∀ᵐ h ∂P.frame.μ, ∀ᵐ k ∂volume,
    ∀ᵐ ζ ∂volume, ∀ᵐ a ∂volume, ⟪w,J.view z g h k ζ a y⟫_ℂ =
      clockRadial G z (waveCoefficient G v w g h z k) ζ a

structure Link (D : Placement Y T) (L : Chart D) where
  source : ∀ s : Live B, Feed p (T.atKey s)
  image : ∀ s : Live B, PolygonRead (T.atKey s)
  separate : Pairwise fun s t => (image s).focus * (image t).focus = 0
  action : ∀ j v, L.positive j v = v →
    ∃ y : Live B → x.H.E,
      HasSum y (D.A j v) ∧ ∀ s,
        let u := (D.sigma j).P ({s.val} ×ˢ Set.univ) v
        places (source s) (image s) u (y s)

end IdleLaw

end BH
end QG.ScalarModel
