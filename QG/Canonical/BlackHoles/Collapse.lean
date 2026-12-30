import QG.ScalarModel.BlackHoles.LaunchPair
import QG.Canonical.Evolution
import QG.Canonical.BlackHoles.RegularFlow
import QG.Canonical.BlackHoles.LinearTrapping
import QG.Canonical.BlackHoles.AffineLaunch
import QG.Canonical.BlackHoles.FittedOrbit

/-! Volume IV · Branch and chart conditions on the incoming data for collapse. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Radial
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}

variable {P : ScalarModel.BH.Shape} {δ : ℝ} (g : Geometry P δ)

variable {g} (D : Surface g)

def represents (y : Amp) (a : Aux) : Prop :=
  let ψ := fun r : Space3 => conf D ‖r‖
  ScalarOnly y ∧ SmoothEnergy y ∧ Amplitude (toAmp units y) ∧
    (∀ r, a.1.1 r = ψ r ^ 4 - 1 ∧ position y sc r = φ g (D.vr ‖r‖) ∧
      velocity y sc r = ψ r ^ 6 * fderiv ℝ (φ g) (D.vr ‖r‖) (D.n ‖r‖)) ∧
    conformal y a ψ ∧ Energy.Stationary units y 0 a ∧ MemLp (ψ - 1) 6 volume

end BH

end Radial

section RegularCollapse
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {P : ScalarModel.BH.Shape} {δ : ℝ} {g : Geometry P δ}

def onBranch (y : Amp) (a : Aux) (j : ℕ) (d : ℝ) (B : ℕ → ℝ)
    (solve : Amp → Aux) : Prop :=
  solve y = a ∧ ∀ u, SmoothEnergy u → xNorm j (u-y) < d →
    Energy.Stationary units u 0 (solve u) ∧
    (∀ m (v : Fin m → Amp), (∀ i, SmoothEnergy (v i)) → ∀ r (k : ℕ),
      (∀ i : ℕ, ContDiffAt ℝ k (fun p : Fin m → ℝ =>
        ((auxFields (solve (u + ∑ i, p i • v i)))[i]?.getD (0 : Function3)) r) 0)) ∧
    ∀ v, SmoothEnergy v → xNorm j v ≤ 1 → ∀ k, 0 ≤ B k ∧
      constraintsNorm j (jetAux (fun h => solve (u+h • v)) k) ≤ ENNReal.ofReal (B k)

def inChart (y : Amp) (a : Aux) (j : ℕ) (d : ℝ) (B : ℕ → ℝ) : Prop :=
  ∃ solve, onBranch y a j d B solve

structure Continuation (g : Geometry P δ) (J : ℝ) where
  D : ℝ → Surface g
  endMark : ∀ t, (D t).τ = t
  launch : ℝ → ℝ
  crossing : ∀ s ≥ 3/2, (D (launch s)).s = s
  ordered : StrictAntiOn launch (Set.Ici (3/2))
  y : ℝ → Amp
  a : ℝ → Aux
  lift : ∀ t, represents (D t) (y t) (a t)
  solve : RegularFlow.Solver
  stationary : ∀ K, IsCompact K → ∀ j : ℕ, ∃ d > (0:ℝ), ∃ (B : ℕ → ℝ),
    ∀ t ∈ K, decay (y t) j (B 0) ∧ coercive (position (y t) sc) d ∧
      InverseBound (Energy.action units (y t) 0) (a t) (B 0) ∧
      (4 ≤ j → inChart (y t) (a t) j d B)
  flow : ℝ → ℝ → Amp → Amp
  tangent : ℝ → ℝ → Tangent
  moves : RegularFlow.Motion y a flow solve tangent
    (fun I d => ∃ B : ℕ → ℝ, ∀ s ∈ I, onBranch (y s) (a s) 6 d B (solve s))
  placed : ∀ t ≤ launch 4, 1/8 ≤ e₀ (y t) ∧
    4*J*normAmp (toAmp units (y t))^2 ≤ e₀ (y t)^2
  throat : Tendsto (fun t => e₀ (y t)) atTop atTop

structure Reference (P : ScalarModel.BH.Shape) (δ J C : ℝ) where
  g : Geometry P δ
  evolution : Continuation g J
  escape : Peeling g C

variable {J C : ℝ} (a : Reference P δ J C)

def launchData (A : ℝ) := a.evolution.y (a.evolution.launch A)
def initial (A : ℝ) := toAmp units (launchData a A)
def load (w : Field x) (R A : ℝ) := w.W (R • dilate (length c R) (initial a A))
def bare (w : Field x) (R A : ℝ) := load a w R A x.o
def atEnd (w : Field x) (R A τ : ℝ) :=
  x.wait (length c R*(τ-a.evolution.launch A)) (bare a w R A)

def conserved (w : Field x) (R A : ℝ) :=
  ∀ t, x.C.charge.law (x.wait t (bare a w R A)) = x.C.charge.law (bare a w R A)

end BH

end RegularCollapse

section Trapping
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {P : ScalarModel.BH.Shape} {δ : ℝ} {g : Geometry P δ}

variable {J C : ℝ} (a : Reference P δ J C)
def crossTime (A : ℝ) (late : Bool) := a.evolution.launch (if late then 3/2 else A)

def TrappingAt (w : Field x) (D : Set ScalarModel.BH.Shape) (δ J C : ℝ) (M : FitModel x J)
    (r : ∀ P ∈ D, Reference P δ J C) :=
  let Profile := {P // P ∈ D}
  let ref := fun p : Profile => r p.1 p.2
  let y := fun p t => (ref p).evolution.y t
  let run := fun R p A t => atEnd (ref p) w R A t
  let date := fun p A late => crossTime (ref p) A late
  let start := fun p => (ref p).evolution.launch
  let fitted := M.orbit y start
  ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 4 →
      (∀ p : Profile, ∀ A ∈ K, ∀ R > 0, conserved (ref p) w R A) ∧
      ∀ I : Set ℝ, IsCompact I →
        let marks : LinearTrapping.Marks Profile := fun p A t =>
          A ∈ K ∧ (t ∈ I ∨ ∃ late, t = date p A late)
        ∃ ecl,
          M.solves y start marks ∧ M.uniformError y start marks ecl ∧
          LinearTrapping.fittedError marks y fitted ecl ∧
          (∀ n (f : Fin n → Amp), (∀ i, Annular (f i)) →
            ∃ μ, LinearTrapping.onMarks w marks run y fitted ecl f μ) ∧
          LinearTrapping.variational w marks run
            (fun p A t => ((ref p).evolution.tangent ((ref p).evolution.launch A) t).inverse) ∧
          LinearTrapping.atCrossings w K marks run y fitted ecl date
            (fun p A late ρ => sphere ((ref p).evolution.D (date p A late)) ρ C late)
            (fun p A late ρ => let t := date p A late
              snapshot ((ref p).evolution.D t) (y p t) ((ref p).evolution.a t) ρ)
            (fun p => (ref p).evolution.solve)

def Trapping (w : Field x) (D : Set ScalarModel.BH.Shape) (δ J C : ℝ)
    (r : ∀ P ∈ D, Reference P δ J C) :=
  ∃ M : FitModel x J, TrappingAt w D δ J C M r

end BH

end Trapping

section Hawking
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}

structure Atlas (D : Set ScalarModel.BH.Shape) (J : ℝ) where
  C : ℝ
  d : ℝ
  small : 0 < C ∧ 0 < d ∧ C*d^3 < 1/2
  ref : ∀ δ ∈ Set.Ioo 0 d, ∀ P ∈ D, Reference P δ J C

variable {J C δ : ℝ} {P : ScalarModel.BH.Shape}

def noise (r : Reference P δ J C) (A : ℝ) :=
  let ρ := (r.evolution.D (r.evolution.launch A)).joinR
  Real.sinh (Real.log (A/ρ))^2

def finiteLaunch (F : Barrier) (r : Reference P δ J C) (A : ℝ) : Law :=
  fun j k => let z := r.escape.mf*k
             Γ F j.type j.degree z*(thermal z + noise r A*(1+2*thermal z))

def through (r : Reference P δ J C) (T τ : ℝ) :=
  ∃ ρ > (0:ℝ),
    let p := (r.evolution.D τ).vr ρ
    0 < p.1 ∧ p.2 = T ∧ r.escape.ray T p.1 = T

def FixedWidth (w : Field x) (F : Barrier) (H : Harmonics) (r : Reference P δ J C) :=
  x.J.symm x.o = x.F.o ∧
  ∀ A > 4,
    let start := r.evolution.launch A
    ∃ S : IncidentSqueeze x (r.evolution.D start),
      ∀ n (B : Bank n), (∀ i, B.channel i = monopole) →
        ∀ d : Windowed, ∀ D ≥ (1:ℝ), ∀ ε > (0:ℝ),
          ∀ᶠ W in atTop, ∀ᶠ T in atTop, W+1 < T-D ∧
            ∃ τ ρ, throughAt (r.evolution.D τ) r.escape.ray T ρ ∧
              let raw := fun i b => rawAxis (r.evolution.D τ) H d W (ρ+1)
                (B.channel i) (B.f i) b
              let returned := fun a i b => (r.evolution.tangent start (τ+a)).inverse (raw i b)
              ∃ order : ℝ → ℕ, Tendsto order atTop atTop ∧
                S.toRadialSqueezes.exhausts returned D order ∧
                ∀ᶠ R in atTop, ∃ M : OscFrame w (Fin n),
                  lateCalibrates B H (r.evolution.D τ) d ρ W R ε M ∧
                  lateRead B (r.evolution.D τ) M (hawkingLaw F r.escape.mf)
                    (S.toRadialSqueezes.prepare (length c R) (load r w R A) (order R)) start D R ε ∧
                  lateRead B (r.evolution.D τ) M (finiteLaunch F r A)
                    (bare r w R A) start D R ε

/-- Volume IV · Supplementary results with their own preparations and limit orders. -/
def InertialFixedWidth (w : Field x) (F : Barrier) (H : Harmonics) (r : Reference P δ J C) :=
  x.J.symm x.o = x.F.o ∧
  ∀ A > 4,
    let start := r.evolution.launch A
    ∃ S : CoreSqueeze x (r.evolution.D start),
      ∀ n (B : Bank n), (∀ i, B.channel i = monopole) →
        ∀ d : Windowed, ∀ D ≥ (1:ℝ), ∀ ε > (0:ℝ),
          ∀ᶠ W in atTop, ∀ᶠ T in atTop, W+1 < T-D ∧
            ∃ τ ρ, throughAt (r.evolution.D τ) r.escape.ray T ρ ∧
              let raw := fun i b => rawAxis (r.evolution.D τ) H d W (ρ+1)
                (B.channel i) (B.f i) b
              let returned := fun a i b => (r.evolution.tangent start (τ+a)).inverse (raw i b)
              ∃ order : ℝ → ℕ, Tendsto order atTop atTop ∧
                S.toRadialSqueezes.exhausts returned D order ∧
                ∀ᶠ R in atTop, ∃ M : OscFrame w (Fin n),
                  lateCalibrates B H (r.evolution.D τ) d ρ W R ε M ∧
                  lateRead B (r.evolution.D τ) M (hawkingLaw F r.escape.mf)
                    (S.toRadialSqueezes.prepare (length c R) (load r w R A) (order R)) start D R ε

def BareNoiseDecay (F : Barrier) (r : Reference P δ J C) :=
  ∀ I : Band, ∃ K > (0:ℝ), ∀ᶠ A in atTop, ∀ k ∈ I.range,
    |finiteLaunch F r A monopole k - hawkingLaw F r.escape.mf monopole k| ≤ K / A^2

def BareIncreasingDuration (w : Field x) (F : Barrier) (H : Harmonics) (r : Reference P δ J C) :=
  ∀ n (B : Bank n), (∀ i, B.channel i = monopole) → ∀ d : Windowed,
    ∃ K > (0:ℝ), ∀ᶠ T in atTop, 0 < T ∧
      ∃ τ ρ, throughAt (r.evolution.D τ) r.escape.ray T ρ ∧
        ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∃ M : OscFrame w (Fin n),
          lateCalibrates B H (r.evolution.D τ) d ρ (Real.sqrt T) R ε M ∧
          lateMoments B (r.evolution.D τ) M (hawkingLaw F r.escape.mf)
            (bare r w R (T^4)) (r.evolution.launch (T^4)) (Real.sqrt T) R
            (K * (1 + Real.log T) / Real.sqrt T + ε)

variable {D : Set ScalarModel.BH.Shape}
def Ordered (w : Field x) (F : Barrier) (H : Harmonics) (a : Atlas D J) :=
  ∀ n (B : Bank n), ∃ required : ℕ, 2 ≤ required ∧
    ∀ d : Windowed, ∀ evenOrder ≥ required, ∀ t ≥ (1:ℝ), ∀ ε > (0:ℝ),
      ∀ᶠ W in atTop, ∀ᶠ u in atTop, W+1 < u-t ∧
        ∀ᶠ Rd in atTop, 2+u+t+W < Rd ∧
          ∀ᶠ A in atTop, 4 < A ∧
            ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ hδ : δ ∈ Set.Ioo 0 a.d, ∀ P hP,
              let r := a.ref δ hδ P hP
              let τ := u+tortoise Rd
              |r.escape.mf-1| < ε ∧ ∃ m, ∃ E : Bank m, compressed B E ∧
                ∀ᶠ R in atTop, GraphDetectors.measured w E H r.evolution.D d evenOrder
                  (hawkingLaw F r.escape.mf) (bare r w R A) τ
                  (r.evolution.launch A) W Rd t R ε

def RegularTestsAt (w : Field x) (F : Barrier) (H : Harmonics) (a : Atlas D J)
    (M : FitModel x J) :=
  Ordered w F H a ∧ ∀ δ hδ, TrappingAt w D δ J a.C M (a.ref δ hδ) ∧
    ∀ P hP, FixedWidth w F H (a.ref δ hδ P hP)

def RegularTests (w : Field x) (F : Barrier) (H : Harmonics) (a : Atlas D J) :=
  ∃ M, RegularTestsAt w F H a M

end BH

open QG.ScalarModel.BH QG.ScalarModel.Null in
def Hawking {c : Constants} {x : Realized c} (w : Field x) (F : Barrier) (J : ℝ) :=
  0 < J ∧ powerBound F ∧ ∃ H : Harmonics, ∃ M : BH.FitModel x J, ∀ D, CompactShapes D →
    ∃ a : BH.Atlas D J, BH.RegularTestsAt w F H a M

end Hawking

section LaunchPair
open QG.ScalarModel.Null
namespace BH
open QG.ScalarModel.BH
variable {c : Constants} {x : Realized c} {w : Field x}

variable {J C δ : ℝ} {P : ScalarModel.BH.Shape}
def early (r : Reference P δ J C) (u d B : ℝ) :=
  let η := δ^3
  let τ := u + tortoise d
  let m := r.escape.mf
  m ∈ Set.Ioo (31/32:ℝ) 1 ∧ η/B ≤ 1-m ∧ 1-m ≤ B*η ∧
    ∀ s ∈ ({0,3} : Set ℝ),
      let A := r.evolution.D (τ+s)
      let A' := r.evolution.D (τ+s+1)
      ∃ ρ ρ' q q', IsGreatest (outer A d) ρ ∧ IsGreatest (outer A' d) ρ' ∧
        IsGreatest (marginal A) q ∧ IsGreatest (marginal A') q' ∧
        surfaceMass A ρ - surfaceMass A' ρ' ∈ Set.Icc (η/B) (B*η) ∧
        surfaceMass A' q' - surfaceMass A q ∈ Set.Icc (η/B) (B*η)

structure Pair (J : ℝ) where
  P : Bool → ScalarModel.BH.Shape
  shapes : ∀ i, (P i).P = profile i
  d : ℝ
  u : ℝ
  width : ℝ
  C : ℝ
  dates : 8 < d ∧ 0 < u ∧ 0 < C ∧ 0 < width
  ref : ∀ i, Reference (P i) width J C
  calibration : ∀ i, early (ref i) u d C

variable (a : Pair J) (F : Barrier)
def mf (i : Bool) := (a.ref i).escape.mf
def muLaw (i : Bool) (y : ℝ) := ((mf a i)^3-3*alpha F*y)^((1:ℝ)/3)
def sourceEnd (i : Bool) := 200*(mf a i)^3
def extinction (i : Bool) := (mf a i)^3/(3*alpha F)
def atExhaustion (i : Bool) := muLaw a F i (sourceEnd a i)

def oldEntropy (i : Bool) (y : ℝ) :=
  sigmaRate F/(2*alpha F) * ((mf a i)^2 - muLaw a F i (min y (sourceEnd a i))^2)

def pulse (w : Field x) (i : Bool) (R : ℝ) := bare (a.ref i) w R 8
def actual (w : Field x) (i : Bool) (R t : ℝ) := elapsed x t (pulse a w i R)

end BH

end LaunchPair

end QG.Canonical
