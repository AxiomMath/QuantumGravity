import QG.ScalarModel.BlackHoles.Radial

/-! Volume IV · Full radial branch and nonspherical perturbations, peeling at fixed width,
bare load. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {P : Shape} {δ : ℝ} {g : Geometry P δ}

def constraintsNorm (j : ℕ) (a : Aux) :=
  ∑ k ∈ Finset.range (j+1), ∑ d : Fin k → Axis, ∑ i,
    ((auxFields a).map (fun u => eLpNorm
      (spatialDerivative (partialD u i) (List.ofFn d)) 2 volume)).sum

def jetAux (a : ℝ → Aux) (k : ℕ) : Aux :=
  let f := fun P r => iteratedDeriv k (fun t => (P (a t) : Function3) r) 0
  ((f fun x => x.1.1,fun i => f fun x => x.1.2 i),
    f fun x => x.2.1,fun i => f fun x => x.2.2 i)

/-- Read Sobolev smoothness on a uniform neighbourhood in the dense smooth
class. The bounds on the next jet control extension to the completion. -/
def inChart (y : Amp) (a : Aux) (j : ℕ) (d : ℝ) (B : ℕ → ℝ) : Prop :=
  ∃ solve : Amp → Aux, solve y = a ∧ ∀ u, SmoothEnergy u → xNorm j (u-y) < d →
    Stationary units u 0 (solve u) ∧
    (∀ m (v : Fin m → Amp), (∀ i, SmoothEnergy (v i)) → ∀ r (k : ℕ),
      (∀ i : ℕ, ContDiffAt ℝ k (fun p : Fin m → ℝ =>
        ((auxFields (solve (u + ∑ i, p i • v i)))[i]?.getD (0 : Function3)) r) 0)) ∧
    ∀ v, SmoothEnergy v → xNorm j v ≤ 1 → ∀ k, 0 ≤ B k ∧
      constraintsNorm j (jetAux (fun h => solve (u+h • v)) k) ≤ ENNReal.ofReal (B k)

def TimeFamily (y : Amp) (f : ℝ → Amp → Amp) (I : Set ℝ) (A : ℝ → Tangent) (B : ℝ) :=
  ∀ t ∈ I, (∀ a, Amplitude a → normAmp ((A t).direct a) + normAmp ((A t).inverse a) ≤
    B*normAmp a) ∧ ∀ z : Label,
    L2Limit (𝓝[≠] (0:ℝ)) (fun u => toAmp units
      (u⁻¹ • (f t (y+u • energyData units z) - f t y))) ((A t).direct (amplitude 1 z))

def e₀ (y : Amp) := normAmp y ^ 2

structure Continuation (g : Geometry P δ) (J : ℝ) where
  D : ℝ → Surface g
  endMark : ∀ t, (D t).τ = t
  launch : ℝ → ℝ
  crossing : ∀ s ≥ 3/2, (D (launch s)).s = s
  ordered : StrictAntiOn launch (Set.Ici (3/2))
  y : ℝ → Amp
  a : ℝ → Aux
  lift : ∀ t, represents (D t) (y t) (a t)
  stationary : ∀ K, IsCompact K → ∀ j : ℕ, ∃ d > (0:ℝ), ∃ (B : ℕ → ℝ),
    ∀ t ∈ K, decay (y t) j (B 0) ∧ coercive (position (y t) sc) d ∧
      InverseBound (action units (y t) 0) (a t) (B 0) ∧
      (4 ≤ j → inChart (y t) (a t) j d B)
  flow : ℝ → ℝ → Amp → Amp
  tangent : ℝ → ℝ → Tangent
  moves : ∀ K, IsCompact K → ∃ B > (0:ℝ), ∀ t ∈ K,
    (∀ s ∈ K, flow t s (y t) =ᵐ[volume] y s) ∧
    TimeFamily (y t) (flow t) K (tangent t) B ∧
    ∃ ε > (0:ℝ), ∀ z, SmoothEnergy z → xNorm 6 (z-y t) < ε →
      let f := fun s => flow t s z
      f t =ᵐ[volume] z ∧ ∃ m : ℝ → Aux,
        (∀ s ∈ K, Stationary units (f s) 0 (m s) ∧
          ∀ r, fieldEq units (fun p => liftMetric units (f p.1) (m p.1) p.2)
            (scalarPath f) (s,r) = 0)
  placed : ∀ t ≤ launch 4, 1/8 ≤ e₀ (y t) ∧
    4*J*normAmp (toAmp units (y t))^2 ≤ e₀ (y t)^2
  throat : Tendsto (fun t => e₀ (y t)) atTop atTop

def raySolution (g : Geometry P δ) (x : ℝ) (r : ℝ → ℝ) :=
  r 0 = x ∧ ∀ v ≥ 0, (v,r v) ∈ g.patch ∧ HasDerivAt r (speed g.B g.m (v,r v)) v

def escapes (g : Geometry P δ) (x : ℝ) :=
  ∃ r, raySolution g x r ∧ Tendsto r atTop atTop

def retardedLabel (v r : ℝ) := v-2*r-4*Real.log (r/2)

structure Peeling (g : Geometry P δ) (C : ℝ) where
  xH : ℝ
  U : ℝ → ℝ
  horizon : ℝ → ℝ
  ray : ℝ → ℝ → ℝ
  mB : ℝ → ℝ
  out : ℝ → ℝ
  mf : ℝ
  edge : |xH-2| ≤ C*δ ∧ raySolution g xH horizon ∧ ∀ x, escapes g x ↔ xH < x
  cover : Set.BijOn U Set.univ (Set.Iio (-2*xH)) ∧ ∀ u, 0 < deriv U u
  far : ∀ u, raySolution g (-U u/2) (ray u) ∧ Tendsto (ray u) atTop atTop ∧
    Tendsto (fun v => retardedLabel v (ray u v)) atTop (𝓝 u) ∧
    Tendsto (fun v => g.m (v,ray u v)) atTop (𝓝 (mB u)) ∧
    Tendsto (fun v => g.Q (v,ray u v)) atTop (𝓝 (out u))
  loss : (∀ u, 1-C*δ^3 ≤ mB u ∧ mB u ≤ 1 ∧ HasDerivAt mB (-(deriv out u)^2) u) ∧
    0 < mf ∧ Integrable (fun u => (deriv out u)^2) ∧ mf = 1-∫ u, (deriv out u)^2
  smooth : ∀ j : ℕ, ContDiff ℝ j out ∧ ContDiff ℝ j U
  settle : big atTop out (fun u => u^(-2:ℤ)) ∧ ∃ D > (0:ℝ), ∀ ε ∈ Set.Ioo (0:ℝ) 1,
    let h := fun u => D*Real.exp (-u/(4*mf))
    let rate := fun u => u^(-5+ε)
    big atTop (deriv out) (fun u => u^(-3+ε)) ∧ big atTop (fun u => mB u-mf) rate ∧
    big atTop (fun v => horizon v-2*mf) rate ∧
    big atTop (fun u => deriv (Real.log ∘ deriv U) u + 1/(4*mf)) rate ∧
    big atTop (fun u => (-2*xH-U u)/h u-1) (fun u => u^(-4+ε)) ∧
    big atTop (fun u => 4*mf*deriv U u/h u-1) (fun u => u^(-4+ε))

structure Reference (P : Shape) (δ J C : ℝ) where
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
end QG.ScalarModel
