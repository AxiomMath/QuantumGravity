import QG.ScalarModel.Transport

/-! Joint auxiliary tests and price control. The true generator and ordinary kinetic energy
use different spectral measures. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

open BH Null
variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x}
variable {F : Barrier} {J : ℝ} {B : BH.System w f J F} {b : Radius}

abbrev Width := {q : ℚ // q ∈ Set.Ioc 0 1}
def widths (B : BH.System w f J F) :=
  ∃ W : Width → ℝ, (∀ q, W q = (q.val:ℝ)*c.length) ∧
  ∀ (q : Width) (i : Bool), ∀ᶠ R in atTop, ∃ A > (4:ℝ), ∃ C > (0:ℝ),
    ∃ a : Reference (B.pair.P i) (W q/(c.length*R)) J C,
      conserved a w R A ∧ ‖bare a w R A‖ = 1

def kineticMean (x : Realized c) (u : x.H.E) (g : ℝ → ℝ) :=
  ∫⁻ d, ENNReal.ofReal (g (d/c.mass)) ∂x.F.energy.law u

def sharpPrices (x : Realized c) (p : Body.Calibration b) :=
  (∃ C > (0:ℝ), ∀ v, let u := x.J v
                      let a := ∫⁻ d, ENNReal.ofReal (d/c.mass) ∂x.D.energy.law u
                      kineticMean x v (fun d => min d (d^(3/5:ℝ))) ≤ ENNReal.ofReal C*a ∧
                      a ≤ ENNReal.ofReal C*kineticMean x v id) ∧
  ∀ ε > (0:ℝ), Tendsto (fun u =>
    let K := x.F.energy.P {d | p.κ^(8/5:ℝ)*(d/c.mass)^(3/5:ℝ) > (1+ε)*u}
    let Q := pullOp x.J (x.D.energy.P (Set.Iic (c.mass*u)))
    ‖K*Q‖) atTop (𝓝 0)

def trueHard (x : Realized c) (m : ℝ) (v : x.H.E) (δ : ℝ) :=
  (∑' n, ∫⁻ k : Shell n, if
    |Body.bandSum c k (Set.Ioi (m^(1/4:ℝ)))-m| ≤ m*δ then
      ∑ a, ENNReal.ofReal ‖x.F.wave n (ordinary x v) k a‖^2 else 0) ≥ ENNReal.ofReal (1-δ)

def hardPrices (x : Realized c) (p : Body.Calibration b) :=
  ∀ C > (0:ℝ), ∀ ε > (0:ℝ), ∀ η > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ᶠ m in atTop, ∀ v, ‖v‖ = 1 → trueHard x m v δ →
      ((∫⁻ d, ENNReal.ofReal (d/c.mass) ∂x.D.energy.law v) ≤ ENNReal.ofReal (C*m) ∨ ‖x.D.energy.P (Set.Iic (c.mass*C*m)) v‖^2 ≥ 1-δ) →
      ‖x.F.energy.P (Set.Ioi (c.mass*(1+ε)*(Body.kappa p true)^(-8/3:ℝ)*m^(5/3:ℝ)))
        (ordinary x v)‖^2 ≤ η

def afterAssignment (x : Realized c) (f : Factors x) :=
  ∃ (y : Realized c) (U : Unitary y.H x.H), StoppedComparison x y f U ∧
    (∀ t v, U (y.wait t v) = x.wait t (U v)) ∧
    ∀ v, U (y.J.symm v) = f.stopped.symm (U v)

def onceAdmitted (B : BH.System w f J F) :=
  ∀ D, CompactShapes D → ∃ a : Atlas D J, RegularTests w F B.H a

open Stations in
def commonPorts (H : Harmonics) (w : Field x) (e : Background x) (S : History → Tangent) :=
  ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ P : Prior e χ b H,
      P.center = (Real.pi*c.G*η^2,a) ∧ BothFaces w S P ∧ Comm.delivery w e S P ∧
        ∃ U : Network w S P, Survey U

def installedArrays (x : Realized c) :=
  ∀ bg bs, let A := x.Q.cutoff.array bg bs actualLevel
           FiniteInputs A x.C (fun i => (x.Q.embed (site i)).toLinearIsometry) ∧
           ∀ n (W : Fin n → List (BoundedLetter n)) (K : Set (Fin n → ℝ)),
           IsCompact K → ∀ ε > (0:ℝ), ∀ᶠ i in A.grid.tail, ∀ t ∈ K, ∀ mask : Finset (Fin n),
             ∀ j ∈ mask,
               ‖x.Q.embed (site i) (boundedWord (A.osc i).dyn (W j) t (A.osc i).dyn.S.vacuum) -
                boundedWord x.D (W j) t x.o‖ ≤ ε

end QG.ScalarModel
