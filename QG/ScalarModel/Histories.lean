import QG.ScalarModel.Spacetime

/-! Exposition, `def:history`. Analytic energy, regular trajectories, restart margins and
tangents. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

variable {c : Constants} {x : Realized c}

def inBall (r : ℝ) (y : Amp) : Prop := X 2 y ∧ xNorm 2 y < r
def vectorField (g : Amp) : Amp := fun k a => -Complex.I * ‖k‖ * g k a

def solves (r : ℝ) (grad : Amp → Amp) (z : Amp) (f : ℝ → Amp) (T : ℝ) : Prop :=
  f 0 =ᵐ[volume] z ∧ ∀ t ∈ Set.Icc (-T) T, inBall r (f t) ∧ SmoothEnergy (f t) ∧
    ∀ m, L2Limit (𝓝[≠] (0 : ℝ)) (fun h => xWeight m (h⁻¹ • (f (t+h) - f t)))
      (xWeight m (vectorField (grad (f t))))

def metricPath (c : Constants) (lift : Amp → Aux) (f : ℝ → Amp) : Metric4 :=
  fun p => liftMetric c (f p.1) (lift (f p.1)) p.2
def scalarPath (f : ℝ → Amp) : Function4 := fun p => position (f p.1) sc p.2

/-- Analytic on every finite plane with a common locally bounded ball.
The gradient controls variations in X₀. Data differing on null sets
are identified via the stated metric estimates. -/
structure Evolution (C : Chart c) where
  radius : ℝ
  small : ℝ
  time : ℝ
  bound : ℝ
  positive : 0 < radius ∧ 0 < small ∧ 0 < time ∧ 1 ≤ bound ∧ bound * small < radius
  E : Amp → ℝ
  grad : Amp → Amp
  lift : Amp → Aux
  flow : Amp → ℝ → Amp
  analytic : ∀ y, inBall radius y → X 2 (grad y) ∧
    |E y| + xNorm 2 (grad y) ≤ bound * xNorm 2 y ∧
    ∀ n (v : Fin n → Amp), (∀ i, X 2 (v i)) →
      AnalyticAt ℝ (fun a : Fin n → ℝ => E (y + ∑ i, a i • v i)) 0
  slope : ∀ y, inBall radius y → ∀ w, X 2 w →
    HasDerivAt (fun s : ℝ => E (y + s • w)) (2 * (pairAmp (grad y) w).re) 0 ∧
    ∃ v, L2Limit (𝓝[≠] (0 : ℝ)) (fun h => h⁻¹ • (grad (y + h • w) - grad y)) v ∧
      normAmp (v - w) ≤ bound * xNorm 2 y * normAmp w
  agrees : ∀ z, smallData C.radius z → inBall radius (energyData c z) →
    E (energyData c z) = C.energy z
  constrained : ∀ y, inBall radius y → SmoothEnergy y →
    Stationary c y 0 (lift y) ∧ InverseBound (action c y 0) (lift y) bound ∧
    E y = action c y 0 (lift y) ∧ (y =ᵐ[volume] 0 → lift y = 0)
  evolution : ∀ y δ, SmoothEnergy y → xNorm 6 y ≤ δ → δ ∈ Set.Ioc 0 small →
    solves radius grad y (flow y) (time / δ) ∧
    (∀ f, solves radius grad y f (time / δ) → ∀ t, |t| ≤ time / δ → f t =ᵐ[volume] flow y t) ∧
    ∀ t, |t| ≤ time / δ →
      xNorm 6 (flow y t) ≤ bound * δ ∧ E (flow y t) = E y ∧ flux (flow y t) = flux y ∧
      ∀ r, fieldEq c (metricPath c lift (flow y)) (scalarPath (flow y)) (t,r) = 0

abbrev Background (x : Realized c) := Evolution x.Q.cutoff.chart

variable {C : Chart c} (e : Evolution C)

def follow (d : History) (z : Amp := 0) : Amp :=
  d.foldl (fun y a => e.flow (y + energyData c a.1) a.2) z

def restart (d : History) (i : ℕ) : Amp :=
  follow e (d.take i) + energyData c (d[i]?.getD (0,0)).1

def validStarts (d : History) (margin : ℝ) : Prop :=
  ∀ i : Fin d.length, SmoothEnergy (restart e d i) ∧
    ∃ δ : ℝ, 0 < δ ∧ xNorm 6 (restart e d i) ≤ δ ∧ δ + margin ≤ e.small ∧
      |d[i].2| * δ + margin ≤ e.time

def Regular (d : History) : Prop := validStarts e d 0

def uniformData (m : ℕ) (B : ℝ) (y : Amp) : Prop :=
  xNorm m y ≤ B ∧ ∀ (a : Fin m → Axis) i r,
    |spatialDerivative (position y i) (List.ofFn a) r| * bracket r ^ (m+1) ≤ B ∧
    |spatialDerivative (velocity y i) (List.ofFn a) r| * bracket r ^ (m+2) ≤ B

def CompactHistories (D : Set History) : Prop :=
  (∃ n, ∃ K : Set (Fin n → Label × ℝ), IsCompact K ∧ D = List.ofFn '' K) ∧
  (∃ η : ℝ, 0 < η ∧ ∀ d ∈ D, validStarts e d η) ∧
  ∀ m, ∃ B, ∀ d ∈ D, ∀ h, Mark d h → uniformData m B (follow e h)

def GoodFamily (D : Set History) : Prop :=
  CompactHistories e D ∨ ∃ d, Regular e d ∧ D = {d}

/-- Bounded real-linear symplectic automorphism of amplitude equivalence classes. -/
def BoundedReal (S : Amp → Amp) : Prop :=
  ∃ B, ∀ f, Amplitude f → Amplitude (S f) ∧ normAmp (S f) ≤ B * normAmp f ∧
    ∀ g, Amplitude g → ∀ a : ℝ, S (a • f + g) =ᵐ[volume] a • S f + S g

structure Tangent where
  direct : Amp → Amp
  inverse : Amp → Amp
  continuous : BoundedReal direct ∧ BoundedReal inverse
  onto : ∀ f, Amplitude f → direct (inverse f) =ᵐ[volume] f ∧ inverse (direct f) =ᵐ[volume] f
  symplectic : ∀ f g, Amplitude f → Amplitude g →
    (pairAmp (direct f) (direct g)).im = (pairAmp f g).im

def Linearizes (S : History → Tangent) : Prop :=
  ∀ h, Regular e h → ∀ z, L2Limit (𝓝[≠] (0 : ℝ))
    (fun t => toAmp c (t⁻¹ • (follow e h (t • energyData c z) - follow e h)))
    ((S h).direct (amplitude c.hbar z))

def segment (d : History) (i : ℕ) := e.flow (restart e d i)
def waitMetric (d : History) (i : ℕ) := metricPath c e.lift (segment e d i)
def waitScalar (d : History) (i : ℕ) := scalarPath (segment e d i)
def waitTime (d : History) (i : ℕ) := (d[i]?.getD (0,0)).2
def atDate (d : History) (i : ℕ) (t : ℝ) := prefixAt d i (t / waitTime d i)
def interior (d : History) (i : ℕ) := Set.uIoo (0 : ℝ) (waitTime d i)
def Inside (D : Set History) (i : ℕ) (K : Set Four) : Prop :=
  IsCompact K ∧ ∀ d ∈ D, i < d.length ∧ Prod.fst '' K ⊆ interior d i

theorem emptyRegular : Regular e [] := by
  intro i
  exact Fin.elim0 i

end QG.ScalarModel
