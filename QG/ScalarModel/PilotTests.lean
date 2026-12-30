import QG.ScalarModel.Collections

/-! Volume III · Actual prefix states, ray calibration, grid, pilot work and the occupied
rms test. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open Null Shares
namespace Stations
variable {c : Constants} {x : Realized c} {w : Field x} {e : Background x} {H : Harmonics}
variable {b : ℝ} {χ : Test} {N : ℕ} {S : History → Tangent} {P : Prior e χ b H}
variable {L C : ℝ} {k : Scale N} {C₅ : Encoder} {T : PilotPlan w P N L C}
variable {A : Slots P k} {E : Code k C₅} {θ : P.box}

def coneFrequency (g : Metric4) (t : ℝ) (y p : Space3) :=
  let h := g (t,y)
  lapseOf h * Real.sqrt (∑ i, ∑ j, (spatialBlock h)⁻¹ i j * p i * p j) -
    ∑ i, shiftOf h i * p i

def ray (g : Metric4) (d t : ℝ) (y p : ℝ → Space3) : Prop :=
  ∀ u ∈ Set.Icc d t, p u ≠ 0 ∧
    HasDerivAt y (WithLp.toLp 2 fun i =>
      fderiv ℝ (coneFrequency g u (y u)) (p u) (axis i)) u ∧
    HasDerivAt p (WithLp.toLp 2 fun i =>
      -fderiv ℝ (fun a => coneFrequency g u a (p u)) (y u) (axis i)) u

def Flight (P : Prior e χ b H) (d : Fin 5) (i : Fin 6)
    (a : Arm w L) (N : ℕ) (C K : ℝ) :=
  i.val ≥ 2 → ∃ (β : P.box) (y p : ℝ → Space3),
    ray (P.D β.val).g 0 a.stop y p ∧
    1/(C*N) ≤ b-‖y 0‖ ∧ b-‖y 0‖ ≤ C/N ∧ ‖p 0‖ = K ∧ ⟪y 0,p 0⟫_ℝ < 0 ∧
    let f := 1 - (⟪y 0,p 0⟫_ℝ/(‖y 0‖*K))^2
    1/(C*N) ≤ f ∧ f ≤ C/N ∧
    ∀ u ∈ Set.Icc a.start a.stop, (‖y u‖⁻¹ • y u) ∈ (P.disks d).region ∧
      ∀ t ∈ tsupport a.h, ∃ z,
        a.axis t = amplitude c.hbar z ∧
        SliceSupport z.1 (Metric.ball (y t) (C/N)) ∧
        SliceSupport z.2 (Metric.ball (y t) (C/N))

def returnedAxis (S : History → Tangent) (P : Prior e χ b H) (a : Arm w L) (β : Param) (t : ℝ) :=
  (S [(P.z β,t)]).inverse (a.axis t)

def impulse (g : ℝ → Amp) (h : ℝ → ℝ) : Amp :=
  fun p j => ∫ t, (h t : ℂ)*g t p j

def phase (S : History → Tangent) (P : Prior e χ b H) (a : Arm w L) (β : Param) :=
  phaseSample (returnedAxis S P a β) a.h

def rim (S : History → Tangent) (T : PilotPlan w P N L C) (i : Fin 6)
    (a : Arm w L) (β : P.box) (ε : ℝ) :=
  let g := returnedAxis S P a β.val
  let Z := faceSlopes (P.D β.val).g b
  let f := if i = 0 then Z.1 else Z.2
  let m := ∫ t in (0:ℝ)..1, (∫ v in (0:ℝ)..t, T.h₀ v)^2
  let denom := T.K i*(a.stop-a.start)*m/2
  0 < denom ∧ |slope g (T.K i) - f| ≤ ε ∧
    |phaseSample g a.h / denom - f| ≤ ε ∧
    Amplitude (impulse g a.h) ∧ normAmp (impulse g a.h) ≤ C*(gridScale N)^48

def phaseRead (T : PilotPlan w P N L C) (r : Record) (i : Fin 6) :=
  cis (2*Real.pi*r i/(T.arms i r).P)

def fit (S : History → Tangent) (T : PilotPlan w P N L C) (r : Record)
    (i j : Fin 6) (β : Param) :=
  let dist := fun l => ‖phaseRead T r l - cis (-phase S P (T.arms l r) β)‖
  dist i ^ 2 + dist j ^ 2

def Calibrated (S : History → Tangent) (T : PilotPlan w P N L C) (ε : ℝ) :=
  ∃ grid : Finset (↥P.box), ∃ y : Fin 3 → Record → P.box,
    (∀ β : P.box, ∃ u ∈ grid, ‖u.val-β.val‖ ≤ (N:ℝ)^(-5:ℤ)) ∧
    (∀ i r, Flight P T.disk i (T.arms i r) N C (T.K i) ∧
      (T.arms i r).sample = (T.arms i 0).sample ∧
      (i.val < 2 → ∀ β, rim S T i (T.arms i r) β ε)) ∧
    ∀ r ∈ T.records, T.estimate r = y 2 r ∧ ∀ l : Fin 3,
      let i : Fin 6 := ⟨2*l.val,by omega⟩
      let j : Fin 6 := ⟨2*l.val+1,by omega⟩
      let a := fun β => (phase S P (T.arms i r) β, phase S P (T.arms j r) β)
      let inside := fun β : ↥P.box =>
        l.val = 0 ∨ ‖β.val - (y ⟨l.val-1,by omega⟩ r).val‖ ≤ 1/(C*T.K i)
      (∀ β : P.box, inside β → DifferentiableAt ℝ a β.val ∧
        (fderiv ℝ a β.val).ker = ⊥) ∧
      (r ∉ T.miss → y l r ∈ grid ∧ inside (y l r) ∧ ∀ u ∈ grid, inside u →
        fit S T r i j (y l r).val ≤ fit S T r i j u.val + (N:ℝ)^(-10:ℤ))

def PilotPlan.prior (T : PilotPlan w P N L C) (r : Record) (i : Fin 6) :=
  let u := T.arms
  let last := fun j : Fin 6 => if j.val = 0 then T.ready else (u ⟨j.val-1,by omega⟩ r).stop
  unitaryOp (x.wait (L*((u i r).start-last i))) *
    (List.ofFn fun j => if j < i then (u j r).branch (r j) *
      unitaryOp (x.wait (L*((u j r).start-last j))) else 1).reverse.prod

def PilotPrice (T : PilotPlan w P N L C) (ρ : State x.H) (base : ℝ) :=
  let B := C*c.hbar*(N:ℝ)^4/(L*b)
  ∀ i, ∀ u ∈ Set.Icc (0:ℝ) 1,
    let records := T.records.image (fun r => prefixRecord r i)
    let arm := T.arms i
    let t := fun r => L*((1-u)*(arm r).start+u*(arm r).stop)
    let cost := fun r j => oneKraus (T.prior r i) (pullOp ((arm r).U j (t r))
      ((arm r).H j (t r)))
    (∑ r ∈ records, ∑ j, (arm r).weights j ^ 2 * (ρ.read (cost r j)).re) ≤ B ∧
    ∃ σ : State x.H, MeanBound σ x.D.energy (base+B) ∧
      ∀ A, σ.read A = ∑ r ∈ records, ∑ j, (arm r).weights j ^ 2 •
        ρ.read (oneKraus (T.prior r i) (pullOp ((arm r).U j (t r)) A))

end Stations
end QG.ScalarModel
