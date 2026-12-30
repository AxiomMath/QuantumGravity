import QG.ScalarModel.BlackHoles.Cover

/-! Volume IV · One-date occupied inputs, complete thermal comparisons at multiple centres,
and two clicks. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}

variable {n m : ℕ}

structure Sample (n : ℕ) where
  y : Fin n → ℝ
  channel : Fin n → ModeIndex
  offset : Fin n → ℝ
  g : Fin n → Wave
  smooth : ∀ i, positiveBand (g i)
  bank : ∀ i j, y i = y j → channel i = channel j →
    waveGram (fun k => cis (k*offset i)*g i k) (fun k => cis (k*offset j)*g j k) =
      if i = j then 1 else 0

def regularSamples (D : ℝ → Sample n) (T : ℝ) :=
  ∃ L : Finset ModeIndex, ∃ I : Band, ∃ B > (0:ℝ), ∃ p : ℕ → ℝ,
    ∀ᶠ R in atTop, ∀ i,
      (D R).channel i ∈ L ∧ |(D R).offset i| ≤ B ∧ (D R).y i ∈ Set.Icc B⁻¹ (T-B⁻¹) ∧
      localized ((D R).g i) I ∧ (∀ j : ℕ, ∀ k, ‖iteratedDeriv j ((D R).g i) k‖ ≤ p j) ∧
      ∀ j, (D R).y j ≠ (D R).y i → B⁻¹ ≤ |(D R).y i-(D R).y j|

def incidentMoment (x : Realized c) (v : x.H.E) (m : ℕ) :=
  ∑' n : ℕ, ∫⁻ k : Shell n, ENNReal.ofReal (((1+n:ℝ) + ∑ j, ‖k j‖)^(2*m) *
    ∑ a, ‖x.F.wave n v k a‖^2)

def occupied (x : Realized c) (V : ℝ → Iso (Dits m) x.H) :=
  0 < m ∧ ∀ k, ∃ A B : ℝ, 0 < A ∧ ∀ᶠ R in atTop,
    ∀ v, ‖v‖ ≤ 1 → incidentMoment x (V R v) k ≤ ENNReal.ofReal (A*(1+Real.log R)^B)

def carry (a : Pair J) (w : Field x) (i : Bool) (V : Iso (Dits m) x.H)
    (R t : ℝ) : Iso (Dits m) x.H :=
  ((((x.F.scaling (length c R)).trans x.J).trans (load (a.ref i) w R 8)).trans
    (elapsed x t)).toLinearIsometry.comp V

def spectrumAt (d : Sample n) (u : ModeIndex → ℝ → ℝ → ℝ) : MatrixN n :=
  fun i j => if d.y i = d.y j ∧ d.channel i = d.channel j then
    ∫ k in Set.Ioi (0:ℝ), cis (-k*(d.offset j-d.offset i))*d.g i k*conj (d.g j k)*
      u (d.channel i) (d.y i) k else 0

def outgoingLaw (a : Pair J) (F : Barrier) (i : Bool) (d : Sample n) :=
  spectrumAt d (fun j y k => occupation F j (muLaw a F i y*k))

def waveAxes (H : Harmonics) (c : Constants) (d : Sample n) (R : ℝ) (pos : ℝ → ℝ) (i : Fin n) :=
  dilate (length c R) (mode H (d.channel i) fun k =>
    cis (k*(d.offset i-pos (d.y i))) * d.g i k)

def ortho (f g : Fin n → Amp) (ε : ℝ) :=
  (∀ i, Amplitude (g i)) ∧
  (∀ i j, pairAmp (g i) (g j) = if i = j then 1 else 0) ∧
    ∃ D : Fin n → Fin n → ℂ,
      (∀ i j, ‖D i j - if i = j then 1 else 0‖ ≤ ε) ∧
      ∀ i, g i =ᵐ[volume] ∑ j, D i j • f j

def linearAxis (g : Fin n → Amp) (z : Phases n) :=
  (Real.sqrt 2)⁻¹ • ∑ i, z i • g i

def characteristicRead (w : Field x) (o : Bool) (g : Fin n → Amp) (z : Phases n) :=
  let f := linearAxis g z
  if o then unitaryOp (x.F.D f) else unitaryOp (w.W f)

def realMoments (w : Field x) (o : Bool) (g : Fin n → Amp)
    (N : MatrixN n) (v : x.H.E) (k : ℕ) (ε : ℝ) :=
  ∀ z : Phases n, ‖z‖ ≤ 1 →
    let μ := (detector w o (linearAxis g z)).law v
    let h := fun t : ℝ => circular N (t • z)
    Integrable (fun r => r^k) μ ∧
      ‖(Complex.I^k)*(∫ r, r^k ∂μ) - iteratedDeriv k h 0‖ ≤ ε

/-- The channel is tested on the complete normal algebra of the corrected
oscillators. Products of all fixed orders follow from the real polarization
tests with the CCR, without a mode-number cap. -/
def thermalTest (w : Field x) (g : Fin n → Amp) (N : MatrixN n)
    (V : Iso (Dits m) x.H) (k : ℕ) (ε : ℝ) :=
  ∀ o, let A := conversionOp x o
       let Q := A.toLinearIsometry.comp V
       let M := generated (Set.range (characteristicRead w o g))
       ∃ σ : State x.H,
         (∀ z, σ.read (characteristicRead w o g z) = circular N z) ∧
         restrictedError (isometry Q) (constantMap (Dits m) σ) M ε ∧
         (∀ v, ‖v‖ = 1 → realMoments w o g N (Q v) k ε) ∧
         (∃ τ : State x.H, (∀ z, τ.read (characteristicRead w o g z) = circular 0 z) ∧
           ∀ B ∈ M, ‖B‖ ≤ 1 → ‖ev (A x.o) B - τ.read B‖ ≤ ε) ∧
         realMoments w o g 0 (A x.o) k ε

def counting (w : Field x) (o : Bool) (g : Amp) (D : Spectrum x.H) :=
  D.nonnegative ∧ D.P (Set.range (Nat.cast : ℕ → ℝ)) = 1 ∧
    ∀ v y, Graph D.operator v y ↔ count w o g v y

def twin (d : Sample 2) :=
  d.y 0 ∈ Set.Icc (20:ℝ) 40 ∧ d.y 1 ∈ Set.Icc (60:ℝ) 80 ∧
  ∀ i, (d.channel i).type = .odd ∧ (d.channel i).degree = 2 ∧
    tsupport (d.g i) ⊆ Set.Ioo (0.42:ℝ) 0.45

def geometric (x : ℝ) (k : ℕ) := x^k/(1+x)^(k+1)

def clicks (w : Field x) (g : Fin 2 → Amp) (N : MatrixN 2)
    (V : Iso (Dits m) x.H) (k : Fin 2 → ℕ) (ε : ℝ) :=
  ∀ o, ∃ D : Fin 2 → Spectrum x.H, (∀ i, counting w o (g i) (D i)) ∧
    ∀ v, ‖v‖ = 1 →
      let p := fun B : Fin 2 → Set ℝ => (ev (V v) ((D 0).P (B 0) * (D 1).P (B 1))).re
      |p (fun i => {(k i:ℝ)}) - ∏ i, geometric (N i i).re (k i)| ≤ ε ∧
      4.9e-11-ε ≤ p (fun _ => Set.Ioi 0)

variable {d : HighClock x f J} {E : Exhaustion F}
def Outgoing (H : Harmonics) (Y : Analysis w a d) (b : Travel E d.s) (i : Bool) :=
  ∀ m (V : ℝ → Iso (Dits m) x.H), occupied x V →
    (∀ T ∈ Set.Ioc (0:ℝ) 120, ∀ n (D : ℝ → Sample n), regularSamples D T →
      ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∀ optical : Bool, ∃ p g,
        (∀ y ∈ Set.range (D R).y, if optical then endpoints Y b i R (T*R^3) (y*R^3) (p y*R)
          else p y = R^2*(T-y)) ∧ ortho (waveAxes H c (D R) R p) g ε ∧
        thermalTest w g (outgoingLaw a F i (D R)) (carry a w i (V R) R (T*R^3)) k ε) ∧
    ∀ D : ℝ → Sample 2, regularSamples D 100 → (∀ᶠ R in atTop, twin (D R)) →
      ∀ k, ∀ ε > (0:ℝ), ∀ᶠ R in atTop, ∃ g,
        ortho (waveAxes H c (D R) R (fun y => R^2*(100-y))) g ε ∧
        clicks w g (outgoingLaw a F i (D R)) (carry a w i (V R) R (100*R^3)) k ε

end BH
end QG.ScalarModel
