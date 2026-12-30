import QG.Scalar.Dynamics.Radiation.Counting.PulseJetKick

/-! The strength-independent second coefficient and the corresponding
laboratory paths. The depth records the finite enlargement of support
after each of the eleven letters. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields

variable {c : Constants} {H : Hilbert} {N : ℕ} {w : SplittingWindows N c}
    {S : Sectors H} {B : ℕ → Op H} {A : Shear c} {T L b G K t : ℝ}
    {a u v X Y : Amp} {j p : ℕ}

def pulseDepth (j : ℕ) : ℕ := 2+32*j

theorem pulseDepth_succ (j : ℕ) : pulseDepth (j+1) = pulseDepth j + 32 := by
  unfold pulseDepth
  omega

/-- The quadratic coefficient is evaluated only on the leading annulus,
including at the two translated shears. The ordering uses laboratory
time and the actual signs of the installed colours. -/
def pulseSecond (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (T : ℝ) (a : Amp) (L : ℝ) : ℕ → Amp
  | 0 => 0
  | j+1 =>
    let u := pulseLab L (pulseLeading T a j)
    let v := pulseSecond w S B A T a L j
    match innerPulseColourSlot j with
    | some (i,t) =>
      let R := pulseContactBlock S B (pulseIndices w L (pulseDepth (j+1)) i)
      v + t • (if h : Amplitude u then idealColourVelocity S c R h else 0)
    | none =>
      if j = 5 then freeFlight (L*T) v
      else v + idealImpulseDrift A (innerPulseImpulseEdge T a L j) u

theorem pulseSecond_colour (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (hu : Amplitude (pulseLab L (pulseLeading T a j)))
    {i : Fin 2} (hs : innerPulseColourSlot j = some (i,t)) :
    pulseSecond w S B A T a L (j+1) = pulseSecond w S B A T a L j +
      t • idealColourVelocity S c
        (pulseContactBlock S B (pulseIndices w L (pulseDepth (j+1)) i)) hu := by
  simp only [pulseSecond,hs,dite_eq_left hu]

theorem pulseSecond_kick (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (T : ℝ) (a : Amp) (L : ℝ) (hj : j = 2 ∨ j = 8) :
    pulseSecond w S B A T a L (j+1) = pulseSecond w S B A T a L j +
      idealImpulseDrift A (innerPulseImpulseEdge T a L j) (pulseLab L (pulseLeading T a j)) := by
  rcases hj with rfl | rfl <;> rfl

theorem pulseSecond_wait (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (T : ℝ) (a : Amp) (L : ℝ) :
    pulseSecond w S B A T a L 6 = freeFlight (L*T) (pulseSecond w S B A T a L 5) := rfl

theorem PulseColourPath.mono {R : Op H} {hX : Amplitude X}
    {Z : IdealColourFinitePath (-1/c.hbar) t}
    (h : PulseColourPath S c R L b G p hX Z) (hL : 0 ≤ L) (hG : G ≤ K) :
    PulseColourPath S c R L b K p hX Z :=
  ⟨h.entry,h.initial,h.scalar,h.support,
    fun s hs => (h.change s hs).trans (by gcongr),
    fun s hs => (h.jet s hs).trans (by gcongr),h.defect⟩

/-- Conditions at a single date, before division by the dilation. -/
structure PulseLetterPath (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (T : ℝ) (a : Amp) (L b G : ℝ) (j : ℕ) (X Y : Amp) (θ : ℝ) : Prop where
  impulse : j = 2 ∨ j = 8 →
    let e := b • innerPulseImpulseEdge T a L j
    Y =ᵐ[volume] e + (X + idealImpulseDrift A e X) ∧ θ = idealImpulseAngle A L (dilate L⁻¹ X) e
  wait : j = 5 → Y = freeFlight (L*T) X ∧ θ = 0
  colour : ∀ {i t}, innerPulseColourSlot j = some (i,t) →
    ∃ (hX : Amplitude X) (Z : IdealColourFinitePath (-1/c.hbar) t),
      PulseColourPath S c (pulseContactBlock S B (pulseIndices w L (pulseDepth (j+1)) i))
        L b G (pulseDepth (j+1)) hX Z ∧ Y = Z.centre t ∧ θ = -Z.action t

theorem PulseLetterPath.mono {θ : ℝ}
    (h : PulseLetterPath w S B A T a L b G j X Y θ) (hL : 0 ≤ L) (hG : G ≤ K) :
    PulseLetterPath w S B A T a L b K j X Y θ := by
  refine ⟨h.impulse,h.wait,?_⟩
  intro i t hi
  obtain ⟨hX,Z,hZ,hY,hθ⟩ := h.colour hi
  exact ⟨hX,Z,hZ.mono hL hG,hY,hθ⟩

/-- The same family of paths supplies the labelling, phases, symbol
bounds and the second-order endpoint, for either sign and at zero. -/
structure PulseRun (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (T : ℝ) (a : Amp) (L b G : ℝ) (p : ℕ)
    (X : ℕ → Amp) (θ : ℕ → ℝ) : Prop where
  start : X 0 = 0
  jet : ∀ j ≤ p, PulseJet L b G (pulseDepth j) (pulseLab L (pulseLeading T a j))
    (pulseSecond w S B A T a L j) (X j)
  path : ∀ j < p, PulseLetterPath w S B A T a L b G j (X j) (X (j+1)) (θ j)

theorem PulseRun.extend {X : ℕ → Amp} {θ : ℕ → ℝ} {α : ℝ}
    (h : PulseRun w S B A T a L b G p X θ) (hL : 0 ≤ L) (hG : G ≤ K)
    (hY : PulseJet L b K (pulseDepth (p+1)) (pulseLab L (pulseLeading T a (p+1)))
      (pulseSecond w S B A T a L (p+1)) Y)
    (hPath : PulseLetterPath w S B A T a L b K p (X p) Y α) :
    PulseRun w S B A T a L b K (p+1) (Function.update X (p+1) Y) (Function.update θ p α) := by
  refine ⟨(Function.update_of_ne (by omega) _ _).trans h.start,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [Function.update_self]
      exact hY
    rw [Function.update_of_ne hi.ne]
    exact (h.jet i (by omega)).mono hL hG
  · intro i hi
    rw [Function.update_of_ne hi.ne]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hi
    · rw [Function.update_self,Function.update_self]
      exact hPath
    rw [Function.update_of_ne (by omega : i+1 ≠ p+1),Function.update_of_ne hi.ne]
    exact (h.path i hi).mono hL hG

end QG.Scalar.Dynamics.Radiation
