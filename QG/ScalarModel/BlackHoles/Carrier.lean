import QG.ScalarModel.BlackHoles.Walk

/-! Volume V · Coherent frame pair, energy packed into polygon shapes and the two changes
of the last-frequency phase. -/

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

def Jp (s : Setting) := ⌈r s.1^(9/8:ℝ)⌉₊
def angle (A : Mat3) := Real.arccos ((A.trace-1)/2)

variable {s : Setting} {d : Mesh s}
structure Frames (s : Setting) (n m : ℕ) where
  μ : Measure Mat3
  uniform : uniformFrames μ
  χ : Mat3 → ℝ
  central : ∀ g h, spinFrame g → spinFrame h → χ (g*h) = χ (h*g)
  spectrum : (fun g => (χ g : ℂ)) ∈ Driven.degree (Jp s)
  norm : (∫ g, χ g^2 ∂μ) = 1
  rotate : Mat3 → Unitary (Dits n) (Dits n)
  action : ∀ g h, spinFrame g → spinFrame h → rotate (g*h) = (rotate h).trans (rotate g)
  spin : ∀ v w, (fun g => ⟪v,rotate g w⟫_ℂ) ∈ Driven.degree ⌊r s.1^2⌋₊
  enter : Iso (Dits n) (Dits m)

def oriented {n m : ℕ} (L : Frames s n m) (g h : Mat3) (v : (Dits n).E) :=
  L.χ (g.transpose*h) • L.enter ((L.rotate g).symm v)

def radialCap (s : Setting) (χ : ℝ → ℝ) (w : Wave) : Wave :=
  let y := Driven.Bplus (fun h => χ (h/reserve s)*w h)
  fun h => χ (h/reserve s)*((∫ v in -(r s.1^4)..r s.1^4, cis (-v*h)*y v)/Real.sqrt (2*Real.pi))

abbrev Order := Fin 16 → Space3
abbrev Shape41 := Fin 41 → ℝ

def polygon (s : Setting) (P ξ : Space3) (ζ : ℝ) (G : Mat3) (k y : Order) :=
  spinFrame G ∧ (∑ j, y j) = 0 ∧ (∑ j, ‖y j‖) = 1 ∧
    Submodule.span ℝ (Set.range y) = ⊤ ∧ Function.Injective (fun j => ‖k j‖) ∧
    (ξ = 0 ∨ ‖ξ‖ ∈ Set.Ioo (r s.1^(11/20:ℝ)) (2*r s.1^(11/20:ℝ))) ∧
    (∑ j, ‖k j‖) = ζ-‖ξ‖ ∧ ∃ ρ > (0:ℝ), ∀ j b,
      k j b = (P b-ξ b)/16 + ρ*G.mulVec (y j) b

structure Packed (s : Setting) where
  χ : ℝ → ℝ
  window : Driven.positivePlateau χ 0.5 0.8 1.2 2
  n : ℕ
  key : Fin n → Wave
  cutoff : ∀ j, ∃ p ≥ (1:ℝ)/2, radialCap s χ (key j) =ᵐ[volume] p • key j
  unit : ∀ i j, waveGram (key i) (key j) = if i = j then 1 else 0
  full : ∀ f, MemLp f 2 volume → ∀ p ≥ (1:ℝ)/2,
    radialCap s χ f =ᵐ[volume] p • f →
      ∃ z : Fin n → ℂ, f =ᵐ[volume] ∑ j, z j • key j
  bins : ℕ
  width : ℝ
  small : width ∈ Set.Icc (r s.1^(-1/2:ℝ)/2) (r s.1^(-1/2:ℝ)) ∧
    bins*width = 3*reserve s/2
  I : Fin bins → Set ℝ
  slices : ∀ j, I j = Set.Ico (reserve s/2+j.val*width) (reserve s/2+(j.val+1:ℝ)*width)
  size : Fin bins → ℕ
  v : ∀ j, Fin (size j) → Wave
  columns : ∀ j, (∀ a b, waveGram (v j a) (v j b) = if a = b then 1 else 0) ∧
    (∀ a, MemLp (v j a) 2 volume ∧ v j a =ᵐ[volume] (I j).indicator (v j a)) ∧
    ∀ k, (I j).indicator (key k) =ᵐ[volume] ∑ i, waveGram (v j i) (key k) • v j i
  pulse : Fin bins → Wave
  middle : ∀ j, unitWave (pulse j) ∧ tsupport (pulse j) ⊆
    Metric.ball (reserve s/2+(j.val+1/2:ℝ)*width) (width/4)
  digit : ∀ j, Fin (size j) → Shape41 → ℂ
  boxes : ∀ j l, (∀ n : ℕ, ContDiff ℝ n (digit j l)) ∧
    (∫ y, ‖digit j l y‖^2) = 1 ∧
    (∃ y, tsupport (digit j l) ⊆ Metric.ball y (r s.1^(-1/2:ℝ))) ∧
    ∀ k m, (Sigma.mk j l : Σ j, Fin (size j)) ≠ ⟨k,m⟩ →
      Disjoint (tsupport (digit j l)) (tsupport (digit k m))

def clockShape (p : Packed s) (f : Wave) (ζ : ℝ) (y : Shape41) :=
  ∑ j, ∑ l, waveGram (p.v j l) f * p.pulse j ζ * p.digit j l y
def clockLeave (d : Mesh s) (last : Option ℕ) (η : ℝ) :=
  cis ((opens s+last.getD 0*period d)*η)
def timeWindow (d : Mesh s) (l : Tag) (u : ℝ) :=
  ((u-shift l-opens s)/period d)
end IdleLaw

end BH
end QG.ScalarModel
