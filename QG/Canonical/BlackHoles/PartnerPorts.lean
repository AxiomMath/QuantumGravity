import QG.Canonical.BlackHoles.PartnerFrame

/-! Laboratory output packets in the smooth stationary ports, with exact grid price and the
common transmission by source level. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Canonical.PartnerPorts
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}

def portBand (d : Mesh s) (j : ℕ) : Set ℝ :=
  (fun h => (h - mass s j) / (2 * Real.pi / period d)) ⁻¹'
    Set.Ioo (-(1 + d.ε) / 2) ((1 + d.ε) / 2)

def bandScale (s : ScalarModel.BH.IdleLaw.Setting) : ℝ := (r s.1) ^ (2/5 : ℝ)

def codeBase (s : ScalarModel.BH.IdleLaw.Setting) : ℕ := ⌊Real.sqrt (r s.1)⌋₊

structure Layout (s : ScalarModel.BH.IdleLaw.Setting) (pairs : ℕ) where
  angularLines : Fin 2 → ℕ
  singletLines : Fin 3 → ℕ
  unsplit : ℕ
  split : Fin 2 → ℕ
  splitPrice : split 0 + split 1 = unsplit
  code : ℕ
  base : 2 ≤ codeBase s
  codeBound : code < (codeBase s)^pairs
  digitStart : Fin pairs → ℕ
  digitStep : Fin pairs → ℕ
  digitSum : Fin pairs → ℕ
  topPair : Fin pairs

variable {pairs : ℕ} (L : Layout s pairs)

def Layout.first (j : Fin pairs) : ℕ :=
  L.digitStart j + L.digitStep j * ((L.code / (codeBase s)^j.val) % codeBase s)

def Layout.second (j : Fin pairs) : ℕ := L.digitSum j - L.first j

def Layout.topLine : ℕ := L.first L.topPair

def Layout.lineList (a : PartnerFrame.Signs) : List ℕ :=
  List.ofFn L.angularLines ++ List.ofFn L.singletLines ++
    (if a.2 then List.ofFn L.split else [L.unsplit]) ++
    (List.ofFn (fun j : Fin pairs => [L.first j, L.second j])).flatten

def scalarMode (l : ℕ) (m : Fin (2*l+1)) : ModeIndex :=
  ⟨.scalar, l, m, fun h => False.elim (h rfl)⟩

def mono (j : ℕ) : ScalarModel.BH.IdleLaw.Word := Finsupp.single (monopole,j) 1

/-- The two disjoint angular ports use equal degrees in the prescribed range. -/
def Layout.angularWord (ν : ScalarModel.BH.IdleLaw.Word) : Prop :=
  ∃ l ∈ Finset.Icc (2 * Jp s) (4 * Jp s), ∃ a b : Fin (2*l+1),
    ν = Finsupp.single (scalarMode l a,L.angularLines 0) 1 +
      Finsupp.single (scalarMode l b,L.angularLines 1) 1

def Layout.codeWord : ScalarModel.BH.IdleLaw.Word := ∑ j : Fin pairs, (mono (L.first j) + mono (L.second j))

def Layout.signWord (odd : Bool) : ScalarModel.BH.IdleLaw.Word :=
  if odd then mono (L.split 0) + mono (L.split 1) else mono L.unsplit

def Layout.singletWord (odd : Bool) (σ : Equiv.Perm (Fin 3)) : ScalarModel.BH.IdleLaw.Word :=
  if odd then ∑ q : Fin 3, Finsupp.single (scalarMode 1 (σ q), L.singletLines q) 1
  else ∑ q : Fin 3, mono (L.singletLines q)

def Layout.encode (a : PartnerFrame.Signs) (ν : ScalarModel.BH.IdleLaw.Word) (σ : Equiv.Perm (Fin 3)) : ScalarModel.BH.IdleLaw.Word :=
  ν + L.singletWord a.1 σ + L.signWord a.2 + L.codeWord

/-- Coefficient of an actual smooth-slot Fock word against an exponential vector. -/
def wordOverlap (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (ν : ScalarModel.BH.IdleLaw.Word) (f : Amp) : ℂ :=
  ν.prod fun i n => pairAmp (wave c H d i slot) f ^ n / Real.sqrt n.factorial

def signedOverlap (c : Constants) (H : Harmonics) (d : Mesh s) (slot : ℤ)
    (a : PartnerFrame.Signs) (ν : ScalarModel.BH.IdleLaw.Word) (f : Amp) : ℂ :=
  if a.1 then
    (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      conj (wordOverlap c H d slot (L.encode a ν σ) f)) / (Real.sqrt 6 : ℝ)
  else conj (wordOverlap c H d slot (L.encode a ν 1) f)

/-- The occupied words include both finite sign representations, with the
odd spatial sign realized by the normalized alternating three-vector tensor. -/
def occupiedWords (D : PartnerFrame.Data s μ) (angular : Fin D.n → ScalarModel.BH.IdleLaw.Word →₀ ℂ) : Finset ScalarModel.BH.IdleLaw.Word :=
  Finset.univ.biUnion fun j : D.Index =>
    (angular j.1).support.biUnion fun ν => Finset.univ.image (L.encode j.2 ν)

def crosses (s : ScalarModel.BH.IdleLaw.Setting) (m : ℕ) : Prop :=
  mass s m ∈ Set.Ioc (threshold s) ((10/9 : ℝ) * threshold s)

structure Data (x : Realized c) (H : Harmonics) (F : Barrier) (d : Mesh s)
    (D : PartnerFrame.Data s μ) where
  C : ℝ
  large : 1 < C
  pairs : ℕ
  layout : Layout s pairs
  distinct : ∀ a, (layout.lineList a).Nodup
  digitPositive : ∀ j, 0 < layout.second j
  digitResolution : ∀ j,
    (layout.digitStep j : ℝ) * spacing s ∈
      Set.Icc ((r s.1)^(-1/10 : ℝ)/C) (C*(r s.1)^(-1/10 : ℝ))
  spacingPositive : 0 < spacing s
  lines : Finset ℕ
  layoutLines : ∀ a l, l ∈ layout.lineList a → l ∈ lines
  topInLines : layout.topLine ∈ lines
  highest : ∀ l ∈ lines, l ≤ layout.topLine
  bands : ∀ l ∈ lines, portBand d l ⊆ Set.Icc (bandScale s / C) (C * bandScale s)
  separated : ∀ l ∈ lines, ∀ k ∈ lines, l ≠ k →
    Disjoint (portBand d l) (portBand d k) ∧ bandScale s / C ≤ |mass s l - mass s k|
  angle : Fin D.n → ScalarModel.BH.IdleLaw.Word →₀ ℂ
  angleSupport : ∀ j ν, ν ∈ (angle j).support → layout.angularWord ν
  usedNonempty : (occupiedWords layout D angle).Nonempty
  usedLines : ∀ ν ∈ occupiedWords layout D angle, ∀ i ∈ ν.support, i.2 ∈ lines
  price : ∀ ν ∈ occupiedWords layout D angle, mass s (index ν) = d.partner
  packet : ℤ → D.Index → x.H.E
  carries : ∀ slot, PartnerFrame.Carries D x (packet slot)
  slots : ∀ a b : ℤ, a ≠ b → ∀ j k, ⟪packet a j, packet b k⟫_ℂ = 0
  expansion : ∀ slot j f, Amplitude f → ⟪x.F.expVec f, packet slot j⟫_ℂ =
    (angle j.1).sum fun ν z => z * signedOverlap layout c H d slot j.2 ν f
  support : ∀ slot j n, ∀ᵐ k ∂volume, ∀ a, x.F.wave n (packet slot j) k a ≠ 0 →
    (∀ l, a l = sc ∧ ∃ b ∈ lines, frequency c (k l) ∈ portBand d b) ∧
      ∃ l, frequency c (k l) ∈ portBand d layout.topLine
  transmission : ℕ → ℝ
  minimum : ∀ m, IsLeast ((fun ν => allTrigger F m ν s) '' ↑(occupiedWords layout D angle))
    (transmission m)
  transmissionBounds : ∀ m, crosses s m → transmission m ∈ Set.Icc 0 1

variable {x : Realized c} {H : Harmonics} {F : Barrier} {d : Mesh s} {D : PartnerFrame.Data s μ}
  (P : Data x H F d D)

abbrev Data.topLine : ℕ := P.layout.topLine
def Data.topBand : Set ℝ := portBand d P.topLine
abbrev Data.usedWords : Finset ScalarModel.BH.IdleLaw.Word := occupiedWords P.layout D P.angle

end QG.Canonical.PartnerPorts
