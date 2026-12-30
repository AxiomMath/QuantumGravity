import QG.Canonical.BlackHoles.PartnerPorts

/-! The common stationary walk with the partner above the price threshold and the actual
partner packet at the first lowering across it. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical InnerProductSpace ComplexConjugate

namespace QG.Canonical.PartnerWalk
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {g : Gates F d} {μ : Measure Mat3}
  {D : PartnerFrame.Data s μ}

abbrev Occupation := {ν : ScalarModel.BH.IdleLaw.Word // ∀ i ∈ ν.support, 0 < i.2}

def vacuumWord : Occupation := ⟨0, by simp⟩

def legal (s : ScalarModel.BH.IdleLaw.Setting) (m : ℕ) {ι : Type} : Option ι → Prop
  | none => mass s m ≤ threshold s
  | some _ => threshold s < mass s m

def crossing (s : ScalarModel.BH.IdleLaw.Setting) (m n : ℕ) : Prop :=
  threshold s < mass s m ∧ mass s n ≤ threshold s

def levelPrice (d : Mesh s) (m : ℕ) : ℝ :=
  mass s m + if threshold s < mass s m then d.partner else 0

structure Edge (d : Mesh s) where
  level : ℕ
  row : Fin (dimension d level)
  word : Occupation

def Edge.address (e : Edge d) : ScalarModel.BH.IdleLaw.Address := (e.level, e.row.val, e.word.val)

structure Address (d : Mesh s) (D : PartnerFrame.Data s μ) extends Edge d where
  partner : Option D.Index

def emptyAddress (m : ℕ) (j : Fin (dimension d m)) (a : Option D.Index) : Address d D :=
  ⟨⟨m, j, vacuumWord⟩, a⟩

def Address.price (b : Address d D) : ℝ := levelPrice d b.level + mass s (index b.word.val)

abbrev Body (x : Realized c) (K : Hilbert) (d : Mesh s) (D : PartnerFrame.Data s μ) :=
  ∀ m, Fin (dimension d m) → Option D.Index → x.H.E →L[ℂ] K.E

def atAddress (Y : Walk x H g) {K : Hilbert} (body : Body x K d D)
    (e : Address d D) (v : Y.slot.rem.E) : K.E := body e.level e.row e.partner (Y.slot.V e.word v)

def slotWord (Y : Walk x H g) (ν : ScalarModel.BH.IdleLaw.Word) (v : Y.slot.rem.E) : x.H.E :=
  if h : ∀ i ∈ ν.support, 0 < i.2 then Y.slot.V ⟨ν, h⟩ v else 0

/-- Append the partner in the actual stationary slot, with the same spectator
argument in each occupied word. Ordinary and partner bands are disjoint on the
crossing inputs. -/
def append (Y : Walk x H g) (P : PartnerPorts.Data x H F d D) (a : D.Index)
    (ν : ScalarModel.BH.IdleLaw.Word) (v : Y.slot.rem.E) : x.H.E :=
  (P.angle a.1).sum fun τ z => z •
    if a.2.1 then
      ((Real.sqrt 6 : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • slotWord Y (ν + P.layout.encode a.2 τ σ) v
    else slotWord Y (ν + P.layout.encode a.2 τ 1) v

def disjointLines (P : PartnerPorts.Data x H F d D) (ν : ScalarModel.BH.IdleLaw.Word) : Prop :=
  ∀ i ∈ ν.support, ∀ j ∈ P.lines, Disjoint (PartnerPorts.portBand d i.2) (PartnerPorts.portBand d j)

def output (Y : Walk x H g) (P : PartnerPorts.Data x H F d D)
    {K : Hilbert} (body : Body x K d D) (m : ℕ) (a : Option D.Index)
    (e : Edge d) (v : Y.slot.rem.E) : K.E :=
  if crossing s m e.level then
    match a with
    | some b => body e.level e.row none (append Y P b e.word.val v)
    | none => 0
  else body e.level e.row a (Y.slot.V e.word v)

/-- One unitary on the full occupied stationary slot, including its symmetric
reverse completion and the common spectator identity. -/
structure Contact (Y : Walk x H g) {K : Hilbert} (body : Body x K d D) (energy : Spectrum K) where
  map : Unitary K K
  coefficients : Address d D → Address d D → ℂ
  symmetric : ∀ a b, coefficients a b = coefficients b a
  charge : ∀ a b, coefficients a b ≠ 0 → a.price = b.price
  preservesEnergy : ∀ A, MeasurableSet A → Commute (unitaryOp map) (energy.P A)
  matrix : ∀ a b, legal s a.level a.partner → legal s b.level b.partner → ∀ v u,
    ⟪atAddress Y body a v, map (atAddress Y body b u)⟫_ℂ = coefficients a b * ⟪v,u⟫_ℂ
  reverse : ∀ a b, legal s a.level a.partner → legal s b.level b.partner → ∀ v u,
    ⟪atAddress Y body a v, map.symm (atAddress Y body b u)⟫_ℂ =
      conj (coefficients a b) * ⟪v,u⟫_ℂ

structure Return (d : Mesh s) where
  basis : ∀ m, Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ
  unitary : ∀ m, (basis m).conjTranspose * basis m = 1
  survival : ∀ m, Fin (dimension d m) → ℝ
  bounds : ∀ m j, survival m j ∈ Set.Icc 0 1

/-- In the same complex-congruence basis the real vacuum singular values are
replaced by `√(1 - τ + τΛ)`. -/
def Return.entry (V : Return d) (m : ℕ) (τ : ℝ) (j k : Fin (dimension d m)) : ℂ :=
  ∑ l, conj (V.basis m j l) * Real.sqrt (1 - τ + τ * V.survival m l) * conj (V.basis m k l)

def vacuumLevel (Y : Walk x H g) {K : Hilbert} (body : Body x K d D) (m : ℕ) : Submodule ℂ K.E :=
  Submodule.span ℂ (⋃ j, ⋃ a, Set.range (atAddress Y body (emptyAddress m j a)))

structure Data (Y : Walk x H g) (P : PartnerPorts.Data x H F d D) where
  K : Hilbert
  body : Body x K d D
  empty : Iso x.H K
  ground : ∀ j, body 0 j none = empty.toContinuousLinearMap
  invalid : ∀ m j a, ¬legal s m a → body m j a = 0
  isometry : ∀ m j a, legal s m a → ∀ v, ‖body m j a v‖ = ‖v‖
  separate : ∀ m n (j : Fin (dimension d m)) (k : Fin (dimension d n)) a b,
    (m,j.val,a) ≠ (n,k.val,b) → ∀ v u, ⟪body m j a v,body n k b u⟫_ℂ = 0
  dense : Dense (Submodule.span ℂ (⋃ m, ⋃ j, ⋃ a, Set.range (body m j a)) : Set K.E)
  energy : Spectrum K
  grid : ∀ m j a f, Amplitude f → ∀ t,
    energy.bounded (forward 1 t) (body m j a (x.F.expVec f)) =
      forward 1 t (levelPrice d m) • body m j a
        (x.F.expVec fun k => forward 1 t (center s (frequency c k)) • f k)
  comparison : Contact Y body energy
  physical : Contact Y body energy
  used : Set ℕ
  usedCrossings : ∀ m ∈ used, ∀ (j : Fin (dimension d m)) (e : Edge d),
    crossing s m e.level → g.C e.address (m,j.val,0) ≠ 0 → PartnerPorts.crosses s m
  portsPositive : ∀ ν ∈ P.usedWords, ∀ i ∈ ν.support, 0 < i.2
  crossingBands : ∀ m, m ∈ used ∨ mass s m ≤ threshold s →
    ∀ (j : Fin (dimension d m)) (e : Edge d), crossing s m e.level →
      g.C e.address (m,j.val,0) ≠ 0 → disjointLines P e.word.val
  normalized : ∀ (a : D.Index) (ν : Occupation), disjointLines P ν.val → ∀ v f, Amplitude f →
    ⟪x.F.expVec f, append Y P a ν.val v⟫_ℂ =
      ⟪x.F.expVec f, Y.slot.V ν v⟫_ℂ * ⟪x.F.expVec f, P.packet 0 a⟫_ℂ
  vacuumColumn : ∀ m, m ∈ used ∨ mass s m ≤ threshold s →
    ∀ (j : Fin (dimension d m)) a, legal s m a → ∀ v,
      HasSum (fun e : Edge d => g.C e.address (m,j.val,0) • output Y P body m a e v)
        (comparison.map (atAddress Y body (emptyAddress m j a) v))
  unused : ∀ m, threshold s < mass s m → m ∉ used →
    disjointLines P (PartnerPorts.mono m) ∧
    ∃ j : Fin (dimension d m), ∃ z w : ℂ, w ≠ 0 ∧ ∀ a v,
      comparison.map (atAddress Y body (emptyAddress m j (some a)) v) =
        z • atAddress Y body (emptyAddress m j (some a)) v +
          w • empty (append Y P a (PartnerPorts.mono m) v)
  coherentReturn : Return d
  originalVacuum : ∀ m, PartnerPorts.crosses s m → ∀ j k a b,
    legal s m a → legal s m b →
    comparison.coefficients (emptyAddress m j a) (emptyAddress m k b) =
      if a = b then coherentReturn.entry m 1 j k else 0
  physicalVacuum : ∀ m, PartnerPorts.crosses s m → ∀ j k a b,
    legal s m a → legal s m b →
    physical.coefficients (emptyAddress m j a) (emptyAddress m k b) =
      if a = b then coherentReturn.entry m (P.transmission m) j k else 0
  physicalNonempty : ∀ source target : Address d D, legal s source.level source.partner →
    legal s target.level target.partner → source.word.val = 0 → target.word.val ≠ 0 →
    PartnerPorts.crosses s source.level →
    physical.coefficients target source =
      Real.sqrt (P.transmission source.level) * comparison.coefficients target source
  outside : ∀ source target : Address d D, legal s source.level source.partner →
    legal s target.level target.partner → source.word.val = 0 → ¬PartnerPorts.crosses s source.level →
    physical.coefficients target source = comparison.coefficients target source
  compareVacuum : ∀ m, PartnerPorts.crosses s m → ∀ v ∈ vacuumLevel Y body m,
    ‖physical.map v - comparison.map v‖ ≤ 2 * Real.sqrt (1 - P.transmission m) * ‖v‖ ∧
    ‖physical.map.symm v - comparison.map.symm v‖ ≤ 2 * Real.sqrt (1 - P.transmission m) * ‖v‖
  Sfull : Unitary K K
  free : ∀ m j a v, Sfull (body m j a v) = body m j a (Y.S v)
  U : Unitary K K
  visit : ∀ v, U v = Sfull (comparison.map v)
  Uphys : Unitary K K
  visitPhys : ∀ v, Uphys v = Sfull (physical.map v)
  out : Unitary K x.H
  exitWave : ∀ v, Tendsto (fun n : ℕ =>
    Y.S.symm^[n] (empty.toContinuousLinearMap.adjoint (U^[n] v))) atTop (𝓝 (out v))
  outPhys : Unitary K x.H
  exitWavePhys : ∀ v, Tendsto (fun n : ℕ =>
    Y.S.symm^[n] (empty.toContinuousLinearMap.adjoint (Uphys^[n] v))) atTop (𝓝 (outPhys v))
  circle : Spectrum K
  spectral : circle.P (Set.Ico 0 (2*Real.pi)) = 1 ∧ circle.bounded cis = unitaryOp U
  circlePhys : Spectrum K
  spectralPhys : circlePhys.P (Set.Ico 0 (2*Real.pi)) = 1 ∧ circlePhys.bounded cis = unitaryOp Uphys

variable {Y : Walk x H g} {P : PartnerPorts.Data x H F d D} (W : Data Y P)

abbrev Data.C : Unitary W.K W.K := W.comparison.map
abbrev Data.Cphys : Unitary W.K W.K := W.physical.map

def Data.turnComponent (χ : ℝ → ℝ) (t : ℝ) (i : Fin 2) : Op W.K :=
  W.circle.bounded (fun u => fractional χ (t / period d) u i 0)

def Data.ongoing (χ : ℝ → ℝ) (t : ℝ) (i : Fin 2) (v : W.K.E) : W.K.E :=
  (1-projector W.empty) (W.energy.bounded (forward 1 t) (W.turnComponent χ t i v))

def Data.lastSector (χ : ℝ → ℝ) (t : ℝ) (i : Fin 3) (v : W.K.E) : x.H.E :=
  ∑ j : Fin 2, Y.emitted.bounded (fun u => lastTurn χ (t / period d) u i j)
    (W.empty.toContinuousLinearMap.adjoint (W.turnComponent χ t j v))

end QG.Canonical.PartnerWalk
