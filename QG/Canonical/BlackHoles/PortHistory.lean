import QG.ScalarModel.BlackHoles.Drive

/-! The common internal factors for the level controls, contact ports and relays. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate Classical

namespace QG.Canonical.BH.Driven

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier}
  {d : Mesh} {R : ℝ} {s₀ : ℕ} {E : Base x d R}

abbrev PortOccupations (t : Schedule F d R s₀) := t.Port → Fin (relays d R + 1) → ℕ

def onePort (t : Schedule F d R s₀) (u : t.Port)
    (j : Fin (relays d R + 1)) (n : ℕ) : PortOccupations t :=
  fun v k => if v = u ∧ k = j then n else 0

def PortOccupations.write {t : Schedule F d R s₀} (a : PortOccupations t)
    (u : t.Port) (j : Fin (relays d R + 1)) (n : ℕ) : PortOccupations t :=
  fun v k => if v = u ∧ k = j then n else a v k

def stockPrice (t : Schedule F d R s₀) (b : Bool) (a : PortOccupations t) : ℝ :=
  (if b then loan d.ζ R else 0) + ∑ u, ∑ j, (a u j : ℝ) * price t u

/-- Each occupation sector has the same spectator Hilbert space. The
orthogonality law is on complete configurations, including configurations
with several modes of the same frequency occupied simultaneously. -/
structure PortBank {t : Schedule F d R s₀} (T : Ports E t) where
  spectators : Hilbert
  blank : spectators.E
  blankNorm : ‖blank‖ = 1
  spectatorCharge : Spectrum spectators
  blankPrice : spectatorCharge.P {0} blank = blank
  sector : Bool → Bool → PortOccupations t → Iso spectators E.internal
  separated : ∀ a b r a' b' r' v w, (a,b,r) ≠ (a',b',r') →
    ⟪sector a b r v,sector a' b' r' w⟫_ℂ = 0
  stock : sector false true 0 blank = E.vacuum
  localColumn : ∀ u a b n, sector a b (onePort t u 0 n) blank = T.W u a b n
  energy : ∀ q a b r v, E.charges.bounded (forward 1 q) (sector a b r v) =
    forward 1 q (stockPrice t b r) • sector a b r (spectatorCharge.bounded (forward 1 q) v)

/-- Marker sections satisfying the hard-row predicate for the unshifted copy. -/
def hardRow {b : Radius} (p : Body.Calibration b) (x : Realized c)
    (first : ℕ) : Set x.H.E :=
  closure (Submodule.span ℂ {v | ∃ m ≥ first, ∃ (n : ℕ) (g : Space3 → Sector n),
    (∀ k, k ≠ n+3 → x.F.wave k v =ᵐ[volume] 0) ∧
      x.F.wave (n+3) v =ᵐ[volume]
        Body.sectionWave p x ((m:ℝ)^4) false true Set.univ g} : Set x.H.E)

/-- Fock product for disjoint mode bands. Average each fixed number split over
permutations with the normalization of the symmetric sectors in `Fock`. -/
def tensorWave {x : Realized c} (v w : x.H.E) (n : ℕ) (k : Shell n) (j : Spins n) : ℂ :=
  ∑ m : Fin (n+1),
    let a := m.val
    let b := n-a
    let eq : a+b = n := Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)
    let head := fun i : Fin a => Fin.cast eq (Fin.castAdd b i)
    let tail := fun i : Fin b => Fin.cast eq (Fin.natAdd a i)
    (Real.sqrt (n.choose a) : ℂ) / n.factorial *
      ∑ σ : Equiv.Perm (Fin n), x.F.wave a v (k ∘ σ ∘ head) (j ∘ σ ∘ head) *
        x.F.wave b w (k ∘ σ ∘ tail) (j ∘ σ ∘ tail)

abbrev LevelIndex (d : Mesh) (R : ℝ) (s₀ : ℕ) :=
  Σ s : Fin (s₀+1), Fin (D d R s.val)

/-- A certificate for the same housing used by the plan. The whole occupied
prefix lies in the hard row with a physical low-frequency Fock factor. -/
structure HousingTensor {f : Factors x} {b : Radius} {p : Body.Calibration b}
    {M : Body.Assignment f p} {C δ : ℝ} (G : Housing M d R s₀ C δ) where
  body : Hilbert
  modes : Hilbert
  FockProduct : Hilbert
  split : Split body modes FockProduct
  bodyIso : Iso body x.H
  softIso : Iso modes x.H
  product : Iso FockProduct x.H
  softSpace : Set.range softIso = {v | soft x R d.ζ v}
  disjoint : ∀ v n, ∀ᵐ k ∂volume, (∃ i : Fin n, frequency c (k i) ≤ 3*bandwidth R) →
    x.F.wave n (bodyIso v) k = 0
  tensor : ∀ v w n, x.F.wave n (product (split.pair v w)) =ᵐ[volume]
    tensorWave (bodyIso v) (softIso w) n
  level : ∀ s : Fin (s₀+1), Iso (Level d R s.val) body
  identified : ∀ s u w, product (split.pair (level s u) w) = G.V s.val u (softIso w)
  hard : ∀ (s : Fin (s₀+1)) u w, G.V s.val u (softIso w) ∈ hardRow p x M.first
  softVacuum : modes.E
  vacuum : softIso softVacuum = x.o
  physicalVacuum : x.J (softIso softVacuum) = x.o
  energy : Op modes
  ordinaryEnergy : ∀ v, Graph x.F.energy.operator (softIso v) (c.mass • softIso (energy v))
  resonance : ∀ (N : ℕ) (r : Fin N → LevelIndex d R s₀) (v : Fin N → modes.E),
    let input := ∑ i, x.J (G.V (r i).1.val (ket (r i).2) (softIso (v i)))
    let target := ∑ i, x.J (raised d R (r i).1.val •
      G.V (r i).1.val (ket (r i).2) (softIso (v i)) +
      G.V (r i).1.val (ket (r i).2) (softIso (energy (v i))))
    ∃ y, Graph G.energy.operator input y ∧ ‖y-target‖ ≤ δ*‖input‖

variable {f : Factors x} {rad : Radius} {p : Body.Calibration rad}
  {M : Body.Assignment f p} {C δ : ℝ} {G : Housing M d R s₀ C δ}
  {t : Schedule F d R s₀} {T : Ports E t}

def parked (d : Mesh) (R : ℝ) (s₀ : ℕ) : LevelIndex d R s₀ :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, by simp [zeroLevel]⟩⟩

def loanUp (d : Mesh) (R : ℝ) (s : Option (LevelIndex d R s₀)) : Bool :=
  match s with
  | none => true
  | some r => decide (loan d.ζ R < massLevel d R r.1.val)

/-- A physical product in the occupied or empty field sector, including every
contact/relay occupation, the ancillary outputs and the rotor spectator. -/
structure JointColumn (H : HousingTensor G) (P : PortBank T) where
  level : Option (LevelIndex d R s₀)
  armed : Bool
  number : PortOccupations t
  soft : H.modes.E
  rest : P.spectators.E
  rotor : E.frame.body.E

variable {H : HousingTensor G} {P : PortBank T}

def JointColumn.field (a : JointColumn H P) : x.H.E :=
  match a.level with
  | none => x.J (H.softIso a.soft)
  | some r => x.J (G.V r.1.val (ket r.2) (H.softIso a.soft))

def JointColumn.vector (a : JointColumn H P) : E.kit.H.E :=
  E.placed (E.kit.split.pair a.field (E.extras.pair
    (P.sector a.armed (loanUp d R a.level) a.number a.rest) a.rotor))

def JointColumn.pinTarget (a : JointColumn H P) : E.kit.H.E :=
  E.placed (E.kit.split.pair (G.correction a.field) (E.extras.pair
    (P.sector a.armed (loanUp d R a.level) a.number a.rest) a.rotor))

def JointColumn.mixed (u : t.Port) (z : Draw t) (a : JointColumn H P) : E.kit.H.E :=
  match a.level with
  | none => a.vector
  | some r => if a.armed then
      ∑ k, mixer t u z r.1.val k r.2 • ({a with level := some ⟨r.1, k⟩}).vector
    else a.vector

def JointColumn.emitted (u : t.Port) (z : Draw t) (a : JointColumn H P) : E.kit.H.E :=
  match a.level with
  | none => a.vector
  | some r =>
    let m := a.number u 0
    let total := r.1.val + t.freq u*m
    if a.armed ∧ total ≤ s₀ then
      ∑ k ∈ Finset.range (s₀+1),
        let s := total-t.freq u*k
        if hs : s < s₀+1 then
          if hr : r.2.val < D d R s then
            let b := {a with number := a.number.write u 0 k}
            (contact t u r.1.val r.2.val m k * ScalarModel.BH.Driven.phase t u z k) •
              ({b with level := some ⟨⟨s, hs⟩, ⟨r.2.val, hr⟩⟩}).vector
          else 0
        else 0
    else a.vector

def JointColumn.armedVector (a : JointColumn H P) : E.kit.H.E :=
  if a.level.isSome then ({a with armed := !a.armed}).vector else a.vector

def JointColumn.returned (a : JointColumn H P) : E.kit.H.E :=
  if a.armed then
    match a.level with
    | none => ({a with level := some (parked d R s₀)}).vector
    | some s => if s = parked d R s₀ then ({a with level := none}).vector else a.vector
  else a.vector

/-- Applied operator estimate on the span of the actual product columns.
The same error budget holds for arbitrary earlier records and coherent sums. -/
def JointColumn.applied (H : HousingTensor G) (P : PortBank T) (g : Pulse E.kit.H)
    (target : JointColumn H P → E.kit.H.E) (δ : ℝ) : Prop :=
  ∀ q ∈ Set.Icc g.first g.last, ∀ (N : ℕ) (a : Fin N → JointColumn H P),
    ∀ α : Fin N → ℂ,
      let input := ∑ i, α i • (a i).vector
      ‖g.applied q input - ∑ i, α i • target (a i)‖ ≤ δ*‖input‖

open scoped ContDiff in
def InstalledPin (H : HousingTensor G) (P : PortBank T) (reset : Pulse E.kit.H)
    (stop : ℝ) (pin : ℝ → Op E.kit.H) : Prop :=
  ∃ scale : ℝ → ℝ, ContDiff ℝ ∞ scale ∧
    (∀ q, scale q ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ pin q ∧ ‖pin q‖ ≤ C*(loan d.ζ R)^(-3/2:ℝ)) ∧
    (∀ q ∈ Set.Icc (loadTime R+2) reset.last, scale q = 1) ∧
    AntitoneOn scale (Set.Ici reset.last) ∧
    (∀ q ≥ stop, pin q = 0 ∧ scale q = 0) ∧
    ∀ q (N : ℕ) (a : Fin N → JointColumn H P) (α : Fin N → ℂ),
      let input := ∑ i, α i • (a i).vector
      let target := ∑ i, if (a i).level.isSome then α i • (a i).pinTarget else 0
      ‖pin q input - scale q • target‖ ≤ δ*‖input‖

def ArmingProjection (P : PortBank T) (armed : Op E.kit.H) : Prop :=
  Body.project armed ∧ ∀ a b n v w g,
    let input := E.placed (E.kit.split.pair v (E.extras.pair (P.sector a b n w) g))
    armed input = if a then input else 0

theorem PortOccupations.write_other {a : PortOccupations t} {u v : t.Port}
    {j k : Fin (relays d R + 1)} (n : ℕ) (h : (v,k) ≠ (u,j)) :
    a.write u j n v k = a v k := by
  unfold PortOccupations.write
  split
  · next hv => exact (h (Prod.ext hv.1 hv.2)).elim
  · rfl

theorem PortOccupations.write_here (a : PortOccupations t) (u : t.Port)
    (j : Fin (relays d R + 1)) (n : ℕ) : a.write u j n u j = n := by
  simp [PortOccupations.write]

end QG.Canonical.BH.Driven
