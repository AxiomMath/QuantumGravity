import QG.Canonical.BlackHoles.PortHistory
import QG.ScalarModel.BlackHoles.Relays
import QG.Canonical.BlackHoles.CompactModes

/-! Volume V · Physical frame coordinates for the three finite optical projections, relay
swaps and guarded guide counter. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Canonical.RelayBank
open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier}
  {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
  {P : Tape} {D : Receiver t L P} {E : Base x d R} {Y : Engine E}
  {T : Ports E t}

def guard (d : Mesh) (R : ℝ) := ⌈loan d.ζ R⌉₊

/-- Other occupied directions in the aperture count against the same guard. -/
def receiveAll (j cap bound others l k m : ℕ) : ℕ × ℕ × ℕ :=
  if others + l + k ≤ bound then receive j cap bound (l,k,m) else (l,k,m)

theorem overflow {j cap bound others l k m : ℕ} (h : bound < others + l + k) :
    receiveAll j cap bound others l k m = (l,k,m) := by
  simp [receiveAll, h.not_ge]

theorem counterBalance (j cap bound others l k m : ℕ) :
    let r := receiveAll j cap bound others l k m
    r.2.2 + j*k = m + j*r.2.1 := by
  dsimp [receiveAll]
  split
  · simp only [receive]
    split
    · simp only
      omega
    · rfl
  · rfl

def hop (a : PortOccupations t) (u : t.Port) (j : Fin (relays d R)) : PortOccupations t :=
  if a u j.castSucc ≤ ⌊R^6⌋₊ ∧ a u j.succ ≤ ⌊R^6⌋₊ then
    (a.write u j.castSucc (a u j.succ)).write u j.succ (a u j.castSucc)
  else a

def placed (E : Base x d R) (v : x.H.E) (a : E.internal.E) (y : E.frame.body.E) :=
  E.placed (E.kit.split.pair v (E.extras.pair a y))

def window (L : Route t) (y : ℝ) (f : Wave) : Wave :=
  let g := Bplus (fun k => L.slit.η k * f k)
  fun k => L.slit.η k *
    (∫ z in (y-0.1)*Lw d R..(y+0.1)*Lw d R, cis (-k*z)*g z)/Real.sqrt (2*Real.pi)

/-- One compact list for all occupied directions, expressed in a basis
starting with the normalized projection of the moving packet. -/
structure Opening (x : Realized c) (H : Harmonics) (L : Route t) (u : t.Port)
    (q y δ : ℝ) where
  n : ℕ
  basis : Fin n → Wave
  unit : ∀ i j, positiveBand (basis i) ∧ waveGram (basis i) (basis j) = if i = j then 1 else 0
  eigen : ∀ i, ∃ r ∈ Set.Icc (1/2:ℝ) 1, window L y (basis i) =ᵐ[volume] r • basis i
  full : ∀ f, MemLp f 2 volume → ∀ r ∈ Set.Icc (1/2:ℝ) 1,
    window L y f =ᵐ[volume] r • f → ∃ g ∈ Submodule.span ℂ (Set.range basis), f =ᵐ[volume] g
  axis : (↥d.list × Fin n) → Amp
  orthogonal : ∀ i j, Amplitude (axis i) ∧ pairAmp (axis i) (axis j) = if i = j then 1 else 0
  span : ∀ f, (∃ g ∈ Submodule.span ℂ (Set.range axis), f =ᵐ[volume] g) ↔
    ∃ g ∈ Submodule.span ℂ (Set.range fun i : ↥d.list × Fin n =>
      dilate c.length (mode H i.1.val (basis i.2))), f =ᵐ[volume] g
  active : ↥d.list × Fin n
  packet : ∃ a > (0:ℝ), axis active =ᵐ[volume] a • dilate c.length
    (mode H (t.lineAt u) (∑ j, waveGram (basis j) (projected L u q) • basis j))
  control : CompactModes.Control x δ
  frame : Columns x.H ((↥d.list × Fin n) → ℕ)
  installed : CompactModes.Installed control axis (supportedLabels x
    {p | (y-0.3)*Lw d R*c.length ≤ ‖p‖ ∧ ‖p‖ ≤ (y+0.3)*Lw d R*c.length}) frame

/-- Counter and guide spectator factors on the common internal stock. -/
structure Registers (Z : PortBank T) (U : Lines Y D) (counter : Spectrum U.other)
    (digit : ℕ → U.other.E) where
  slots : Columns Z.spectators (Fin (s₀+1))
  rest : Hilbert
  split : Split U.guides rest slots.rem
  other : Bool → Bool → PortOccupations t → Fin (s₀+1) → Iso rest U.other
  same : ∀ a b r m v z, Z.sector a b r (slots.V m (split.pair v z)) =
    U.system.pair v (other a b r m z)
  restCharge : Spectrum rest
  /-- The digit is degenerate for the actual free motion on `Lines.other`.
  All stocks and rails use the same residual free group. -/
  freeRest : ∀ q a b r m z, U.rem.bounded (forward 1 q) (other a b r m z) =
    forward 1 q (stockPrice t b r) • other a b r m (restCharge.bounded (forward 1 q) z)
  count : ∀ a b r m z, counter.P {(m.val:ℝ)} (other a b r m z) = other a b r m z
  zero : U.guides.E
  empty : ∀ u, (U.number u).P {0} zero = zero
  aux : rest.E
  initial : Z.blank = slots.V 0 (split.pair zero aux)
  digits : ∀ m, digit m.val = other false true 0 m aux
  total : Dense (Submodule.span ℂ (⋃ a, ⋃ b, ⋃ r, Set.range (Z.sector a b r)) : Set E.internal.E)

namespace Registers

variable {Z : PortBank T} {U : Lines Y D} {counter : Spectrum U.other}
  {digit : ℕ → U.other.E} (J : Registers Z U counter digit)

/-- Separate the actual guide group from the common residual motion on
every counter digit and every rail sector. -/
theorem freeSector (q : ℝ) (a b : Bool) (r : PortOccupations t) (m : Fin (s₀+1))
    (v : U.guides.E) (z : J.rest.E) :
    E.charges.bounded (forward 1 q) (Z.sector a b r (J.slots.V m (J.split.pair v z))) =
      forward 1 q (stockPrice t b r) • Z.sector a b r (J.slots.V m
        (J.split.pair (U.charge.bounded (forward 1 q) v) (J.restCharge.bounded (forward 1 q) z))) := by
  rw [J.same, U.price, J.freeRest, J.same]
  let α := forward 1 q (stockPrice t b r)
  let w := U.charge.bounded (forward 1 q) v
  let y := J.other a b r m (J.restCharge.bounded (forward 1 q) z)
  simpa [Channel.total] using (U.system.second (α • (1 : Op U.other)) w y).symm

/-- On the stock bank's spectator factor the same decomposition has no
stock phase, since that phase already appears in `PortBank.energy`. -/
theorem freeSlots (q : ℝ) (a b : Bool) (r : PortOccupations t) (m : Fin (s₀+1))
    (v : U.guides.E) (z : J.rest.E) :
    Z.spectatorCharge.bounded (forward 1 q) (J.slots.V m (J.split.pair v z)) = J.slots.V m
      (J.split.pair (U.charge.bounded (forward 1 q) v) (J.restCharge.bounded (forward 1 q) z)) := by
  have hf := J.freeSector q a b r m v z
  rw [Z.energy] at hf
  have hphase : forward 1 q (stockPrice t b r) ≠ 0 := Complex.exp_ne_zero _
  exact (Z.sector a b r).injective (smul_right_injective E.internal.E hphase hf)

end Registers

structure Guide (U : Lines Y D) (u : t.Port) (q : ℝ)
    (guide : ℕ → U.guides.E) extends Columns U.guides ℕ where
  pure : ∃ v, ∀ n, V n v = guide n
  /-- Count the remaining directions of this same guide in each
  active-mode block. The other guides are unrestricted. -/
  remainder : ℕ → Op rem
  complete : ∀ v, HasSum (fun n => remainder n v) v
  whole : ∀ n k v, (U.number u).P {((k+n : ℕ) : ℝ)} (V k v) = V k (remainder n v)
  phase : ∀ v (z : ℂ), HasSum (fun n : ℕ => (z^n / Real.sqrt n.factorial) • V n v)
    (Real.exp (‖z‖^2/2) • U.modes u (z • detuned L u q 0) (V 0 v))

def conserved (U : Lines Y D) (counter : Spectrum U.other) (s : ℝ) :=
  U.system.right.pull (counter.bounded (forward 1 s)) *
    (List.ofFn fun u : t.Port => U.system.left.pull
      ((U.number u).bounded (forward 1 (-s*t.freq u)))).prod

/-- The counter is blind to alternatives of the same total price, including
during a partial exchange and on all failed histories. -/
def counterLaw (U : Lines Y D) (counter : Spectrum U.other) : Prop :=
  (∀ u v A B, MeasurableSet A → MeasurableSet B →
    Commute ((U.number u).P A) ((U.number v).P B)) ∧
  (∀ u, (U.number u).P (Set.range (Nat.cast : ℕ → ℝ)) = 1) ∧
  (∀ s, conserved U counter s E.vacuum = E.vacuum ∧
    ∀ q, Commute (Y.stock (conserved U counter s)) (unitaryOp (Y.evolution q))) ∧
  (∀ q u v g, MemLp g 2 volume →
    let N := (U.number u).bounded (forward 1 q)
    N * unitaryOp (U.modes v g) =
      unitaryOp (U.modes v ((if u = v then cis (-q) else 1) • g)) * N)

abbrev BeltIndex (L : Route t) := ↥d.list × Fin L.light.n

def lifted {ι : Type} [Fintype ι] (A : Columns x.H (ι → ℕ))
    (h : ι → ι → ℂ) (n : ι → ℕ) (v : A.rem.E) : x.H.E :=
  ∑ j, ∑ i,
    let a := changeNumber n j (n j-1)
    let z := h i j * Real.sqrt (n j) * Real.sqrt ((a i:ℝ)+1)
    z • A.V (changeNumber a i (a i+1)) v

/-- The angular copies share the same radial optical matrix. The scalar
is paid on the entire armed space, also above the joint number cutoff. -/
structure Belt (x : Realized c) (H : Harmonics) (L : Route t) (δ : ℝ) where
  control : CompactModes.Control x δ
  frame : Columns x.H (BeltIndex L → ℕ)
  installed : CompactModes.Installed control
    (fun i : BeltIndex L => dilate c.length (mode H i.1.val (L.light.V (ket i.2))))
    (supportedLabels x {p | Lw d R*c.length/4 ≤ ‖p‖ ∧ ‖p‖ ≤ 8*Lw d R*c.length}) frame
  generator : ℝ → Op (Dits L.light.n)
  correction : ∀ q v, optical L q v (generator q v)

def Belt.entry {H : Harmonics} {δ : ℝ} (G : Belt x H L δ) (q : ℝ)
    (i j : BeltIndex L) : ℂ :=
  if i.1 = j.1 then ⟪ket i.2, G.generator q (ket j.2)⟫_ℂ else 0

def Belt.onStock {H : Harmonics} {δ : ℝ} (G : Belt x H L δ) (Z : PortBank T)
    (op : ℝ → Op E.kit.H) (q cost scale : ℝ) : Prop :=
  ∀ b r z y (n : BeltIndex L → ℕ) v,
    let put := fun a => placed E a (Z.sector true b r z) y
    let next := if (∑ i, n i) ≤ guard d R then lifted G.frame (G.entry q) n v else 0
    op q (put (G.frame.V n v)) = scale • put (next + cost • G.frame.V n v)

def sends {H : Harmonics} {u : t.Port} {q δ : ℝ}
    (A : Opening x H L u q 1 δ) (Z : PortBank T) (g : Pulse E.kit.H) : Prop :=
  ∀ a b (r : PortOccupations t) z y (n : ↥d.list × Fin A.n → ℕ) v,
    let last := Fin.last (relays d R)
    let put := fun m s => placed E (A.frame.V m v) (Z.sector a b s z) y
    let target := if (∑ i, n i) + r u last ≤ guard d R then
      put (changeNumber n A.active (r u last)) (r.write u last (n A.active))
      else put n r
    g.applied q (put n r) = target

def receives {H : Harmonics} {u : t.Port} {q δ : ℝ}
    (A : Opening x H L u q 4 δ) {Z : PortBank T} {U : Lines Y D}
    {counter : Spectrum U.other} {digit : ℕ → U.other.E}
    (J : Registers Z U counter digit) {guide : ℕ → U.guides.E}
    (G : Guide U u q guide) (g : Pulse E.kit.H) : Prop :=
  ∀ a b r z y (n : ↥d.list × Fin A.n → ℕ) v k (m : Fin (s₀+1)) h (j : ℕ),
    G.remainder j h = h →
    let put := fun e l p => placed E (A.frame.V e v)
      (Z.sector a b r (J.slots.V p (J.split.pair (G.V l h) z))) y
    let others := j + ∑ i ∈ Finset.univ.erase A.active, n i
    let s := receiveAll (t.freq u) s₀ (guard d R) others (n A.active) k m.val
    ∃ p : Fin (s₀+1), p.val = s.2.2 ∧
      g.applied q (put n k m) = put (changeNumber n A.active s.1) s.2.1 p

/-- Excess occupation in the orthogonal directions alone suffices
for bypass, even on a nonempty incoming field. -/
theorem receives.bypass {H : Harmonics} {u : t.Port} {q δ : ℝ}
    {A : Opening x H L u q 4 δ} {Z : PortBank T} {U : Lines Y D}
    {counter : Spectrum U.other} {digit : ℕ → U.other.E}
    {J : Registers Z U counter digit} {guide : ℕ → U.guides.E}
    {G : Guide U u q guide} {g : Pulse E.kit.H} (law : receives A J G g)
    (a b : Bool) (r : PortOccupations t) (z : J.rest.E) (y : E.frame.body.E)
    (n : ↥d.list × Fin A.n → ℕ) (v : A.frame.rem.E) (k : ℕ) (m : Fin (s₀+1))
    (h : G.rem.E) (j : ℕ) (hj : G.remainder j h = h) (high : guard d R < j) :
    let input := placed E (A.frame.V n v)
      (Z.sector a b r (J.slots.V m (J.split.pair (G.V k h) z))) y
    g.applied q input = input := by
  obtain ⟨p, hp, act⟩ := law a b r z y n v k m h j hj
  have out : guard d R < j + (∑ i ∈ Finset.univ.erase A.active, n i) + n A.active + k := by
    omega
  simp only [overflow out] at hp act
  have he : p = m := Fin.ext hp
  simpa only [he, changeNumber, Function.update_eq_self] using act

/-- The zero branch on a fixed block gives no pulse even halfway through. -/
def positiveSwap {K : Hilbert} (g : Pulse K) : Prop :=
  ∀ q, g.op q = (Real.pi / 2 * g.shape q) • (1 - g.applied q)

structure Contract (H : Harmonics) (Z : PortBank T) (U : Lines Y D)
    (chain : t.Port → Fin (relays d R) → Pulse E.kit.H)
    (launch read : t.Port → Pulse E.kit.H) (opticalPart : ℝ → Op E.kit.H)
    (rail : t.Port → ℕ → ℕ → E.internal.E) (counter : Spectrum U.other)
    (blank : U.other.E) (digit : ℕ → U.other.E)
    (guide : t.Port → ℝ → ℕ → U.guides.E) (C δ : ℝ) where
  registers : Registers Z U counter digit
  initial : blank = digit 0
  conservedCount : counterLaw U counter
  freeCount : ∀ u S, MeasurableSet S → ∀ q,
    Commute ((U.number u).P S) (U.charge.bounded (forward 1 q))
  emptyGuide : ∀ u q, guide u q 0 = registers.zero
  rows : ∀ u (j : Fin (relays d R + 1)) n, rail u j.val n = Z.sector true true (onePort t u j n) Z.blank
  ordered : ∀ u j k, j < k → (chain u j).last ≤ (chain u k).first
  beforeLaunch : ∀ u j, (chain u j).last ≤ (launch u).first
  afterLaunch : ∀ u, (launch u).last ≤ (read u).first
  separated : ∀ u v, u < v → (launch u).last ≤ (launch v).first ∧
    (read u).last ≤ (read v).first
  generators : ∀ u, positiveSwap (launch u) ∧ positiveSwap (read u) ∧
    ∀ j, positiveSwap (chain u j)
  exchange : ∀ u j, ∀ q ∈ Set.Icc (chain u j).first (chain u j).last,
    ∀ a b r z y v, (chain u j).applied q (placed E v (Z.sector a b r z) y) =
      placed E v (Z.sector a b (hop r u j) z) y
  sender : CompactModes.Control x δ
  receiver : CompactModes.Control x δ
  send : ∀ u, ∀ q ∈ Set.Icc (launch u).first (launch u).last,
    ∃ A : Opening x H L u q 1 δ, A.control = sender ∧ sends A Z (launch u)
  arrive : ∀ u, ∀ q ∈ Set.Icc (read u).first (read u).last,
    ∃ (A : Opening x H L u q 4 δ) (G : Guide U u q (guide u q)),
      A.control = receiver ∧ receives A registers G (read u)
  belt : Belt x H L δ
  scalar : ℝ
  positive : 0 < scalar ∧ scalar ≤ C
  ramp : ℝ → ℝ
  switch : (∀ n : ℕ, ContDiff ℝ n ramp) ∧ (∀ q, ramp q ∈ Set.Icc (0:ℝ) 1) ∧
    tsupport ramp ⊆ Set.Icc (loadTime R+2) Y.stop ∧
    ∀ u, ∀ q ∈ Set.Icc (launch u).first (read u).last, ramp q = 1
  adjusted : ∀ q, belt.onStock Z opticalPart q (scalar*guard d R*bandwidth R) (ramp q)

end QG.Canonical.RelayBank
