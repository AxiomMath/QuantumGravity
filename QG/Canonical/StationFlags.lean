import QG.Canonical.StationRows

/-! Volume III · Moving flag and calibration. The central quadratic, sharp calibration and
physical battery use the same oscillator exchange. Energies of the flag are in units of
`ℏ/L`. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace QG.Canonical.StationFlags
open ScalarModel ScalarModel.Shares

variable {c : Constants} {x : Realized c} {w : Field x}
variable {ι Key : Type} [Fintype ι]

abbrev AxisIndex (ι : Type) := ι × Bool

def axis (T : OscFrame w ι) (j : AxisIndex ι) : Amp := if j.2 then T.p j.1 else T.q j.1

def symplecticMatrix (ι : Type) : Matrix (AxisIndex ι) (AxisIndex ι) ℝ :=
  fun i j => if i.1 = j.1 ∧ i.2 ≠ j.2 then if i.2 then -1 else 1 else 0

def symplecticAdjoint {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix (AxisIndex α) (AxisIndex β) ℝ) : Matrix (AxisIndex β) (AxisIndex α) ℝ :=
  -symplecticMatrix β * A.transpose * symplecticMatrix α

/-- Identify the installed exchange with its sharp comparison in the
ordinary returned frame. Only the chosen group moves. The test on the
whole equipment algebra keeps its program, levels and old memories. -/
structure Return (P : Apparatus x) (T : OscFrame w ι) (I : Finset ι)
    (G : ℝ → AxisIndex {i // i ∈ I} → Amp) where
  identify : Unitary P.H P.H
  equipment : ∀ B, pullOp identify (P.split.right.pull B) = P.split.right.pull B
  axes : ∀ (j : AxisIndex {i // i ∈ I}) t, pullOp identify (P.split.left.pull
    (unitaryOp (w.W ((t : ℝ) • axis T (j.1.val,j.2))))) =
      P.split.left.pull (unitaryOp (x.F.D (t • G 0 j)))

/-- Quadratic at zero of the returned frame. `initial` and `velocity` are
coordinates in the same canonical frame, in scaled time. -/
structure Central (P : Apparatus x) (G : ℝ → AxisIndex ι → Amp) where
  modes : ℕ
  ambient : AxisIndex (Fin modes) → Amp
  symplectic : Shift (fun i => ambient (i,false)) (fun i => ambient (i,true))
  position : Matrix (AxisIndex (Fin modes)) (AxisIndex ι) ℝ
  velocity : Matrix (AxisIndex (Fin modes)) (AxisIndex ι) ℝ
  central : ∀ j, G 0 j =ᵐ[volume] ∑ i, position i j • ambient i
  derivative : ∀ j, L2Limit (𝓝[≠] (0 : ℝ))
    (fun s => s⁻¹ • (G s j - G 0 j)) (∑ i, velocity i j • ambient i)
  field : AxisIndex (Fin modes) → Spectrum P.H
  weyl : ∀ i t, (field i).bounded (fun r => cis (t*r)) =
    P.split.left.pull (unitaryOp (x.F.D ((Real.sqrt 2*t) • ambient i)))
  onProduct : ∀ i (a : x.H.E) (b : P.equipment.E) v,
    Graph (w.freeΦ ((Real.sqrt 2) • ambient i)).operator a v →
    Graph (field i).operator (P.split.pair a b) (P.split.pair v b)

def Central.coefficient {P : Apparatus x} {G : ℝ → AxisIndex ι → Amp} (Q : Central (w := w) P G) :=
  let A := Q.position
  let D := Q.velocity
  let A' := symplecticAdjoint A
  let K := D*A' - A*symplecticAdjoint D - A*(A'*D)*A'
  (1/4:ℝ) • (K * (-symplecticMatrix (Fin Q.modes)))

/-- Read the quadratic form through the vectors obtained by applying its
actual physical quadratures. Symmetrized second moments give the real part. -/
def Central.mean {P : Apparatus x} {G : ℝ → AxisIndex ι → Amp} (Q : Central (w := w) P G)
    (v : P.H.E) (μ : ℝ) : Prop :=
  ∃ z : AxisIndex (Fin Q.modes) → P.H.E, (∀ i, Graph (Q.field i).operator v (z i)) ∧
    μ = ∑ i, ∑ j, Q.coefficient i j * (⟪z i,z j⟫_ℂ).re

/-- Uncut sharp exchange at the central axes. It exchanges exactly the
listed ports and toggles their flag while preserving all other columns. -/
def Sharp (P : Apparatus x) (T : OscFrame w ι)
    (R : Columns P.equipment ((ι → ℕ) × (Key → Bool))) (I : Finset ι) (key : Key)
    (F : Unitary P.H P.H) : Prop :=
  ∀ a b y v u, F (P.split.pair (T.V a v) (R.V (b,y) u)) =
    P.split.pair (T.V (maskReplace a b I) v)
      (R.V (maskReplace b a I, Function.update y key (!y key)) u)

/-- Exact common letter moments on the installed register, with cross
matrix elements between any two logical inputs. -/
structure LetterMoments {H : Hilbert} {N : ℕ} {k : Scale N}
    (R : Columns H (RegisterIndex k)) (encode : Iso k.Message H) where
  quad : AxisIndex k.Ports → Spectrum H
  ladder : ∀ j a y v,
    let plus := Real.sqrt ((a j.1 : ℝ)+1) • R.V (changeNumber a j.1 (a j.1+1),y) v
    let minus := Real.sqrt (a j.1) • R.V (changeNumber a j.1 (a j.1-1),y) v
    Graph (quad j).operator (R.V (a,y) v) (if j.2 then Complex.I • (plus-minus) else plus+minus)
  common : ∀ u v : k.Message.E, ∃ p q : AxisIndex k.Ports → H.E,
    (∀ i, Graph (quad i).operator (encode u) (p i) ∧ Graph (quad i).operator (encode v) (q i)) ∧
    (∀ i, ⟪encode u,q i⟫_ℂ = 0) ∧
    ∀ i j, (⟪p i,q j⟫_ℂ + ⟪p j,q i⟫_ℂ)/2 =
      if i = j then (2*(k.level : ℂ)+1) * ⟪u,v⟫_ℂ else 0

/-- The physical flag motion and generator graph agree on an occupied
level. The numerical level uses the scale of the pulse, not physical time. -/
structure Level {H : Hilbert} (A : Spectrum H) (L e : ℝ) where
  vector : H.E
  unit : ‖vector‖ = 1
  nonnegative : 0 ≤ e
  graph : Graph A.operator vector ((c.hbar/L*e) • vector)
  phase : ∀ t, A.bounded (forward c.hbar t) vector = cis (-t*e/L) • vector

/-- The charge factor is a factor of the actual free equipment, and its
indicator reads the same flag as the physical number columns. -/
structure Flag (P : Apparatus x) (R : Columns P.equipment ((ι → ℕ) × (Key → Bool)))
    (key : Key) (L : ℝ) where
  charge : Hilbert
  remaining : Hilbert
  split : Split charge remaining P.equipment
  spectrum : Spectrum charge
  others : Spectrum remaining
  free : ∀ t u v, P.A.bounded (forward c.hbar t) (split.pair u v) =
    split.pair (spectrum.bounded (forward c.hbar t) u) (others.bounded (forward c.hbar t) v)
  on : Op charge
  reads : ∀ n y u, split.left.pull on (R.V (n,y) u) = if y key then R.V (n,y) u else 0
  readable : ∀ t, Commute (unitaryOp (P.free t)) (P.split.right.pull (split.left.pull on))
  incomingEnergy : ℝ
  incoming : Level (c := c) spectrum L incomingEnergy
  incomingRead : on incoming.vector = incoming.vector

structure Exit {P : Apparatus x} {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))}
    {key : Key} {L : ℝ} (F : Flag P R key L) where
  energy : ℝ
  level : Level (c := c) F.spectrum L energy
  read : F.on level.vector = 0

def pointer {H : Hilbert} (v : H.E) : Op H := InnerProductSpace.rankOne ℂ v v

def holds {P : Apparatus x} {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))}
    {key : Key} {L : ℝ} (F : Flag P R key L) (e : F.charge.E) (v : P.H.E) : Prop :=
  P.split.right.pull (F.split.left.pull (pointer e)) v = v

/-- These are the actual matrix blocks of a physical flip on its incoming
and final flag levels. A number-cut exit may vanish. -/
structure ChangesLevel {P : Apparatus x} {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))}
    {key : Key} {L : ℝ} (F : Flag P R key L) (E : Exit F) (V : Op P.H) : Prop where
  toFinal : ∀ v, holds F F.incoming.vector v → holds F E.level.vector (V v)
  toIncoming : ∀ v, holds F E.level.vector v → holds F F.incoming.vector (V v)

/-- Program changes only the flag's final level. The same retuning applies
to the sharp and compressed exchanges on the physical apparatus. -/
structure ProgramFlip (P : Apparatus x) (R : Columns P.equipment ((ι → ℕ) × (Key → Bool)))
    {key : Key} {L : ℝ} (F : Flag P R key L)
    (sharp : Unitary P.H P.H) (cut program : Op P.H) where
  out : Exit F
  nominal : Exit F
  rotation : Unitary F.charge F.charge
  rotationIncoming : rotation F.incoming.vector = F.incoming.vector
  rotationFinal : rotation nominal.level.vector = out.level.vector
  rotationRead : Commute (unitaryOp rotation) F.on
  tune : Unitary P.H P.H
  action : ∀ a u v, tune (P.split.pair a (F.split.pair u v)) =
    P.split.pair a (F.split.pair (rotation u) v)
  incoming : ∀ v, holds F F.incoming.vector v → tune v = v
  onColumns : ∃ U : Bool → Unitary R.rem R.rem, ∀ v a y u,
    tune (P.split.pair v (R.V (a,y) u)) = P.split.pair v (R.V (a,y) (U (y key) u))
  nominalLevels : ChangesLevel F nominal (unitaryOp sharp)
  earlier : ∀ k ≠ key, ∀ B : Op P.equipment,
    (∀ a y v, B (R.V (a,y) v) = if y k then R.V (a,y) v else 0) →
    Commute (unitaryOp tune) (P.split.right.pull B)
  cutLaw : program = pullOp tune.symm cut
  sharpLevels : ChangesLevel F out (pullOp tune.symm (unitaryOp sharp))
  cutLevels : ChangesLevel F out program

def ProgramFlip.sharpMap {P : Apparatus x}
    {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))} {key : Key} {L : ℝ}
    {F : Flag P R key L} {sharp : Unitary P.H P.H} {cut program : Op P.H}
    (D : ProgramFlip P R F sharp cut program) : Op P.H :=
  pullOp D.tune.symm (unitaryOp sharp)

/-- The computational central mean on a chart with an unchanged idle. -/
structure Central.Idle {P : Apparatus x} {G : ℝ → AxisIndex ι → Amp} (Q : Central (w := w) P G)
    {H J : Hilbert} (S : Split P.H H J) where
  field : AxisIndex (Fin Q.modes) → Spectrum J
  weyl : ∀ i t, (field i).bounded (fun r => cis (t*r)) =
    S.left.pull ((Q.field i).bounded (fun r => cis (t*r)))
  onPair : ∀ i a b z, Graph (Q.field i).operator a z →
    Graph (field i).operator (S.pair a b) (S.pair z b)

def Central.Idle.mean {P : Apparatus x} {G : ℝ → AxisIndex ι → Amp} {Q : Central (w := w) P G}
    {H J : Hilbert} {S : Split P.H H J} (K : Q.Idle S) (v : J.E) (μ : ℝ) : Prop :=
  ∃ z : AxisIndex (Fin Q.modes) → J.E, (∀ i, Graph (K.field i).operator v (z i)) ∧
    μ = ∑ i, ∑ j, Q.coefficient i j * (⟪z i,z j⟫_ℂ).re

omit [Fintype ι] in
/-- The actual free evolution on a physical flag level factors through its
charge eigenphase even when spectator equipment evolves. -/
theorem Flag.freeLevel {P : Apparatus x} {R : Columns P.equipment ((ι → ℕ) × (Key → Bool))}
    {key : Key} {L e : ℝ} (F : Flag P R key L) (B : Level (c := c) F.spectrum L e)
    (t : ℝ) (u : x.H.E) (v : F.remaining.E) :
    P.free t (P.split.pair u (F.split.pair B.vector v)) =
      P.split.pair (x.wait t u) (F.split.pair (cis (-t*e/L) • B.vector)
        (F.others.bounded (forward c.hbar t) v)) := by
  rw [P.action, F.free, B.phase]

end QG.Canonical.StationFlags
