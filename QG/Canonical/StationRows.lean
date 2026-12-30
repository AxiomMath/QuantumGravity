import QG.ScalarModel.Collections

/-! Volume III · The write occupies selected mixed columns. A receiver exchanges the entire
supported rows and the decoder acts on the requested sublist. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Canonical.StationRows
open ScalarModel ScalarModel.Shares

variable {N : ℕ}

structure Layout (k : Scale N) where
  rows : ℕ
  larger : k.rows < rows
  select : Fin k.rows ↪ Fin rows
  mixing : Fin k.s → Fin 5 → Matrix (Fin rows) (Fin rows) ℝ
  orthogonal : ∀ j d, Matrix.transpose (mixing j d) * mixing j d = 1

abbrev Group (k : Scale N) (m : ℕ) := Fin k.s × Fin 5 × Fin m

variable {k : Scale N} (A : Layout k)

abbrev Layout.Ports := (Fin A.rows × Fin k.cols) × Fin k.s × Fin 5
abbrev Layout.Keys := Fin k.s × Option (Fin 5 × Fin A.rows)
abbrev RegisterIndex := (A.Ports → ℕ) × (A.Keys → Bool)

def Layout.group (g : Group k A.rows) : Finset A.Ports :=
  Finset.univ.filter fun i => i.2.1 = g.1 ∧ i.2.2 = g.2.1 ∧ i.1.1 = g.2.2

@[simp] theorem Layout.mem_group (i : A.Ports) (g : Group k A.rows) :
    i ∈ A.group g ↔ i.2.1 = g.1 ∧ i.2.2 = g.2.1 ∧ i.1.1 = g.2.2 := by
  simp [Layout.group]

def Layout.writtenPort (i : k.Ports) : A.Ports :=
  ((A.select i.1.1, i.1.2), i.2)

def Layout.inMask (M : Mask) (i : A.Ports) : Prop := i.2.2 ∈ M

/-- The passive matrix mixes radial cells at fixed angular column, band
and disk. The same coefficients act on both canonical members. -/
def Layout.selected {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (f : A.Ports → E) (i : k.Ports) : E :=
  ∑ r, A.mixing i.2.1 i.2.2 r (A.select i.1.1) • f ((r,i.1.2),i.2)

variable {c : Constants} {x : Realized c} {w : Field x}

def exchangeCut (P : Apparatus x) (T : OscFrame w A.Ports)
    (R : Columns P.equipment (RegisterIndex A)) (I : Finset A.Ports)
    (flag : A.Keys) (K : ℕ) (V : Op P.H) : Prop :=
  IsSelfAdjoint V ∧ ‖V‖ ≤ 1 ∧ ∀ a b y v u,
    let r := P.split.pair (T.V a v) (R.V (b,y) u)
    let a' := maskReplace a b I
    let b' := maskReplace b a I
    let y' := Function.update y flag (!y flag)
    V r = if (∑ j ∈ I, a j) ≤ K ∧ (∑ j ∈ I, b j) ≤ K
      then P.split.pair (T.V a' v) (R.V (b',y') u) else 0

def startsReady (P : Apparatus x) (ports : Columns P.equipment (RegisterIndex A))
    (ρ : State P.equipment) : Prop :=
  ∃ v : ports.rem.E, ‖v‖ = 1 ∧
    ∀ B, ρ.read B = ev (ports.V (0,fun _ => true) v) B

/-- The transpose acts only on disks used by the decoder. At a cell it
fixes all angular, band and disk labels. -/
def Layout.unmixCoeff (M : Mask) (i j : A.Ports) : ℝ :=
  if i.2.2 ∈ M then
    if i.1.2 = j.1.2 ∧ i.2 = j.2 then A.mixing i.2.1 i.2.2 j.1.1 i.1.1 else 0
  else if i = j then 1 else 0

/-- The passive unmixing fixes every vacuum column, every flag and the
multiplicity. Its creation-operator identity is tested in all number
columns, including the unselected ones. -/
def PassiveUndo {B : Hilbert} (R : Columns B (RegisterIndex A)) (M : Mask)
    (U : Unitary B B) : Prop :=
  (∀ y v, U (R.V (0,y) v) = R.V (0,y) v) ∧
  ∀ j a b y z (u v : R.rem.E),
    ⟪R.V (b,z) v, U (Real.sqrt ((a j : ℝ)+1) • R.V (changeNumber a j (a j+1),y) u)⟫_ℂ =
      ∑ i : A.Ports, (A.unmixCoeff M i j : ℂ) * (Real.sqrt (b i) : ℂ) *
        ⟪R.V (changeNumber b i (b i-1),z) v, U (R.V (a,y) u)⟫_ℂ

/-- Total joint collection retaining the actual final field and old ports.
`blocks` is the expectation pullback obtained by inserting these operators
in the actual chronological branches. -/
def retained {H B F O J G : Hilbert} (split : Split B G J) (others : Split F O G)
    (Φ : Pull H J) (blocks : Op B → Op F → Op O → Op H) : Prop :=
  IsChannel Φ ∧ ∀ B Y E,
    Φ (split.left.pull B * split.right.pull (others.left.pull Y * others.right.pull E)) =
      blocks B Y E

def liftAlgebra {B G J : Hilbert} (split : Split B G J) (M : Algebra B) : Algebra J :=
  generated (split.left.pull '' M)

abbrev Logical (k : Scale N) := Register (k.Places → String k.s)

variable {C₅ : Encoder}

def boundedErrors (e : k.Places → Fin k.s → Fin 4) : Prop :=
  (Finset.univ.filter fun j => ∃ p, e p j ≠ 0).card ≤ k.s/80

def corrupted (E : Code k C₅) (e : k.Places → Fin k.s → Fin 4) (i : k.Data) :
    (Logical k).E :=
  ∑ a : k.Places → String k.s,
    (∏ p : k.Places, ⟪ket (a p), operator (e p) (E.outer (ket (i p)))⟫_ℂ) • ket a

/-- The outer code's correctable span contains the codewords and errors on
one common set of at most `s/80` bands across all positions. Products of these Pauli operators
span the allowed errors before the one outer syndrome correction. -/
def correctable (E : Code k C₅) : Submodule ℂ (Logical k).E :=
  Submodule.span ℂ {v | ∃ (e : k.Places → Fin k.s → Fin 4) (i : k.Data),
    boundedErrors e ∧ v = corrupted E e i}

theorem corrupted_mem (E : Code k C₅) {e : k.Places → Fin k.s → Fin 4}
    (h : boundedErrors e) (i : k.Data) : corrupted E e i ∈ correctable E :=
  Submodule.subset_span ⟨e, i, h, rfl⟩

/-- The actual final flag lies in the decoder environment and reports the
complement of the correctable subspace of the outer input. The branch on
that complement uses one fixed message state. -/
structure Checked (E : Code k C₅) (B : Hilbert) where
  residual : Hilbert
  input : Hilbert
  pre : Split (Logical k) residual input
  read : Iso B input
  inner : Channel B (Logical k)
  marginal : ∀ X, inner.pull X = isometry read (pre.left.pull X)
  syndrome : Hilbert
  corrected : Hilbert
  code : Split k.Message syndrome corrected
  outer : Iso (Logical k) corrected
  corrects : ∀ e, boundedErrors e → ∃ y : syndrome.E,
    ∀ i, outer (corrupted E e i) = code.pair (ket i) y
  project : Op (Logical k)
  selfAdjoint : IsSelfAdjoint project
  idempotent : project * project = project
  range : Set.range project = (correctable E : Set (Logical k).E)
  flag : Op syndrome
  flagProjection : IsSelfAdjoint flag ∧ flag * flag = flag
  tested : isometry outer (code.right.pull flag) = 1 - project
  replacement : ∃ σ : State k.Message, ∀ X,
    (1-project) * isometry outer (code.left.pull X) * (1-project) =
      σ.read X • (1-project)
  output : Hilbert
  post : Split corrected residual output
  correction : Iso input output
  acts : ProductAction pre post (isometry outer) (identityOp residual) (isometry correction)
  waste : Hilbert
  retained : Split syndrome residual waste
  split : Split k.Message waste output
  regroup : ∀ X Y Z,
    split.left.pull X * split.right.pull (retained.left.pull Y * retained.right.pull Z) =
      post.left.pull (code.left.pull X * code.right.pull Y) * post.right.pull Z

variable {E : Code k C₅} {B : Hilbert} (D : Checked E B)

def Checked.run : Pull B D.output := isometry D.read ∘ isometry D.correction

def Checked.failure : Op D.waste := D.retained.left.pull D.flag

def Checked.message : Pull B k.Message := D.run ∘ D.split.left.pull

def Checked.failed : Op B := D.run (D.split.right.pull D.failure)

theorem Checked.logical (X : Op D.corrected) :
    D.run (D.post.left.pull X) = D.inner.pull (isometry D.outer X) := by
  have h := D.acts.2.2.2 X 1
  simp only [identityOp, id_eq, Channel.total, mul_one] at h
  rw [D.marginal, Checked.run, Function.comp_apply, h]

theorem Checked.failed_eq :
    D.failed = D.inner.pull (1-D.project) := by
  have h := D.regroup 1 D.flag 1
  simp only [Channel.total, mul_one, one_mul] at h
  rw [Checked.failed, Checked.failure, h, D.logical, D.tested]

theorem Checked.message_eq (X : Op k.Message) :
    D.message X = D.inner.pull (isometry D.outer (D.code.left.pull X)) := by
  have h := D.regroup X 1 1
  simp only [Channel.total, mul_one] at h
  rw [Checked.message, Function.comp_apply, h, D.logical]

theorem Checked.remaining (X : Op D.residual) :
    D.run (D.split.right.pull (D.retained.right.pull X)) = isometry D.read (D.pre.right.pull X) := by
  have h := D.regroup 1 1 X
  simp only [Channel.total, one_mul] at h
  have he := D.acts.2.2.2 1 X
  obtain ⟨T, hT⟩ := D.acts.1
  simp only [identityOp, id_eq, Channel.total, hT, one_mul] at he
  rw [h, Checked.run, Function.comp_apply, he]

/-- The pre-decoding operator representing a retained on/off flag. -/
def Flag {B : Hilbert} (R : Columns B (RegisterIndex A)) (key : A.Keys) (X : Op B) : Prop :=
  ∀ a y v, X (R.V (a,y) v) = if y key then R.V (a,y) v else 0

abbrev Missing (k : Scale N) (Q : Mask) :=
  k.Places → Fin k.s → {d : Fin 5 // d ∉ Q} → Bit

/-- The exact three-share decoder on the aligned letter planes, after
the radial undo. The unselected occupations and the multiplicity can
start in any number column and unit vector. The sum over the two absent
shares is the matrix of their partial trace. -/
def InnerReads {B H : Hilbert} {I : Type} [Fintype I] (C₅ : Encoder)
    (ports : Columns B (RegisterIndex A)) (record : Split (Register I) B H)
    (Q : Mask) (decode : Channel H (Logical k)) : Prop :=
  ∀ (r : I) (y : A.Keys → Bool) (rest : A.Ports → ℕ) (v : ports.rem.E),
    ‖v‖ = 1 →
    (∀ p : k.Places, ∀ j : Fin k.s, ∀ d ∈ Q, y (j, some (d, A.select p.1)) = false) →
    ∃ col : (k.Places → String k.s) → Missing k Q → H.E,
      (∀ i m r' a z u,
        ⟪record.pair (ket r') (ports.V (a,z) u), col i m⟫_ℂ =
          if r' = r ∧ z = y ∧
              (∀ j, (¬∃ i : k.Ports, i.2.2 ∈ Q ∧ A.writtenPort i = j) → a j = rest j) then
            ⟪u,v⟫_ℂ * ∑ bits : k.Codewords,
              if ∀ p j (d : {d : Fin 5 // d ∉ Q}), bits (p,j,d.val) = m p j d then
                (∏ p : k.Places, ∏ j : Fin k.s,
                  ⟪ket (fun d => bits (p,j,d)), C₅ (ket (i p j))⟫_ℂ) *
                ∏ j ∈ Finset.univ.filter (fun j : k.Ports => j.2.2 ∈ Q),
                  (letterCoeff k.level (bits j) (a (A.writtenPort j)) : ℂ)
              else 0
          else 0) ∧
      ∀ i i' X, (∑ m, ⟪col i m, decode.pull X (col i' m)⟫_ℂ) =
        ⟪ket i, X (ket i')⟫_ℂ

/-- The inner reading, outer correction and separate flag share a single
output of the local decoder. `kept` includes the raw indicators and the
observables of the untouched memories. -/
structure LocalRead {B H : Hilbert} {I : Type} [Fintype I] (E : Code k C₅)
    (ports : Columns B (RegisterIndex A)) (record : Split (Register I) B H)
    (Q : Mask) (access kept : Algebra H) where
  undo : Unitary B B
  passive : PassiveUndo A ports Q undo
  checked : Checked E H
  innerAligned : InnerReads A C₅ ports record Q checked.inner
  memory : Channel checked.residual H
  preserves : ∀ X ∈ kept,
    oneKraus (record.right.pull (unitaryOp undo))
      (isometry checked.read (checked.pre.right.pull (memory.pull X))) = X
  messageAccess : Accessible access
    (oneKraus (record.right.pull (unitaryOp undo)) ∘ checked.message)
  failureAccess :
    oneKraus (record.right.pull (unitaryOp undo)) checked.failed ∈ access

def LocalRead.run {B H : Hilbert} {I : Type} [Fintype I] {E : Code k C₅}
    {ports : Columns B (RegisterIndex A)} {record : Split (Register I) B H}
    {Q : Mask} {access kept : Algebra H} (D : LocalRead A E ports record Q access kept) :
    Pull H D.checked.output :=
  oneKraus (record.right.pull (unitaryOp D.undo)) ∘ D.checked.run

theorem LocalRead.recovered {B H : Hilbert} {I : Type} [Fintype I] {E : Code k C₅}
    {ports : Columns B (RegisterIndex A)} {record : Split (Register I) B H}
    {Q : Mask} {access kept : Algebra H} (R : LocalRead A E ports record Q access kept)
    (X : Op H) (h : X ∈ kept) :
    R.run A (R.checked.split.right.pull (R.checked.retained.right.pull (R.memory.pull X))) = X := by
  rw [LocalRead.run, Function.comp_apply, R.checked.remaining]
  exact R.preserves X h

def LocalRead.success {B H : Hilbert} {I : Type} [Fintype I] {E : Code k C₅}
    {ports : Columns B (RegisterIndex A)} {record : Split (Register I) B H}
    {Q : Mask} {access kept : Algebra H} (D : LocalRead A E ports record Q access kept) :
    Pull H k.Message :=
  fun X => D.run A (D.checked.split.left.pull X * D.checked.split.right.pull (1-D.checked.failure))

/-- The final split retains the actual chronological remainder and the
local decoder's waste, including its syndrome and all earlier flags. -/
def decodedTrial {B H G J : Hilbert} {I : Type} [Fintype I] {E : Code k C₅}
    {ports : Columns B (RegisterIndex A)} {record : Split (Register I) B H}
    {Q : Mask} {access kept : Algebra H} (D : LocalRead A E ports record Q access kept)
    (raw : Split H G J) (Φ : Pull k.Message J) (δ : ℝ) : Prop :=
  ∃ (F J' : Hilbert) (output : Split D.checked.output G J')
    (env : Split D.checked.waste G F) (finished : Split k.Message F J') (U : Pull J J')
    (decoder : Channel J k.Message),
    ProductAction raw output (D.run A) (identityOp G) U ∧
    (∀ X Y Z, finished.left.pull X * finished.right.pull (env.left.pull Y * env.right.pull Z) =
      output.left.pull (D.checked.split.left.pull X * D.checked.split.right.pull Y) *
        output.right.pull Z) ∧
    (∀ X, decoder.pull X = raw.left.pull (D.run A (D.checked.split.left.pull X))) ∧
    JointDecoder Φ (liftAlgebra raw access) decoder δ ∧
    ObservableFailure (Φ ∘ U) Set.univ
      (output.left.pull (D.checked.split.right.pull D.checked.failure)) δ ∧
    (∃ σ Λ, Fresh finished σ Λ ∧ ErrorLE (Φ ∘ U) Λ δ) ∧
    PrivateAccess (Φ ∘ U ∘ finished.right.pull) Set.univ δ

end QG.Canonical.StationRows
