import QG.Canonical.StationRows

/-! The mark reads the transported ideal letter planes and uses the same correction of a
common set of groups as chronological access. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Canonical.MarkRead
open ScalarModel ScalarModel.Shares StationRows

variable {c : Constants} {x : Realized c} {w : Field x} {N : ℕ} {k : Scale N}
variable {C₅ : Encoder} {E : Code k C₅} {P : Apparatus x}

abbrev DiskPorts (k : Scale N) (d : Fin 5) := {i : k.Ports // i.2.2 = d}

/-- The oscillator coordinates use the ideal transported axes. The marked
columns use their calibrated physical displacement in the same field sector. -/
structure Frame (w : Field x) (k : Scale N) (L : ℝ)
    (axis : k.Ports → Bool → Amp) (patch : Fin 5 → Algebra x.H) where
  osc : OscFrame w k.Ports
  ideal : ∀ i, osc.q i = axis i false ∧ osc.p i = axis i true
  centre : Amp
  validCentre : Amplitude centre
  /-- The transported odd axes have zero rotation average on the
  spherical family, hence zero displacement character even at finite L. -/
  calibrated : ∀ i,
    let u := L • dilate L centre
    (pairAmp u (osc.q i)).im = 0 ∧ (pairAmp u (osc.p i)).im = 0
  phaseLaw : ∀ i (a b : ℝ),
    let f := a • osc.q i + b • osc.p i
    let u := L • dilate L centre
    pullOp (w.W u) (cis (-2 * (pairAmp u f).im) • unitaryOp (w.W f)) = unitaryOp (w.W f)
  matrixUnits : ∀ d (a b : DiskPorts k d → ℕ), ∃ X ∈ patch d,
    ∀ n v, X (w.W (L • dilate L centre) (osc.V n v)) =
      if ∀ i : DiskPorts k d, n i.val = b i then
        w.W (L • dilate L centre) (osc.V
          (fun j => if hj : j.2.2 = d then a ⟨j,hj⟩ else n j) v)
      else 0

variable {L : ℝ} {axis : k.Ports → Bool → Amp} {patch : Fin 5 → Algebra x.H}

def Frame.column (F : Frame w k L axis patch) (n : k.Ports → ℕ) (v : F.osc.rem.E) : x.H.E :=
  w.W (L • dilate L F.centre) (F.osc.V n v)

/-- Each absent pair contributes a factor two to its normalized column.
The other field modes and all writer equipment are spectators. -/
def InnerReads (F : Frame w k L axis patch) (P : Apparatus x) (C₅ : Encoder)
    (Q : Mask) (D : Channel P.H (Logical k)) : Prop :=
  ∀ (rest : k.Ports → ℕ) (v : F.osc.rem.E) (a : P.equipment.E), ‖v‖ = 1 → ‖a‖ = 1 →
    ∃ col : (k.Places → String k.s) → Missing k Q → P.H.E,
      (∀ i m, ‖col i m‖ = 1) ∧
      (∀ i m n u b,
        ⟪P.split.pair (F.column n u) b, col i m⟫_ℂ =
          if ∀ j : k.Ports, j.2.2 ∉ Q → n j = rest j then
            ⟪u,v⟫_ℂ * ⟪b,a⟫_ℂ * (2 : ℂ) ^ (Fintype.card k.Places * k.s) *
              ∑ bits : k.Codewords,
                if ∀ p j (d : {d : Fin 5 // d ∉ Q}), bits (p,j,d.val) = m p j d then
                  (∏ p : k.Places, ∏ j : Fin k.s,
                    ⟪ket (fun d => bits (p,j,d)), C₅ (ket (i p j))⟫_ℂ) *
                  ∏ j ∈ Finset.univ.filter (fun j : k.Ports => j.2.2 ∈ Q),
                    (letterCoeff k.level (bits j) (n j) : ℂ)
                else 0
          else 0) ∧
      ∀ i i' m m' X,
        ⟪col i m, D.pull X (col i' m')⟫_ℂ =
          if m = m' then ⟪ket i, X (ket i')⟫_ℂ else 0

/-- The joint finite read records the same complement flag as the outer
correction. Its raw pullback need only be an effect. -/
structure Read (F : Frame w k L axis patch) (P : Apparatus x) (E : Code k C₅)
    (Q : Mask) (access : Algebra P.H) where
  checked : Checked E P.H
  innerAligned : InnerReads F P C₅ Q checked.inner
  innerAccess : Accessible access checked.inner.pull
  finiteSplit : Split k.Message Qubit (Register (k.Data × Bit))
  joint : Channel P.H (Register (k.Data × Bit))
  jointAccess : Accessible access joint.pull
  message : Channel P.H k.Message
  messageMarginal : ∀ X, message.pull X = joint.pull (finiteSplit.left.pull X)
  sameMessage : ∀ X, message.pull X = checked.message X
  flagBranches : ∀ i X, joint.pull (finiteSplit.left.pull X * finiteSplit.right.pull (diag i)) =
    checked.run (checked.split.left.pull X * checked.split.right.pull
      (if i = 0 then 1 - checked.failure else checked.failure))

variable {F : Frame w k L axis patch} {Q : Mask} {access : Algebra P.H}

def Read.failure (D : Read F P E Q access) : Op P.H :=
  D.joint.pull (D.finiteSplit.right.pull (diag (1 : Bit)))

theorem Read.failure_eq (D : Read F P E Q access) : D.failure = D.checked.failed := by
  have h := D.flagBranches (1 : Bit) 1
  have h1 : (1 : Bit) ≠ 0 := by decide
  simpa only [Channel.total, one_mul, h1, ite_false, Read.failure, Checked.failed] using h

theorem Read.failure_access (D : Read F P E Q access) : D.failure ∈ access :=
  D.jointAccess _

def Tested (D : Read F P E Q access) (Φ : Pull k.Message P.H) (δ : ℝ) : Prop :=
  JointDecoder Φ access D.message δ ∧ ∀ ρ : State k.Message, (ρ.read (Φ D.failure)).re ≤ δ

end QG.Canonical.MarkRead
