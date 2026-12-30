import QG.Canonical.BlackHoles.RelayBank

/-! The relative laboratory axes are fixed before the draw, and the pulse test is on the
generator used by the clock. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Canonical.AppliedControls

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}

def logValue {K : Hilbert} (S : Spectrum K) : Op K :=
  S.bounded fun b => ↑(min (2*Real.pi) (max 0 b))

variable {rad : Radius} {p : Body.Calibration rad} {f : Factors x}
  {M : Body.Assignment f p} {C δ : ℝ} {G : Housing M d R s₀ C δ}
  {T : Ports E t} {H : HousingTensor G} {B : PortBank T}

/-- A fixed positive logarithm of the prescribed full occupation-block
unitary, with the zero branch on its identity space. Estimate the generator
itself on all coherent sums, before multiplying by the actual pulse shape. -/
structure LogTracks (H : HousingTensor G) (B : PortBank T) (g : Pulse E.kit.H)
    (target : JointColumn H B → E.kit.H.E) (δ : ℝ) where
  log : Spectrum E.kit.H
  branch : log.P (Set.Ico 0 (2*Real.pi)) = 1
  exponential : ∀ a, log.bounded (forward 1 1) a.vector = target a
  outside : ∀ v, (∀ a : JointColumn H B, ⟪a.vector,v⟫_ℂ = 0) → logValue log v = 0
  fixed : ∀ a, target a = a.vector → logValue log a.vector = 0
  applied : ∀ q ∈ Set.Icc g.first g.last, ∀ (N : ℕ) (a : Fin N → JointColumn H B)
    (α : Fin N → ℂ),
    let input := ∑ i, α i • (a i).vector
    ‖logValue (g.Z q) input - logValue log input‖ ≤ δ*‖input‖

theorem LogTracks.actual {g : Pulse E.kit.H} {target : JointColumn H B → E.kit.H.E}
    (K : LogTracks H B g target δ) {q : ℝ} (hq : q ∈ Set.Icc g.first g.last)
    {N : ℕ} (a : Fin N → JointColumn H B) (α : Fin N → ℂ) :
    let input := ∑ i, α i • (a i).vector
    ‖g.op q input - g.shape q • logValue K.log input‖ ≤ |g.shape q| * (δ*‖input‖) := by
  dsimp only
  change ‖g.shape q • logValue (g.Z q) _ - g.shape q • logValue K.log _‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (K.applied q hq N a α) (abs_nonneg _)

def poseOp (x : Realized c) (a : Pose) (Q : Lorentz) : Op x.H :=
  x.C.charge.bounded (character c.hbar (0,c.length • a.1)) * unitaryOp (x.Q.boosts Q)

/-- One relative tensor product and one position representation, including
the pose law on fixed simple sections and its bounded L² realization. -/
structure Frame (E : Base x d R) where
  tensor : Split E.unsituated E.frame.body E.kit.H
  simple : ∀ u v y, tensor.pair (E.localFrame.pair u v) y = E.kit.split.pair u (E.extras.pair v y)
  position : E.kit.H.E →L[ℂ] Lp E.unsituated.E 2 ((volume : Measure Space3).prod E.frame.μ)
  chart : ∀ v, position v =ᵐ[volume.prod E.frame.μ] E.positions v
  rotorWave : E.frame.body.E → Pose → ℂ
  Fourier : ∀ y, Integrable (E.frame.wave y) ((volume : Measure Space3).prod E.frame.μ) →
    rotorWave y =ᵐ[volume.prod E.frame.μ] fun a =>
      (∫ k : Space3, cis ⟪k,a.1⟫_ℝ * E.frame.wave y (k,a.2))/Real.sqrt ((2*Real.pi)^3)
  rotation : Mat3 → Lorentz
  rotations : ∀ᵐ A ∂E.frame.μ, isRotation (rotation A) A
  relative : ∀ (u : E.unsituated.E) y,
    position (tensor.pair u y) =ᵐ[volume.prod E.frame.μ] fun a => rotorWave y a • u
  placed : ∀ (u : E.unsituated.E) y,
    position (E.placed (tensor.pair u y)) =ᵐ[volume.prod E.frame.μ] fun a =>
      rotorWave y a • E.localFrame.left.pull (poseOp x a (rotation a.2)) u

def Frame.attach (P : Frame E) (A : Op E.unsituated) : Op E.kit.H :=
  pullOp E.placed.symm (P.tensor.left.pull A)

theorem Frame.attach_simple (P : Frame E) (A : Op E.unsituated) (u : E.unsituated.E)
    (y : E.frame.body.E) :
    P.attach A (E.placed (P.tensor.pair u y)) = E.placed (P.tensor.pair (A u) y) := by
  change E.placed (P.tensor.left.pull A (E.placed.symm (E.placed (P.tensor.pair u y)))) = _
  rw [E.placed.symm_apply_apply, P.tensor.first]

def Frame.lifted (P : Frame E) (A : ℝ → Op E.kit.H) : Prop :=
  ∃ B : ℝ → Op E.unsituated, ∀ q, A q = P.attach (B q)

def Frame.compact (P : Frame E) (region : Algebra x.H) (A : ℝ → Op E.kit.H) : Prop :=
  ∃ B : ℝ → Op E.unsituated, ∀ q, A q = P.attach (B q) ∧
    B q ∈ generated ((E.localFrame.left.pull '' region) ∪ Set.range E.localFrame.right.pull)

def sameEnvelope {K : Hilbert} (g h : Pulse K) : Prop :=
  g.first = h.first ∧ g.last = h.last ∧ g.shape = h.shape

abbrev Word (t : Schedule F d R s₀) := (Fin 3 → Fin 4 → Fin t.modulus) × Fin (s₀+1)

/-- Hardware and the complete local instruction library are fixed before
sampling the classical words. Each contact reads just its own word. -/
structure Bank (E : Base x d R) (t : Schedule F d R s₀) where
  pose : Frame E
  ports : Ports E t
  portBank : PortBank ports
  armed : Op E.kit.H
  move : Pulse E.kit.H
  guides : Pulse E.kit.H
  arm : Pulse E.kit.H
  reset : Pulse E.kit.H
  mix : t.Port → Word t → Pulse E.kit.H
  emit : t.Port → Word t → Pulse E.kit.H
  fixedWindows : ∀ u a b, sameEnvelope (mix u a) (mix u b) ∧ sameEnvelope (emit u a) (emit u b)
  chain : t.Port → Fin (relays d R) → Pulse E.kit.H
  launch : t.Port → Pulse E.kit.H
  read : t.Port → Pulse E.kit.H
  loan : ℝ → Op E.kit.H
  optical : ℝ → Op E.kit.H

def delayKernel (density : ℝ → ℝ) (R : ℝ) (t : ℝ) : ℝ :=
  let width := R^(5/2:ℝ)
  density (t/width)/width

end QG.Canonical.AppliedControls
