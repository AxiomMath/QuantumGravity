import QG.ScalarModel.Processes

/-! Entropy on one and the same frame, reference entanglement, and access to normal algebras. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {H K L : Hilbert} {ι : Type} [Fintype ι]

def SameState (ρ σ : State H) : Prop := ∀ B, ρ.read B = σ.read B

def Diagonalizes (ρ σ : State H) : Prop :=
  SameState ρ σ ∧ ∀ i j, i ≠ j → ⟪σ.vec i,σ.vec j⟫_ℂ = 0

def wt (σ : State H) (i : ℕ) := ‖σ.vec i‖^2
def entropyWeight (p : ℝ) := -p * Real.log p

def vonNeumann (ρ : State H) : ℝ≥0∞ :=
  ⨆ σ : {σ // Diagonalizes ρ σ}, ∑' i, ENNReal.ofReal (entropyWeight (wt σ.val i))

def entropy (ρ : State H) := (vonNeumann ρ).toReal

def crossWeight (ρ σ : State H) (i j : ℕ) : ℝ :=
  ‖⟪ρ.vec i,σ.vec j⟫_ℂ‖ ^ 2 / wt σ j

def contained (ρ σ : State H) : Prop :=
  ∀ i, (∑' j, crossWeight ρ σ i j) = wt ρ i

def diagonalRelative (ρ σ : State H) : ℝ≥0∞ :=
  if contained ρ σ then
    let D := fun z : ℕ × ℕ =>
      crossWeight ρ σ z.1 z.2 * (Real.log (wt ρ z.1) - Real.log (wt σ z.2))
    (∑' z, ENNReal.ofReal (D z)) - ∑' z, ENNReal.ofReal (-D z)
  else ⊤

def relative (ρ σ : State H) : ℝ≥0∞ :=
  ⨆ r : {r // Diagonalizes ρ r}, ⨆ s : {s // Diagonalizes σ s}, diagonalRelative r.val s.val

def crossEntropy (ρ σ : State H) : ℝ≥0∞ :=
  ⨆ s : {s // Diagonalizes σ s}, if contained ρ s.val then
    ∑' i, ∑' j, ENNReal.ofReal (-crossWeight ρ s.val i j * Real.log (wt s.val j))
  else ⊤

def EntropyRead (ρ : State H) (S : ℝ) : Prop :=
  (∃ r, Diagonalizes ρ r) ∧ 0 ≤ S ∧ vonNeumann ρ = ENNReal.ofReal S

def InformationRead (J : Split H K L) (ρ : State L) (I : ℝ) : Prop :=
  ∃ a b x y z, Reduced J.left.pull ρ a ∧ Reduced J.right.pull ρ b ∧
    EntropyRead a x ∧ EntropyRead b y ∧ EntropyRead ρ z ∧ I = x+y-z

def Pure (ρ : State H) : Prop :=
  ∃ v, ‖v‖ = 1 ∧ ∀ B, ρ.read B = ev v B

def mixture (p : ι → ℝ) (ρ : ι → State H) (σ : State H) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    ∀ B, σ.read B = ∑ i, p i * (ρ i).read B

def maximallyMixed (ρ : State (Register ι)) : Prop :=
  ∀ i j, ρ.read (mu i j) = if i = j then ((Fintype.card ι : ℂ))⁻¹ else 0

def bell (J : Split (Register ι) (Register ι) H) :=
  (Real.sqrt (Fintype.card ι))⁻¹ • ∑ i, J.pair (ket i) (ket i)

def BellState (J : Split (Register ι) (Register ι) H) (ρ : State H) :=
  ∀ B, ρ.read B = ev (bell J) B

def commutes (M N : Algebra H) : Prop := M ⊆ commutant N

def localized (Φ : Pull H H) (M : Algebra H) : Prop :=
  IsChannel Φ ∧ ∀ B ∈ commutant M, Φ B = B

def RecoverOn (Φ : Pull H K) (M : Algebra K) (δ : ℝ)
    (P : Set (State H) := Set.univ) : Prop :=
  IsChannel Φ ∧ ∃ D : Channel K H, Accessible M D.pull ∧ ErrorLE (Φ ∘ D.pull) (identityOp H) δ P

/-- Amplified normal functionals on a von Neumann subalgebra. Test finite
corners of a countable reference with arbitrary matrix-valued contractions. -/
def matrixBound {n : ℕ} (A : Fin n → Fin n → Op H) : Prop :=
  ∀ v : Fin n → H.E, (∑ i, ‖∑ j, A i j (v j)‖^2) ≤ ∑ i, ‖v i‖^2

def RestrictedPrivacy (Φ : Pull H K) (M : Algebra K) (δ : ℝ)
    (P : Set (State H) := Set.univ) : Prop :=
  IsChannel Φ ∧ ∃ σ : State K, ∀ n (ρ : Density (Idle H (Fin n))) (τ : State H), τ ∈ P →
    HasMarginal ρ τ → ∀ A : Fin n → Fin n → Op K, (∀ i j, A i j ∈ M) → matrixBound A →
    ‖∑ i, ∑ j, block ρ i j (Φ (A i j) - σ.read (A i j) • 1)‖ ≤ δ

def normalExhaustion (M : Algebra H) (F : ℕ → Algebra H) : Prop :=
  Monotone F ∧ (∀ n, generated (F n) = F n) ∧ generated (⋃ n, F n) = M

structure Corners (H : Hilbert) (M : Algebra H) where
  space : ℕ → Hilbert
  remainder : ℕ → Hilbert
  view : ∀ n, Split (space n) (remainder n) H
  fill : normalExhaustion M (fun n => Set.range (view n).left.pull)

def Restriction {M : Algebra H} (F : Corners H M) (ρ : State H)
    (r : ∀ n, State (F.space n)) : Prop :=
  ∀ n, Reduced (F.view n).left.pull ρ (r n)

def FrameSubtraction {M : Algebra H} (F : Corners H M) (ρ ω : State H) (ΔS ΔK : ℝ) (D : ℝ≥0∞) : Prop :=
  ∃ r o, Restriction F ρ r ∧ Restriction F ω o ∧
    (∀ n, vonNeumann (r n) < ⊤ ∧ vonNeumann (o n) < ⊤ ∧ crossEntropy (r n) (o n) < ⊤) ∧
    Tendsto (fun n => entropy (r n) - entropy (o n)) atTop (𝓝 ΔS) ∧
    Tendsto (fun n => (crossEntropy (r n) (o n)).toReal - entropy (o n)) atTop (𝓝 ΔK) ∧
    Tendsto (fun n => relative (r n) (o n)) atTop (𝓝 D) ∧ D ≠ ⊤ ∧ ΔS = ΔK - D.toReal

def EntropyLimit (M : Algebra H) (ρ ω : State H) (ΔS ΔK : ℝ) (D : ℝ≥0∞) : Prop :=
  ∃ F : Corners H M, FrameSubtraction F ρ ω ΔS ΔK D

end QG.ScalarModel
