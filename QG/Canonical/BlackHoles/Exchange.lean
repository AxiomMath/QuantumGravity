import QG.ScalarModel.BlackHoles.PrivateWrite

/-! The two-register controlled exchange and the joint read with an exterior failure outcome. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ComplexOrder ENNReal

namespace QG.Canonical.Exchange
open QG.ScalarModel

variable {c : Constants} {x : Realized c} {R : ℝ} {n d : ℕ}

private def basisIso {ι : Type} [Fintype ι] {H : Hilbert} (u : ι → H.E)
    (hu : Orthonormal ℂ u) : Iso (Register ι) H := by
  let basis := EuclideanSpace.basisFun ι ℂ
  let T := basis.toBasis.constr ℂ u
  have hT : T ∘ (basis.toBasis : ι → (Register ι).E) = u := by
    funext i
    exact basis.toBasis.constr_basis ℂ u i
  exact T.isometryOfOrthonormal (v := basis.toBasis) basis.orthonormal (hT.symm ▸ hu)

private theorem basisIso_ket {ι : Type} [Fintype ι] {H : Hilbert} (u : ι → H.E)
    (hu : Orthonormal ℂ u) (i : ι) : basisIso u hu (ket i) = u i := by
  change (EuclideanSpace.basisFun ι ℂ).toBasis.constr ℂ u
    ((EuclideanSpace.basisFun ι ℂ).toBasis i) = u i
  exact (EuclideanSpace.basisFun ι ℂ).toBasis.constr_basis ℂ u i

private theorem orthonormalPairs {ι κ : Type} {H K L : Hilbert}
    (J : Split H K L) {v : ι → H.E} {w : κ → K.E}
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) :
    Orthonormal ℂ (fun q : ι × κ => J.pair (v q.1) (w q.2)) := by
  classical
  rw [orthonormal_iff_ite] at hv hw ⊢
  intro i j
  rw [J.inner, hv, hw]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]

abbrev ExchangeRegister (d : ℕ) := Register (Fin d × Fin d)

/-- The field register is placed one duration before arrival. -/
def entrance (P : Apparatus x) (V : Iso (Dits d) x.H) (a : Iso (Dits d) P.equipment) :
    Iso (ExchangeRegister d) P.H :=
  basisIso (fun q => P.split.pair (BH.elapsed x (-1) (V (ket q.1))) (a (ket q.2)))
    (orthonormalPairs P.split
      (Orthonormal.comp_linearIsometryEquiv
        ((EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.comp_linearIsometry V)
        (BH.elapsed x (-1)))
      ((EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.comp_linearIsometry a))

/-- The two inputs trade places at arrival. -/
def exit (P : Apparatus x) (V : Iso (Dits d) x.H) (a : Iso (Dits d) P.equipment) :
    Iso (ExchangeRegister d) P.H :=
  basisIso (fun q => P.split.pair (V (ket q.2)) (a (ket q.1)))
    (Orthonormal.comp
      (orthonormalPairs P.split
        ((EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.comp_linearIsometry V)
        ((EuclideanSpace.basisFun (Fin d) ℂ).orthonormal.comp_linearIsometry a))
      (Equiv.prodComm (Fin d) (Fin d)) (Equiv.prodComm _ _).injective)

theorem entrance_ket (P : Apparatus x) (V : Iso (Dits d) x.H)
    (a : Iso (Dits d) P.equipment) (i j : Fin d) :
    entrance P V a (ket (i,j)) = P.split.pair (BH.elapsed x (-1) (V (ket i))) (a (ket j)) :=
  basisIso_ket _ _ _

theorem exit_ket (P : Apparatus x) (V : Iso (Dits d) x.H)
    (a : Iso (Dits d) P.equipment) (i j : Fin d) :
    exit P V a (ket (i,j)) = P.split.pair (V (ket j)) (a (ket i)) :=
  basisIso_ket _ _ _

theorem exchangedKets (P : Apparatus x) (V : Iso (Dits d) x.H)
    (a : Iso (Dits d) P.equipment) (i j : Fin d) :
    entrance P V a (ket (i,j)) = P.split.pair (BH.elapsed x (-1) (V (ket i))) (a (ket j)) ∧
    exit P V a (ket (i,j)) = P.split.pair (V (ket j)) (a (ket i)) ∧
    entrance P V a (ket (j,i)) = P.split.pair (BH.elapsed x (-1) (V (ket j))) (a (ket i)) ∧
    exit P V a (ket (j,i)) = P.split.pair (V (ket i)) (a (ket j)) :=
  ⟨entrance_ket P V a i j, exit_ket P V a i j, entrance_ket P V a j i, exit_ket P V a j i⟩

def fieldEnergyCut (P : Apparatus x) (b : ℝ) : Op P.H :=
  P.split.left.pull (x.D.energy.bounded fun e => ↑(max 0 (min e b)))

/-- The graph of the lifted field energy is given by the strong limit of its cuts. -/
def FieldEnergyGraph (P : Apparatus x) (v w : P.H.E) : Prop :=
  Tendsto (fun b : ℝ => fieldEnergyCut P b v) atTop (𝓝 w)

def FieldGraphControl (P : Apparatus x) (U : Unitary P.H P.H)
    (e f : Iso (ExchangeRegister d) P.H) (δ : ℝ) : Prop :=
  ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∀ v, ∃ y z,
    FieldEnergyGraph P (U (e v)) y ∧ FieldEnergyGraph P (f v) z ∧
    (‖v‖ ≤ 1 → ‖U (e v) - phase • f v‖ ≤ δ ∧ ‖y - phase • z‖ ≤ δ * c.mass)

/-- Vacuum input of the register. The same designated letter resets the field. -/
def blank (z : Fin d) : Iso (Dits d) (ExchangeRegister d) :=
  basisIso (fun i => ket (i,z)) ((EuclideanSpace.basisFun (Fin d × Fin d) ℂ).orthonormal.comp
    (fun i => (i,z)) (fun _ _ h => congrArg Prod.fst h))

def price (P : Apparatus x) (Φ : Pull (ExchangeRegister d) P.H)
    (ρ : State (ExchangeRegister d)) (p : ℝ) : Prop :=
  ∃ σ τ, Reduced (Φ ∘ P.split.left.pull) ρ σ ∧ Reduced (Φ ∘ P.split.right.pull) ρ τ ∧
    σ.mean x.D.energy + τ.mean P.A = ENNReal.ofReal p ∧ 0 ≤ p

/-- Charge the net bill on every state of the two inputs, including correlated states. -/
def netWork (P : Apparatus x) (U : Unitary P.H P.H)
    (e : Iso (ExchangeRegister d) P.H) (δ : ℝ) : Prop :=
  ∀ ρ, ∃ p q, price P (isometry e) ρ p ∧ price P (isometry e ∘ pullOp U) ρ q ∧
    |q - p| ≤ δ * c.mass

/-- Test every field effect after extraction. This includes the pressure
success effect on the unfiltered pulse, with all failures charged. -/
def reset (P : Apparatus x) (U : Unitary P.H P.H)
    (e : Iso (ExchangeRegister d) P.H) (z : Fin d) (bare : x.H.E) (δ : ℝ) : Prop :=
  ∀ (ρ : State (Dits d)) (A : Op x.H), 0 ≤ A → A ≤ 1 →
    |(ρ.read (isometry (blank z) (isometry e (pullOp U (P.split.left.pull A))))).re -
      (ev bare A).re| ≤ δ

def controlled (V : Iso (Dits d) x.H) (M : Algebra x.H) (bare : x.H.E) (δ C : ℝ) : Prop :=
  ∃ (P : Apparatus x) (a : Iso (Dits d) P.equipment) (k : ℝ)
      (A : ℝ → Op P.H) (U : ℝ → Unitary P.H P.H),
    let e := entrance P V a
    let f := exit P V a
    (∀ v, P.A.P {k} (a v) = a v) ∧
    ContDiff ℝ 1 A ∧ tsupport A ⊆ Set.Ioo 0 c.length ∧
    (∀ t, A t ∈ P.lab M ∧ ‖A t‖ ≤ C * c.mass) ∧ Evolved P A 0 c.length U ∧
    (∀ ρ : State (ExchangeRegister d), BH.Body.work P 0 c.length A U (isometry e) ρ (C * c.mass)) ∧
    ErrorLE (isometry e ∘ pullOp (U c.length)) (isometry f) δ ∧
    FieldGraphControl P (U c.length) e f δ ∧ netWork P (U c.length) e δ ∧
    ∃ (z : Fin d) (y : x.H.E), ‖V (ket z) - bare‖ ≤ δ ∧
      Graph x.D.energy.operator (V (ket z) - bare) y ∧ ‖y‖ ≤ δ * c.mass ∧
      reset P (U c.length) e z bare δ

abbrev ExteriorRegister (n : ℕ) := Register (Option (Fin n))
abbrev InteriorRegister (n d : ℕ) := Register (Fin n × Fin d)

private def exteriorSuccess (n : ℕ) : Iso (Dits n) (ExteriorRegister n) :=
  basisIso (fun k => ket (some k))
    ((EuclideanSpace.basisFun (Option (Fin n)) ℂ).orthonormal.comp some (Option.some_injective _))

/-- The exterior receiver records failure on the complement of the occupied exterior subspace. -/
def exteriorPull (P : BH.Sides x R) (a : Iso (Dits n) P.O) :
    Pull x.H (ExteriorRegister n) := fun A =>
  P.outer (a.toContinuousLinearMap.comp
    ((isometry (exteriorSuccess n) A).comp a.toContinuousLinearMap.adjoint) +
      ev (ket (none : Option (Fin n))) A • (1 - projector a))

/-- Test the product readings on the occupied code, including finite reference corners. -/
def ProductReadLE {Y : Hilbert} (J : Split (ExteriorRegister n) (InteriorRegister n d) Y)
    (V : Iso (Dits d) x.H) (Φ : Channel x.H Y) (F : Channel x.H (ExteriorRegister n))
    (D : Channel x.H (InteriorRegister n d)) (δ : ℝ) : Prop :=
  (∀ A B, ‖A‖ ≤ 1 → ‖B‖ ≤ 1 →
    ‖isometry V (Φ.pull (J.left.pull A * J.right.pull B)) -
      isometry V (F.pull A * D.pull B)‖ ≤ δ) ∧
  ∀ (I : Type) [Countable I] (m : ℕ) (corner : Fin m ↪ I) (ρ : Density (Idle (Dits d) I))
      (A : Fin m → Fin m → Op (ExteriorRegister n))
      (B : Fin m → Fin m → Op (InteriorRegister n d)),
    matrixBound A → matrixBound B →
    ‖∑ i, ∑ j, block ρ (corner i) (corner j)
      (isometry V (Φ.pull (∑ k, J.left.pull (A i k) * J.right.pull (B k j))) -
        isometry V (∑ k, F.pull (A i k) * D.pull (B k j)))‖ ≤ δ

/-- Keep the field after the local transfer to fresh equipment. The receiver
then acts on that field. The apparatus output supplies the internal register. -/
def localTransfer {Y : Hilbert} (M : Algebra x.H)
    (J : Split (ExteriorRegister n) (InteriorRegister n d) Y) (Φ : Channel x.H Y)
    (F : Channel x.H (ExteriorRegister n)) (D : Channel x.H (InteriorRegister n d)) : Prop :=
  ∃ (P : Apparatus x) (τ : State P.equipment) (prepare : Channel x.H P.H)
      (U : Unitary P.H P.H) (read : Channel P.equipment (InteriorRegister n d)),
    Fresh P.split τ prepare.pull ∧ unitaryOp U ∈ P.lab M ∧
    (∀ B, D.pull B = prepare.pull (pullOp U (P.split.right.pull (read.pull B)))) ∧
    ∀ A B, Φ.pull (J.left.pull A * J.right.pull B) =
      prepare.pull (pullOp U (P.split.left.pull (F.pull A) * P.split.right.pull (read.pull B)))

def readsBoth (M : Algebra x.H) (P : BH.Sides x R)
    (a : Iso (Dits n) P.O) (b : Iso (Register (Fin n × Fin d)) P.Z)
    (wgt : Fin n → ℝ) (δ : ℝ) : Prop :=
  ∃ D : Channel x.H (InteriorRegister n d), Accessible M D.pull ∧
    ∃ (F : Channel x.H (ExteriorRegister n))
      (Y : Hilbert) (J : Split (ExteriorRegister n) (InteriorRegister n d) Y)
      (E : Iso (Dits d) Y) (V : Iso (Dits d) x.H),
      (∀ A, F.pull A = exteriorPull P a A) ∧
      (∀ j, E (ket j) = ∑ k, Real.sqrt (wgt k) • J.pair (ket (some k)) (ket (k,j))) ∧
      (∀ j, V (ket j) = x.J (∑ k, Real.sqrt (wgt k) •
        P.divide.pair (a (ket k)) (b (ket (k,j))))) ∧
      ∃ Φ : Channel x.H Y, localTransfer M J Φ F D ∧
        ErrorLE (isometry V ∘ Φ.pull ∘ J.left.pull) (isometry V ∘ F.pull) δ ∧
        ErrorLE (isometry V ∘ Φ.pull ∘ J.right.pull) (isometry V ∘ D.pull) δ ∧
        ProductReadLE J V Φ F D δ ∧
        ErrorLE (isometry V ∘ Φ.pull) (isometry E) δ

end QG.Canonical.Exchange
