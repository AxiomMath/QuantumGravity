import QG.ScalarModel.ActionTree

/-! Invariant packet coordinates, separately ordered labels, and the conserving measure in
`eq:bracket` of the exposition. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
variable {c : Constants} {x : Realized c} {n r s : ℕ}

def Ordered (u : Sector n) : Prop :=
  (∀ i, MemLp (fun k => u k i) 2 volume) ∧
    ∀ᵐ k ∂volume, ∀ i j, Screen (k j) fun a => u k (Function.update i j a)

def normSector (u : Sector n) := Real.sqrt (sectorInner u u).re

def supported (P : Set (Shell n)) (u : Sector n) : Prop :=
  Ordered u ∧ ∀ᵐ k ∂volume, k ∉ P → u k = 0

def symmetrize (u : Sector n) : Sector n :=
  fun k i => (∑ σ : Equiv.Perm (Fin n), u (k ∘ σ) (i ∘ σ)) / n.factorial

def oneBody (f : Amp) : Sector 1 := fun k a => f (k 0) (a 0)

def productLabel (f : Fin n → Amp) : Sector n := fun k a => ∏ j, f j (k j) (a j)

def addSlot (u : Sector r) (v : Sector s) : Sector (r+s) :=
  fun k j =>
    u (fun i => k (Fin.castAdd s i)) (fun i => j (Fin.castAdd s i)) *
    v (fun i => k (Fin.natAdd r i)) (fun i => j (Fin.natAdd r i))

def rescalePacket (a : ℝ) (u : Sector n) : Sector n :=
  fun k j => ((a⁻¹ : ℝ) ^ n : ℝ) * u (a⁻¹ • k) j

def legMeasure (p : Space3) := ((2 * Real.pi) ^ 3 * 2 * ‖p‖)⁻¹
def onShell (p : Shell n) := ∏ i, legMeasure (p i)
def total (p : Shell n) := ∑ i, nullVec (p i)

def jac (c : Constants) (p : Shell n) :=
  ∏ i, Real.sqrt ((2 * Real.pi) ^ 3 * 2 * ‖p i‖ / c.hbar ^ 3)

def invariant (c : Constants) (u : Sector n) : Sector n :=
  fun p i => jac c p * u (c.hbar⁻¹ • p) i

def cartesian (c : Constants) (u : Sector n) : Sector n :=
  fun k i => u (c.hbar • k) i / jac c (c.hbar • k)

def massShell (p : Shell n) : Prop :=
  (∀ i, p i ≠ 0) ∧ 0 < invariantMass (total p)

def deltaApprox (ε : ℝ) (p : Four) : ℝ :=
  if ‖p‖ < ε then (volume.real (Metric.ball (0 : Four) ε))⁻¹ else 0

/-- Characterized by test functions and the coarea normalization, excluding
the zero and collinear strata. Physical momenta in both slots. -/
def Conservation (μ : Measure (Shell r × Shell s)) : Prop :=
  (∀ᵐ z ∂μ, massShell z.1 ∧ massShell z.2 ∧ total z.1 = total z.2) ∧
    ∀ f : Shell r × Shell s → ℝ, Continuous f → HasCompactSupport f →
    (∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) → Integrable f μ ∧
      Tendsto (fun ε => ∫ z, f z * (2 * Real.pi) ^ 4 * onShell z.1 * onShell z.2 *
        deltaApprox ε (total z.1 - total z.2)) (𝓝[>] 0) (𝓝 (∫ z, f z ∂μ))

abbrev KernelRS (r s : ℕ) := Shell r → Shell s → Spins r → Spins s → ℂ

def contraction (M : KernelRS r s) (u : Sector r) (v : Sector s)
    (z : Shell r × Shell s) : ℂ :=
  ∑ i, ∑ j, conj (v z.2 j) * M z.1 z.2 i j * u z.1 i

abbrev Angle := ↥(Metric.sphere (0 : Space3) 1)
def solid : Measure Angle := (volume : Measure Space3).toSphere
def phaseTwo : Measure Angle := ENNReal.ofReal (32 * Real.pi ^ 2)⁻¹ • solid

def PacketCompact (c : Constants) (U : Set (Sector n)) : Prop :=
  (∀ u ∈ U, Ordered (cartesian c u)) ∧ ∀ v : ℕ → Sector n, (∀ i, v i ∈ U) →
    ∃ u ∈ U, ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (fun j => normSector (cartesian c (v (f j) - u))) atTop (𝓝 0)

def SmoothPackets (c : Constants) (U : Set (Sector n)) (P : Set (Shell n)) : Prop :=
  (∀ u ∈ U, supported P u ∧ Ordered (cartesian c u) ∧
    ∀ i (m : ℕ), ContDiff ℝ m (fun p => u p i)) ∧
  ∀ m : ℕ, ∃ B, ∀ u ∈ U, ∀ i p, ‖iteratedFDeriv ℝ m (fun y => u y i) p‖ ≤ B

/-- A common assignment of normalized sector inclusions on physical momentum
labels. The field constructions below retain ordering until the last step. -/
structure Packets (x : Realized c) where
  inject : ∀ n, Sector n → x.H.E
  same : ∀ n u, Ordered (cartesian c u) → x.F.wave n (inject n u) =ᵐ[volume] symmetrize (cartesian c u)
  others : ∀ n u, Ordered (cartesian c u) → ∀ m, n ≠ m → x.F.wave m (inject n u) =ᵐ[volume] 0
  measure : ∀ r s, Measure (Shell r × Shell s)
  coarea : ∀ r s, 2 ≤ r → 2 ≤ s → Conservation (measure r s)

def bracketTree (p : Packets x) (u : Sector r) (v : Sector s) :=
  (∫ z, contraction (treeEntry c) (symmetrize u) (symmetrize v) z ∂p.measure r s) /
    Real.sqrt (s.factorial * r.factorial : ℝ)

def Packets.single (p : Packets x) (f : Amp) :=
  p.inject 1 (invariant c (oneBody f))

def Packets.trial (p : Packets x) (a : ℝ) (u : Sector n) :=
  p.inject n (rescalePacket a u)

def sectorSum {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (v w : H.E) (n : ℕ) : Sector n :=
  ∑ a : Fin (n+1),
    let b := n-a
    let y := Real.sqrt (n.factorial / ((a.val.factorial : ℝ) * b.factorial)) •
      symmetrize (addSlot (F.wave a v) (F.wave b w))
    fun k j => y (fun i => k (Fin.cast (by dsimp [b]; omega) i))
      (fun i => j (Fin.cast (by dsimp [b]; omega) i))

def Multiplies {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (u v w : H.E) : Prop :=
  ∀ n, F.wave n w =ᵐ[volume] sectorSum F u v n

def BosonProduct (x : Realized c) : List x.H.E → x.H.E → Prop
  | [], w => w = x.o
  | v :: l, w => ∃ u, BosonProduct x l u ∧ Multiplies x.F v u w

end QG.ScalarModel
