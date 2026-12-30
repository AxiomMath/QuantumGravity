import QG.Canonical.BlackHoles.HighClock

/-! The original number rows enter the same physical placement as the active clock.
Reversal acts on the whole extended block and exchanges the two added summands. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Classical

namespace QG.Canonical.ClockEntry
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

variable {c : Constants} {x : Realized c} {f : Factors x} {J : ℝ}

def projection (A : Op x.H) : Prop := IsSelfAdjoint A ∧ A*A = A

/-- The same original narrow spectral bins are used on the inactive
principal row and on every higher number row. -/
structure Bins where
  first : ℕ
  shell : ℕ → ℕ
  left : ℕ → ℝ
  right : ℕ → ℝ
  width : ∀ k, shell k ≤ left k ∧ left k < right k ∧
    right k ≤ (shell k : ℝ) + 1 ∧ right k - left k ≤ Real.exp (-(shell k : ℝ))
  apart : Pairwise fun i j => Disjoint (Set.Ico (left i) (right i)) (Set.Ico (left j) (right j))
  exhaust : ⋃ k, Set.Ico (left k) (right k) = Set.Ici (first : ℝ)

def Bins.interval (G : Bins) (k : ℕ) := Set.Ico (G.left k) (G.right k)

/-- Energy profiles may vary within a bin. On the specified source
range the bin projections are identified by the actual placement. -/
structure Binned (G : Bins) (C : Spectrum x.H) (P : Op x.H) where
  put : Op x.H
  support : ∀ v, P v = v → C.P (Set.Ici (G.first : ℝ)) v = v
  isometric : ∀ v, P v = v → ‖put v‖ = ‖v‖
  action : ∀ k v, P v = v → put (C.P (G.interval k) v) =
    x.F.energy.P ((fun e => e/c.mass) ⁻¹' G.interval k) (put v)

variable (d : BH.HighClock x f J)

def lowInput (v : x.H.E) :=
  d.data.C.bounded (fun e => ↑(d.s.lowχ e)) (d.data.guard.rows 0 v)

def formCompression (C C' : Spectrum x.H) (P : Op x.H) : Prop :=
  C'.nonnegative ∧ ∀ v w z, C'.form v w z ↔ C.form (P v) (P w) z

/-- The number partition inherits the guarded support, before applying
its smooth row to the actual entered vector. -/
def higherRange (i : ℕ) (P : Op x.H) : Prop :=
  projection P ∧ ∀ v n, ∀ᵐ k : Shell n ∂volume,
    x.F.wave n (P v) k =
      if (1 + Guard.A c k)^6 ≤ (n : ℝ) ∧ (n : ℝ) ∈ Set.Icc (r (i+1)/2) (2*r (i+1)) then
        x.F.wave n (d.data.guard.Pg v) k
      else 0

structure Inactive where
  bins : Bins
  price : Spectrum x.H
  principal : BH.compressedForm d.data.windows d.data.guard.Pg d.data.G price
  first : formCompression price d.data.C d.data.P
  lowSupport : Op x.H
  lowProjection : projection lowSupport
  lowRange : Set.range lowSupport =
    closure (Set.range (fun v : x.H.E =>
      d.data.C.bounded (fun e => ↑(d.s.lowχ e)) (d.data.P v)))
  low : Binned bins d.data.C lowSupport
  lowEntered : ∀ v, d.data.guard.Pg v = v → lowSupport (lowInput d v) = lowInput d v
  support : ℕ → Op x.H
  numberRange : ∀ i, higherRange d i (support i)
  numberPrice : ℕ → Spectrum x.H
  compressed : ∀ i, formCompression price (numberPrice i) (support i)
  number : ∀ i, Binned bins (numberPrice i) (support i)
  entered : ∀ i v, d.data.guard.Pg v = v →
    support i (d.data.guard.rows (i+1) v) = d.data.guard.rows (i+1) v
  count : ℕ → Bool → ℕ
  countBounds : ∀ i p, 3 ≤ count i p ∧ r (i+1)/2 ≤ count i p ∧ (count i p : ℝ) ≤ 2*r (i+1)
  countParity : ∀ i (p : Bool), count i p % 2 = if p then 0 else 1
  lowCount : ∀ (p : Bool) v n, lowSupport v = v →
    x.θ.boundary.symmetry.sign v = (if p then (1 : ℂ) else -1) • v →
    ∀ᵐ k ∂volume, ∀ a, x.F.wave n (low.put v) k a ≠ 0 →
      n = (if p then 6 else 5) ∧ ∀ m, a m = sc
  numberCount : ∀ i (p : Bool) v n, support i v = v →
    x.θ.boundary.symmetry.sign v = (if p then (1 : ℂ) else -1) • v →
    ∀ᵐ k ∂volume, ∀ a, x.F.wave n ((number i).put v) k a ≠ 0 →
      n = count i p ∧ ∀ m, a m = sc
  lowApart : ∀ i v w, lowSupport v = v → support i w = w →
    ⟪low.put v, (number i).put w⟫_ℂ = 0
  numberApart : ∀ i k, i ≠ k → ∀ v w, support i v = v → support k w = w →
    ⟪(number i).put v, (number k).put w⟫_ℂ = 0
  activeLow : ∀ j ≥ d.s.floor, ∀ u v, lowSupport v = v →
    ⟪d.put j u, low.put v⟫_ℂ = 0
  activeNumber : ∀ j ≥ d.s.floor, ∀ i u v, support i v = v →
    ⟪d.put j u, (number i).put v⟫_ℂ = 0
  assembly : ∀ v, d.data.guard.Pg v = v →
    ∃ active higher,
      HasSum (fun j => d.put j ((d.join j).pair (BH.window d.data j (d.data.guard.rows 0 v)) (d.y j))) active ∧
      HasSum (fun i => (number i).put (d.data.guard.rows (i+1) v)) higher ∧
      f.placement v = active + low.put (lowInput d v) + higher

theorem Inactive.lowBin (I : Inactive d) (k : ℕ) (v : x.H.E) (hv : d.data.guard.Pg v = v) :
    I.low.put (d.data.C.P (I.bins.interval k) (lowInput d v)) =
      x.F.energy.P ((fun e => e/c.mass) ⁻¹' I.bins.interval k) (I.low.put (lowInput d v)) :=
  I.low.action k _ (I.lowEntered v hv)

theorem Inactive.numberBin (I : Inactive d) (i k : ℕ) (v : x.H.E) (hv : d.data.guard.Pg v = v) :
    (I.number i).put ((I.numberPrice i).P (I.bins.interval k) (d.data.guard.rows (i+1) v)) =
      x.F.energy.P ((fun e => e/c.mass) ⁻¹' I.bins.interval k)
        ((I.number i).put (d.data.guard.rows (i+1) v)) :=
  (I.number i).action k _ (I.entered i v hv)

def originalJoined (j : ℕ) : Op (d.H j) := (d.join j).left.pull (BH.bandProject d.data j)

def blockMate (j : ℕ) (v : (d.H j).E) : (d.H j).E :=
  (d.put j).toContinuousLinearMap.adjoint (x.θ.boundary.symmetry.mate (d.put j v))

structure Reversal (j : ℕ) where
  positive : Op x.H
  negative : Op x.H
  positiveProjection : projection positive
  negativeProjection : projection negative
  positiveOriginal : BH.bandProject d.data j * positive = 0
  negativeOriginal : BH.bandProject d.data j * negative = 0
  apart : positive*negative = 0
  nontrivial : positive ≠ 0 ∧ negative ≠ 0
  complete : BH.bandProject d.data j + positive + negative = 1
  place : ∀ v, d.put j (blockMate d j v) = x.θ.boundary.symmetry.mate (d.put j v)
  lineMate : d.line.H.E → d.line.H.E
  line : ∀ a, d.line.Y (lineMate a) =ᵐ[volume] fun u => conj (d.line.Y a (-u))
  seed : lineMate (d.y j) = d.y j
  product : ∀ v a, blockMate d j ((d.join j).pair v a) =
    (d.join j).pair (x.θ.boundary.symmetry.mate v) (lineMate a)
  original : ∀ v, blockMate d j (originalJoined d j v) = originalJoined d j (blockMate d j v)
  exchange : ∀ v,
    blockMate d j ((d.join j).left.pull positive v) = (d.join j).left.pull negative (blockMate d j v)
  position : ∀ U, MeasurableSet U → ∀ v,
    blockMate d j ((d.join j).right.pull (d.line.X.P U) v) =
      (d.join j).right.pull (d.line.X.P ((fun u => -u) ⁻¹' U)) (blockMate d j v)
  energy : ∀ U, MeasurableSet U → ∀ v,
    blockMate d j ((d.block j).P U v) = (d.block j).P U (blockMate d j v)
  time : ∀ t v, blockMate d j ((d.block j).bounded (forward 1 t) v) =
    (d.block j).bounded (forward 1 (-t)) (blockMate d j v)

variable {d} {j : ℕ}

def Reversal.positiveJoined (K : Reversal d j) : Op (d.H j) := (d.join j).left.pull K.positive
def Reversal.negativeJoined (K : Reversal d j) : Op (d.H j) := (d.join j).left.pull K.negative

theorem Reversal.involutive (K : Reversal d j) : Function.Involutive (blockMate d j) := by
  intro v
  apply (d.put j).injective
  rw [K.place, K.place, x.θ.boundary.symmetry.involutive]

theorem Reversal.exchangeBack (K : Reversal d j) (v : (d.H j).E) :
    blockMate d j (K.negativeJoined v) = K.positiveJoined (blockMate d j v) := by
  have h := congrArg (blockMate d j) (K.exchange (blockMate d j v))
  rw [K.involutive ((d.join j).left.pull K.positive (blockMate d j v)), K.involutive v] at h
  exact h.symm

/-- Moving the physical reversal through the block inverse is valid
on arbitrary cut inputs, including those outside the placed block. -/
theorem Reversal.adjointMate (K : Reversal d j) (v : x.H.E) :
    blockMate d j ((d.put j).toContinuousLinearMap.adjoint v) =
      (d.put j).toContinuousLinearMap.adjoint (x.θ.boundary.symmetry.mate v) := by
  let W := (d.put j).toContinuousLinearMap
  let M := x.θ.boundary.symmetry
  apply ext_inner_left ℂ
  intro u
  change ⟪u, blockMate d j (W.adjoint v)⟫_ℂ = ⟪u, W.adjoint (M.mate v)⟫_ℂ
  calc
    _ = ⟪d.put j u, M.mate (d.put j (W.adjoint v))⟫_ℂ := by
      rw [← K.place, (d.put j).inner_map_map]
    _ = conj ⟪M.mate (d.put j u), d.put j (W.adjoint v)⟫_ℂ := by
      simpa only [M.involutive (d.put j u)] using M.anti (M.mate (d.put j u)) (d.put j (W.adjoint v))
    _ = conj ⟪blockMate d j u, W.adjoint v⟫_ℂ := by
      rw [← K.place, (d.put j).inner_map_map]
    _ = conj ⟪W (blockMate d j u), v⟫_ℂ := by rw [W.adjoint_inner_right]
    _ = ⟪W u, M.mate v⟫_ℂ := by
      change conj ⟪d.put j (blockMate d j u), v⟫_ℂ = ⟪d.put j u, M.mate v⟫_ℂ
      rw [K.place]
      change conj ⟪M.mate (d.put j u), v⟫_ℂ = ⟪d.put j u, M.mate v⟫_ℂ
      simpa only [M.involutive (d.put j u)] using (M.anti (M.mate (d.put j u)) v).symm
    _ = _ := (W.adjoint_inner_right u _).symm

theorem Reversal.joinedSum (K : Reversal d j) :
    originalJoined d j + K.positiveJoined + K.negativeJoined = 1 := by
  unfold originalJoined Reversal.positiveJoined Reversal.negativeJoined
  rw [← map_add, ← map_add, K.complete, (d.join j).left.total]

private theorem reflectUpper (a : ℝ) :
    (fun u : ℝ => -u) ⁻¹' Set.Ioi a = Set.Iio (-a) := by
  ext u
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
  constructor <;> intro h <;> linarith only [h]

/-- Use the negative side of the very same translated block after
exchanging the original positive addition with the conjugate one. -/
theorem Reversal.placedPositive (K : Reversal d j) (v : (d.H j).E) :
    x.θ.boundary.symmetry.mate (d.put j
      ((d.join j).right.pull (d.line.X.P (Set.Ioi (3*Δ d.s j))) (K.positiveJoined v))) =
    d.put j ((d.join j).right.pull (d.line.X.P (Set.Iio (-(3*Δ d.s j))))
      (K.negativeJoined (blockMate d j v))) := by
  rw [← K.place, K.position _ measurableSet_Ioi, reflectUpper, Reversal.positiveJoined, K.exchange]
  rfl

/-- The two additions have the fixed energy and zero trigger stipulated
for the extension of the original regular block. -/
theorem Reversal.addedWeights (K : Reversal d j) (hj : d.s.floor ≤ j)
    (side : Bool) (v : x.H.E) :
    let P := if side then K.positive else K.negative
    let E := BH.bandProject d.data j
    let Ce := d.data.C.bounded (fun u => ↑(min (2*r j) (max (r j/2) u))) * E + r j • (1-E)
    Ce (P v) = r j • P v ∧
      ∃ Q, BH.highGenerator d.data j d.line (d.join j) Q (d.block j) ∧ Q (P v) = 0 := by
  dsimp only
  have hE : BH.bandProject d.data j ((if side then K.positive else K.negative) v) = 0 := by
    have hP : BH.bandProject d.data j * (if side then K.positive else K.negative) = 0 := by
      cases side
      · exact K.negativeOriginal
      · exact K.positiveOriginal
    simpa only [mul_apply_eq_comp, zero_apply] using congrArg (fun P : Op x.H => P v) hP
  constructor
  · simp [mul_apply_eq_comp, hE]
  · obtain ⟨Q, hQ⟩ := d.clock j hj
    refine ⟨Q, hQ, ?_⟩
    have ht : ∀ i, BH.triggerOp d.data j i ((if side then K.positive else K.negative) v) = 0 := by
      intro i
      simp [BH.triggerOp, mul_apply_eq_comp, hE]
    have zeroSum : HasSum
        (fun i => BH.triggerOp d.data j i ((if side then K.positive else K.negative) v)) 0 := by
      simp only [ht]
      exact hasSum_zero
    exact (hQ.1 _).unique zeroSum

structure Contract (d : BH.HighClock x f J) where
  inactive : Inactive d
  reversal : ∀ j ≥ d.s.floor, Reversal d j

end QG.Canonical.ClockEntry
