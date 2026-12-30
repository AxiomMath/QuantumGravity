import QG.Scalar.Measurements.Stations.Readout.StationMarkCopy
import QG.Scalar.Measurements.Stations.Readout.StationMarkEntry
import QG.Scalar.Measurements.Stations.Writing.StationCopyBand

/-! Transport from a common copy to the separate copies on the whole marked frame. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical InnerProductSpace
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null
open QG.Recognition QG.Witness QG.Boson QG.Spectral
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Scalar.Records (transportSplit)
open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor
open private pair_left_total from QG.Scalar.BlackHoles.Records.Memory.Triangle
open private stationMarkCopyGraph from QG.Scalar.Measurements.Stations.Readout.StationMarkCopy
open private stationMarkBlock from QG.Scalar.Measurements.Stations.Readout.StationMarkEntry
open private stationColumns_total from QG.Scalar.Measurements.Stations.QuantumFields.StationExchangeColumns
open private stationLeft_mul stationPull_apply stationPull_symm from
  QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000

variable {c : Constants} {x : Realized c}

private theorem stationMarkLift_graph (w : Field x) (U : Unitary x.H x.H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g)
    (hLine : ∀ (t : ℝ) v, U (x.F.D (t • f) v) = x.F.D (t • g) (U v))
    {v z : x.H.E} (hz : Graph (w.freeΦ (Real.sqrt 2 • f)).operator v z) :
    Graph (w.freeΦ (Real.sqrt 2 • g)).operator (U v) (U z) := by
  let A := U.toLinearIsometry.toContinuousLinearMap
  have hOld := w.ordinary _ (amplitude_smul (Real.sqrt 2 : ℂ) hf)
  have hNew := w.ordinary _ (amplitude_smul (Real.sqrt 2 : ℂ) hg)
  have hD := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hOld.2 _ _).mpr hz)
  change HasDerivAt (fun t => A (x.F.D (t • (Real.sqrt 2 • f)) v)) (A (Complex.I • z)) 0 at hD
  rw [map_smul] at hD
  apply (hNew.2 _ _).mp
  refine hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change x.F.D (t • (Real.sqrt 2 • g)) (U v) = U (x.F.D (t • (Real.sqrt 2 • f)) v)
  simp only [← mul_smul]
  exact (hLine (t * Real.sqrt 2) v).symm

/-- The number moves in the transported common split satisfy the copied ladder tests. -/
private theorem stationMarkLift_move {κ : Type} (C : StationCopy x) (w : Field x)
    (U : Unitary x.H x.H) (i : κ) {g h : AxisIndex κ → Amp}
    (hg : ∀ s, Amplitude (g (i,s))) (hh : ∀ s, Amplitude (h (i,s)))
    (hLine : ∀ s (t : ℝ) v,
      U (x.F.D (t • stationCopyAmp C.E (g (i,s))) v) = x.F.D (t • h (i,s)) (U v))
    (T T₀ : Columns x.H (κ → ℕ))
    (hT : ∀ s n (v : T.rem.E), Graph (w.freeΦ (Real.sqrt 2 • g (i,s))).operator (T.V n v)
      (stationMomentStep s (n i) true • T.V (changeNumber n i (n i+1)) v +
       stationMomentStep s (n i) false • T.V (changeNumber n i (n i-1)) v))
    (hT₀ : ∀ s n (v : T₀.rem.E), Graph (w.freeΦ (Real.sqrt 2 • h (i,s))).operator (T₀.V n v)
      (stationMomentStep s (n i) true • T₀.V (changeNumber n i (n i+1)) v +
       stationMomentStep s (n i) false • T₀.V (changeNumber n i (n i-1)) v))
    (n m : ℕ) :
    pullOp U (stationMarkMove T₀ i n m) = C.J.left.pull (stationMarkMove T i n m) := by
  let J := transportSplit C.J U.symm
  have hPair (v : x.H.E) (b : C.K.E) : J.pair v b = U (C.J.pair v b) := by
    change U.symm.symm (C.J.pair v b) = _
    rw [LinearIsometryEquiv.symm_symm]
  have hMove : stationMarkMove T₀ i n m = J.left.pull (stationMarkMove T i n m) := by
    apply onTotal (stationColumns_total T₀)
    rintro ⟨p,v⟩
    let f (t : ℕ) := T₀.V (changeNumber p i t) v
    have hBase : f (p i) = T₀.V p v := by
      simp only [f, changeNumber, Function.update_eq_self]
    have hUpdate (t u : ℕ) : changeNumber (changeNumber p i t) i u = changeNumber p i u := by
      simp only [changeNumber, Function.update_idem]
    have hWeakMove := stationMarkMove_weak T J i f (fun t s r u b => by
      have hOriginal := stationMarkCopyGraph C w (hg s) b (hT s r u)
      have hLeft := stationMarkLift_graph w U (stationCopyAmp_valid C.E (hg s)).1
        (hh s) (hLine s) hOriginal
      simp only [← hPair] at hLeft
      have hRight := hT₀ s (changeNumber p i t) v
      have hAt : changeNumber p i t i = t := by
        simp only [changeNumber, Function.update_self]
      rw [hAt, hUpdate, hUpdate] at hRight
      have hWeak := symmetricPair (realSymmetric (w.freeΦ (Real.sqrt 2 • h (i,s)))
        (f := id) measurable_id) hLeft hRight
      change ⟪(pairWith J b) (_ + _), f t⟫_ℂ = ⟪J.pair (T.V r u) b, _⟫_ℂ at hWeak
      rw [map_add, map_smul, map_smul] at hWeak
      exact hWeak) n m (p i)
    rw [hBase] at hWeakMove
    exact (stationMarkMove_apply T₀ i n m p v).trans hWeakMove.symm
  have hPull (A : Op x.H) : J.left.pull A = pullOp U.symm (C.J.left.pull A) :=
    ContinuousLinearMap.ext (transported_apply U.symm C.J.left A)
  rw [hMove, hPull, stationPull_symm]

private theorem stationMarkLift_pullMul {H : Hilbert} (U : Unitary H H) (X Y : Op H) :
    pullOp U (X * Y) = pullOp U X * pullOp U Y := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp, stationPull_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Equality on every basis matrix unit determines the pull on arbitrary bounded operators. -/
private theorem stationMarkLift_basis {α : Type} {H K Y : Hilbert}
    (J : Split H K Y) (b : HilbertBasis α ℂ H.E) (D : Op H → Op Y)
    (hMul : ∀ A B, D (A * B) = D A * D B) (hScale : ∀ (s : ℂ) A, D (s • A) = s • D A)
    (hUnit : ∀ i j, J.left.pull (outer (b i) (b j)) = D (outer (b i) (b j))) (X : Op H) :
    J.left.pull X = D X := by
  have hTotal := pair_left_total (basisTotal b) J
  apply onTotal hTotal
  rintro ⟨j,v⟩
  apply eqByTotal hTotal
  rintro ⟨i,u⟩
  let P := outer (b i) (b i)
  let Q := outer (b j) (b j)
  let E := outer (b i) (b j)
  let a := J.pair (b i) u
  let z := J.pair (b j) v
  have hFix (t : α) (w : K.E) :
      J.left.pull (outer (b t) (b t)) (J.pair (b t) w) = J.pair (b t) w := by
    rw [J.first]
    simp only [outer, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1, one_pow, RCLike.ofReal_one, one_smul]
  have hAdj : (J.left.pull P).adjoint = J.left.pull P := by
    rw [← pullAdjoint J.left.toOperation]
    simp only [P, outer, InnerProductSpace.adjoint_rankOne]
  have hCut (A : Op Y) :
      ⟪a,A z⟫_ℂ = ⟪a,(J.left.pull P * (A * J.left.pull Q)) z⟫_ℂ := by
    simp only [mul_apply_eq_comp]
    rw [← hAdj, ContinuousLinearMap.adjoint_inner_right]
    rw [show J.left.pull P a = a from hFix i u, show J.left.pull Q z = z from hFix j v]
  have hMatrix : P * (X * Q) = ⟪b i,X (b j)⟫_ℂ • E := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [P, Q, E, mul_apply_eq_comp, outer, InnerProductSpace.rankOne_apply,
      map_smul, smul_apply, smul_smul, mul_comm]
  change ⟪a,J.left.pull X z⟫_ℂ = ⟪a,D X z⟫_ℂ
  calc
    _ = ⟪a,J.left.pull (P * (X * Q)) z⟫_ℂ := by
      rw [← stationLeft_mul, ← stationLeft_mul]
      exact hCut _
    _ = ⟪a,D (P * (X * Q)) z⟫_ℂ := by
      rw [hMatrix, map_smul, hScale, show J.left.pull E = D E from hUnit i j]
    _ = _ := by
      rw [hMul, hMul, ← show J.left.pull P = D P from hUnit i i,
        ← show J.left.pull Q = D Q from hUnit j j]
      exact (hCut _).symm

variable {N : ℕ} {k : Scale N}

private theorem stationMarkLift_survivor (C : StationCopy x) (U : Unitary x.H x.H)
    (T T₀ : Columns x.H (k.Ports → ℕ))
    (hMove : ∀ (i : k.Ports) n m,
      pullOp U (stationMarkMove T₀ i n m) = C.J.left.pull (stationMarkMove T i n m))
    (Q : Mask) (F : StationColumnFactor T (survivorMarkIndex k Q))
    (F₀ : StationColumnFactor T₀ (survivorMarkIndex k Q)) (X : Op (SurvivorNumber k Q)) :
    pullOp U (F₀.split.left.pull X) = C.J.left.pull (F.split.left.pull X) := by
  let J := transportSplit F₀.split U
  let D (A : Op (SurvivorNumber k Q)) := C.J.left.pull (F.split.left.pull A)
  let b := stationCountBasis (SurvivorPorts k Q → ℕ)
  have hJ (A : Op (SurvivorNumber k Q)) : J.left.pull A = pullOp U (F₀.split.left.pull A) :=
    ContinuousLinearMap.ext (transported_apply U F₀.split.left A)
  rw [← hJ X]
  change J.left.pull X = D X
  apply stationMarkLift_basis J b D
  · intro A B
    simp only [D, ← stationLeft_mul]
  · intro s A
    simp only [D, map_smul]
  · intro q p
    change J.left.pull (outer (b q) (b p)) = C.J.left.pull (F.split.left.pull (outer (b q) (b p)))
    rw [hJ, ← stationMarkBlock T₀ F₀ p q, ← stationMarkBlock T F p q]
    rw [← stationNumberBlock_map _ p q (pullOp U) (unitPull U) (stationMarkLift_pullMul U),
      ← stationNumberBlock_map _ p q C.J.left.pull C.J.left.total (fun A B => (stationLeft_mul C.J A B).symm)]
    simp only [stationNumberBlock, hMove]

/-- A small common lift transports the complete marked survivor algebra to the separate copies. -/
theorem stationMarkLift {M : ℝ} (hM : 0 < M) {η : ℕ → ℝ} (hη : ∀ N, 0 < η N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
    ∀ᶠ N : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {k : Scale N}
      (a : Shear c) (S : Sectors x.H) (b : WhiteBasis), x.θ.boundary = a.boundary S b →
    ∀ (w : Field x) {ι : Type} {Z : ι → Submodule ℂ RealFrameAmbient} [∀ i, CompleteSpace (Z i)]
      (P₀ : StationCopies x Z) (row : Fin k.s → ι), Function.Injective row →
    ∀ (g : AxisIndex k.Ports → Amp), Shift (fun i => g (i,false)) (fun i => g (i,true)) →
    (Fintype.card k.Ports:ℝ) ≤ M*(N:ℝ)^3 → (∀ i, normAmp (g i) ≤ M) →
    (∀ i, let V := Z (row i.1.2.1)
      ‖ampLp (g i) - V.starProjection (ampLp (g i))‖ ≤ η N) →
    ∀ T : Columns x.H (k.Ports → ℕ),
    (∀ i s n (v : T.rem.E), Graph (w.freeΦ (Real.sqrt 2 • g (i,s))).operator (T.V n v)
      (stationMomentStep s (n i) true • T.V (changeNumber n i (n i+1)) v +
       stationMomentStep s (n i) false • T.V (changeNumber n i (n i-1)) v)) →
    ∃ (T₀ : Columns x.H (k.Ports → ℕ)) (U : Unitary x.H x.H), StationLiftBound x U (4*ε N) ∧
      (∀ (i : k.Ports) n m, stationMarkMove T₀ i n m =
        (P₀.own (row i.2.1)).J.left.pull (stationMarkMove T i n m)) ∧
      ∀ (Q : Mask) (F : StationColumnFactor T (survivorMarkIndex k Q))
        (F₀ : StationColumnFactor T₀ (survivorMarkIndex k Q)) (X : Op (SurvivorNumber k Q)),
        pullOp U (F₀.split.left.pull X) = P₀.common.J.left.pull (F.split.left.pull X) := by
  have hPositive (N : ℕ) : 0 < 2*η N := mul_pos two_pos (hη N)
  have hRapid : rapid atTop (fun N : ℕ => (N:ℝ)) (fun N => 2*η N) := by
    intro p hp
    obtain ⟨K,hK,h⟩ := hr p hp
    refine ⟨2*K,mul_pos two_pos hK,?_⟩
    filter_upwards [h] with N hN
    rw [abs_mul, abs_of_pos two_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left hN zero_le_two
  obtain ⟨ε,hε,hRapidε,hN⟩ := stationMoveBudget QG.Scalar.Laboratory.faceOneDate_metaplecticFactor_nonneg
    hM.le hM hPositive hRapid
  refine ⟨ε,hε,hRapidε,?_⟩
  filter_upwards [hN] with N hBudget
  intro c x k a S b hx w ι Z _ P₀ row hrow g hg hSize hNorm hProjection T hT
  let f (i : AxisIndex k.Ports) := stationCopyAmp P₀.common.E (g i)
  let h (i : AxisIndex k.Ports) := stationCopyAmp (P₀.own (row i.1.2.1)).E (g i)
  have hgValid := stationAxis_valid hg
  have hf : Shift (fun i => f (i,false)) (fun i => f (i,true)) := stationCopyAmp_shift _ hg
  obtain ⟨hh,T₀,hT₀,hCopy⟩ := stationMarkCopy a S b hx w P₀ row hrow g hg T hT
  have hStartNorm (i : AxisIndex k.Ports) : normAmp (f i) ≤ M :=
    (stationCopyAmp_valid P₀.common.E (hgValid i)).2.2.trans_le (hNorm i)
  have hDiff (i : AxisIndex k.Ports) : normAmp (h i - f i) ≤ 2*η N :=
    (P₀.change (row i.1.2.1) (hgValid i)).trans
      (mul_le_mul_of_nonneg_left (hProjection i) zero_le_two)
  obtain ⟨hSmall,hLog,hCost⟩ := hBudget.2 _ (Nat.cast_nonneg _) hSize
  obtain ⟨U,hRows,hGraph⟩ := stationMoveFrames x _ _ _ _ hf hh hM.le (hPositive N).le
    (fun i => ⟨hStartNorm (i,false),hStartNorm (i,true)⟩)
    (fun i => ⟨hDiff (i,false),hDiff (i,true)⟩) hSmall hLog
  have hLift : StationLiftBound x U (4*ε N) := stationMoveLift x U (hε N) hBudget.1
    (fun v G hv => (hGraph v G hv).1.trans (mul_le_mul_of_nonneg_right hCost hv.1))
  have hLine := stationMoveLines f h U hRows
  have hhValid := stationAxis_valid (f := h) hh
  have hMove (i : k.Ports) (n m : ℕ) :
      pullOp U (stationMarkMove T₀ i n m) = P₀.common.J.left.pull (stationMarkMove T i n m) :=
    stationMarkLift_move P₀.common w U i (g := g) (h := h)
      (fun s => hgValid (i,s)) (fun s => hhValid (i,s))
      (fun s => hLine (i,s)) T T₀ (hT i) (hT₀ i) n m
  exact ⟨T₀,U,hLift,hCopy,stationMarkLift_survivor P₀.common U T T₀ hMove⟩

end QG.Scalar.Measurements.Stations
