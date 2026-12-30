import QG.Canonical.BlackHoles.LateRanges

/-! The assigned table, its block compression and the two pairs of shifts in Volume V. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical BigOperators

namespace QG.Canonical.BindingRanges
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

variable {c : Constants} {x : Realized c} {f : Factors x}
variable {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}

/-- Fourth-power scale in the marker convention of `Body.sectionWave`. -/
def scale (m : ℕ) : ℝ := (m : ℝ) ^ 4

def rowSpan (x : Realized c) (p : Body.Calibration b) (m : ℕ) (copy : Bool)
    (U : Set ℝ) : Set x.H.E :=
  closure (Submodule.span ℂ {v | ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ k, k ≠ n+3 → x.F.wave k v =ᵐ[volume] 0) ∧
    x.F.wave (n+3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard U g} : Set x.H.E)

/-- The block graph identifies the self-adjoint direct sum on the actual fixed
rows, extended by zero on their complement. The moving projection need only
reduce the scale decomposition. -/
structure Compression (M : Body.Assignment f p) where
  row : ℕ → Bool → Op x.H
  rowProjection : ∀ m copy, Body.project (row m copy)
  rowApart : Pairwise (fun i j : ℕ × Bool => row i.1 i.2 * row j.1 j.2 = 0)
  rowBeforeStart : ∀ m < M.first, ∀ copy, row m copy = 0
  rowRange : ∀ m ≥ M.first, ∀ copy, Set.range (row m copy) = rowSpan x p m copy Set.univ
  rowSum : ∀ copy v, HasSum (fun m => row m copy v) (M.P copy v)
  rowSpectral : ∀ m ≥ M.first, ∀ U, MeasurableSet U → ∀ copy,
    Commute (row m copy) (M.table.P U) ∧
      Set.range (M.table.P U * row m copy) = rowSpan x p m copy U
  movingScale : ∀ m, Commute (row m true) M.moving
  fixed : ℕ → Op x.H
  fixed_eq : ∀ m, fixed m = row m false + (row m true - row m true * M.moving)
  fixedProjection : ∀ m, Body.project (fixed m)
  fixedApart : Pairwise (fun m n => fixed m * fixed n = 0)
  fixedSum : ∀ v, HasSum (fun m => fixed m v) (M.fixed v)
  fixedBelow : ∀ m, fixed m * M.fixed = fixed m
  tableBlock : ℕ → Op x.H
  tableGraph : ∀ m v,
    Graph M.table.operator ((row m false + row m true) v) (tableBlock m v)
  blockSpectrum : ∀ m, M.compressed.P (Set.Icc (scale m - 8*(scale m)^(3/4:ℝ))
    (4*scale m)) * fixed m = fixed m
  blockSpectral : ∀ m U, MeasurableSet U → Commute (fixed m) (M.compressed.P U)
  sumGraph : ∀ v w, Graph M.compressed.operator v w ↔
    HasSum (fun m => (fixed m * tableBlock m * fixed m) v) w

/-- The direct sum is zero on the actual orthogonal complement. -/
theorem Compression.complement (C : Compression M) {v : x.H.E} (h : M.fixed v = 0) :
    Graph M.compressed.operator v 0 := by
  apply (C.sumGraph v 0).2
  have hfix (m : ℕ) : C.fixed m v = 0 := by
    have he := congrArg (fun P : Op x.H => P v) (C.fixedBelow m)
    simpa only [mul_apply_eq_comp, Function.comp_apply, h, map_zero] using he.symm
  simp only [mul_apply_eq_comp, hfix, map_zero]
  exact hasSum_zero

theorem Compression.fixesBlock (C : Compression M) (m : ℕ) (v : x.H.E) :
    M.fixed (C.fixed m v) = C.fixed m v := by
  have hs : HasSum (fun j => C.fixed j (C.fixed m v)) (C.fixed m (C.fixed m v)) := by
    apply hasSum_single m
    intro i hi
    simpa only [mul_apply_eq_comp, zero_apply] using
      congrArg (fun P : Op x.H => P v) (C.fixedApart hi)
  have he := (C.fixedSum (C.fixed m v)).unique hs
  have hp : C.fixed m (C.fixed m v) = C.fixed m v :=
    congrArg (fun P : Op x.H => P v) (C.fixedProjection m).2
  exact he.trans hp

theorem Compression.fixesGraph (C : Compression M) {v w : x.H.E}
    (h : Graph M.compressed.operator v w) : M.fixed w = w := by
  have hs := (C.sumGraph v w).1 h
  have hm := hs.mapL M.fixed
  simp only [mul_apply_eq_comp, C.fixesBlock] at hm hs
  exact hm.unique hs

/-- Truncate the block graph on finite subsets of the fourth-power scales.
The component orthogonal to the fixed rows has graph value zero. -/
theorem Compression.finiteGraph (C : Compression M) {v w : x.H.E}
    (h : Graph M.compressed.operator v w) :
    ∃ u z : Finset ℕ → x.H.E, Tendsto u atTop (𝓝 v) ∧ Tendsto z atTop (𝓝 w) ∧
      ∀ s, Graph M.compressed.operator (u s) (z s) ∧ ∀ m ∉ s, C.fixed m (u s) = 0 := by
  let u (s : Finset ℕ) := v - M.fixed v + ∑ m ∈ s, C.fixed m v
  let z (s : Finset ℕ) := ∑ m ∈ s, (C.fixed m * C.tableBlock m * C.fixed m) v
  have hsum := C.fixedSum v
  change Tendsto (fun s : Finset ℕ => ∑ m ∈ s, C.fixed m v) atTop (𝓝 (M.fixed v)) at hsum
  refine ⟨u, z, ?_, (C.sumGraph v w).1 h, ?_⟩
  · have hc : Tendsto (fun _ : Finset ℕ => v - M.fixed v) atTop (𝓝 (v - M.fixed v)) :=
      tendsto_const_nhds
    simpa only [u, sub_add_cancel] using hc.add hsum
  intro s
  have hfixed (m : ℕ) : C.fixed m (u s) = if m ∈ s then C.fixed m v else 0 := by
    have hle : C.fixed m (M.fixed v) = C.fixed m v :=
      congrArg (fun P : Op x.H => P v) (C.fixedBelow m)
    have hsum' : ∑ n ∈ s, C.fixed m (C.fixed n v) =
        if m ∈ s then C.fixed m v else 0 := by
      calc
        _ = ∑ n ∈ s, if m = n then C.fixed m v else 0 := by
          apply Finset.sum_congr rfl
          intro n _
          by_cases he : m = n
          · subst n
            simpa only [mul_apply_eq_comp, eq_self, ite_true] using
              congrArg (fun P : Op x.H => P v) (C.fixedProjection m).2
          · simpa [mul_apply_eq_comp, he] using
              congrArg (fun P : Op x.H => P v) (C.fixedApart he)
        _ = _ := by simp
    simpa only [u, map_add, map_sub, hle, sub_self, zero_add, map_sum] using hsum'
  constructor
  · apply (C.sumGraph (u s) (z s)).2
    have hsum' : HasSum (fun m => (C.fixed m * C.tableBlock m * C.fixed m) (u s))
        (∑ m ∈ s, (C.fixed m * C.tableBlock m * C.fixed m) (u s)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro m hm
      simp [mul_apply_eq_comp, hfixed, hm]
    convert hsum' using 1
    apply Finset.sum_congr rfl
    intro m hm
    simp [mul_apply_eq_comp, hfixed, hm]
  · intro m hm
    simpa [hm] using hfixed m

/-- The assigned energy strip. Its width is independent of any refined
late-clock comparison. -/
def stripWindow (j : ℕ) : Set ℝ := Set.Ico (j : ℝ) (j+1)

/-- The centred shape is invariant under simultaneous translations and
positive rescaling of the momenta. It retains orientation. -/
def centred {n : ℕ} (k : Shell n) : Shell n :=
  fun i => k i - (n : ℝ)⁻¹ • ∑ j, k j

def shape {n : ℕ} (k : Shell n) : Shell n :=
  fun i => (∑ j, ‖centred k j‖)⁻¹ • centred k i

def balanced {n : ℕ} (y : Shell n) : Prop :=
  (∑ i, y i) = 0 ∧ (∑ i, ‖y i‖) = 1 ∧
  (∀ i, (165/1000 : ℝ) < ‖y i‖) ∧
  Pairwise (fun i j => ‖y i‖ ≠ ‖y j‖ ∧
    ‖y i‖⁻¹ • y i ≠ ‖y j‖⁻¹ • y j) ∧
  (∀ a : Fin 3 → Fin n, Function.Injective a → AffineIndependent ℝ (y ∘ a)) ∧
  ∀ a : Fin 4 → Fin n, Function.Injective a → AffineIndependent ℝ (y ∘ a)

/-- A physical shape set and its reflected mate. -/
structure Patch (n : ℕ) where
  side : Set (Shell n)
  measurable : MeasurableSet side
  opposite : Disjoint side ((fun y : Shell n => -y) '' side)
  geometry : ∀ y ∈ side, balanced y

def Patch.shapes {n : ℕ} (P : Patch n) :=
  P.side ∪ (fun y : Shell n => -y) '' P.side

def scalarLegs {n : ℕ} (c : Constants) (k : Shell n) (σ : Spins n) : Prop :=
  ∀ i, σ i = sc ∧
    frequency c (k i) / Body.energy c k ∈ Set.Ioo (1/10 : ℝ) (24/100)

def Patch.wave {n : ℕ} (P : Patch n) (x : Realized c) (I : Set ℝ)
    (v : x.H.E) : Prop :=
  ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
    Body.energy c k ∈ I ∧ ‖Body.momentum c k‖ < Body.energy c k/10 ∧
    shape k ∈ P.shapes ∧ scalarLegs c k σ

structure Vacancy (x : Realized c) (I : Set ℝ) where
  five : Patch 5
  six : Patch 6

def Vacancy.reads {I : Set ℝ} (V : Vacancy x I) (v : x.H.E) : Prop :=
  (∀ n, n ≠ 5 → n ≠ 6 → x.F.wave n v =ᵐ[volume] 0) ∧
  V.five.wave x I v ∧ V.six.wave x I v

def Vacancy.apart {I K : Set ℝ} (V : Vacancy x I) (W : Vacancy x K) : Prop :=
  Disjoint V.five.shapes W.five.shapes ∧ Disjoint V.six.shapes W.six.shapes

/-- Translation covariance is imposed on the maps between the actual
momentum fibres, including the full multiplicities. -/
def MomentumMap (T : Op x.H) : Prop :=
  ∀ U : Set Space3, MeasurableSet U →
    Commute T (x.F.charge.P (Prod.snd ⁻¹' U))

/-- Orthogonal levels of a unilateral shift, indexed within each level by
the source block or spectral bin. On the complement of the sum the shift
acts as the identity. -/
structure Chain (x : Realized c) (ι : Type) (S : Iso x.H x.H) where
  level : ℕ → ι → Op x.H
  projection : ∀ j i, Body.project (level j i)
  apart : Pairwise (fun i j : ℕ × ι => level i.1 i.2 * level j.1 j.2 = 0)
  step : ∀ j i, S.toContinuousLinearMap * level j i * S.toContinuousLinearMap.adjoint =
    level (j+1) i
  identityOutside : ∀ v, (∀ j i, level j i v = 0) → S v = v
  momentum : MomentumMap S.toContinuousLinearMap
  symmetry : S x.F.o = x.F.o ∧
    (∀ v, S (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (S v)) ∧
    (∀ v, S (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (S v)) ∧
    ∀ A : Lorentz, A.L (1,0) = (1,0) → ∀ v, S (x.F.boost A v) = x.F.boost A (S v)

/-- The first pair of shifts, attached to the binding and the compressed
rows of a single assignment. Each installed level carries the assigned
strip, and each source copy carries the enclosing scale's kinetic weight. -/
structure Binding (M : Body.Assignment f p) where
  compression : Compression M
  firstChain : Chain x ℕ M.I₁
  assignedChain : Chain x (ℕ × ℕ) M.I₂
  firstHead : firstChain.level 0 = compression.fixed
  assignedHead : ∀ m i, assignedChain.level 0 (m,i) =
    pullOp f.binding.symm (M.compressed.P (stripWindow i) * compression.fixed m)
  assignedCover : ∀ m v, HasSum
    (fun i : ℕ => M.compressed.P (stripWindow i) (compression.fixed m v)) (compression.fixed m v)
  firstStrip : ℕ → ℕ
  firstWeight : ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ m ≥ M.first,
    lo * (scale m)^(5/3:ℝ) ≤ firstStrip m ∧
      (firstStrip m : ℝ)+1 ≤ hi * (scale m)^(5/3:ℝ)
  firstVacancy : ∀ m, ℕ → Vacancy x (stripWindow (firstStrip m))
  firstWave : ∀ m j v, (firstVacancy m j).reads (firstChain.level (j+1) m v)
  assignedVacancy : ∀ (i : ℕ), ℕ → ℕ → Vacancy x (stripWindow i)
  assignedWave : ∀ m i j v, (assignedVacancy i m j).reads (assignedChain.level j (m,i) v)
  firstApart : Pairwise (fun i j : ℕ × ℕ =>
    (firstVacancy i.1 i.2).apart (firstVacancy j.1 j.2))
  assignedApart : Pairwise (fun i j : ℕ × ℕ × ℕ =>
    (assignedVacancy i.1 i.2.1 i.2.2).apart (assignedVacancy j.1 j.2.1 j.2.2))
  across : ∀ m n i j k, (firstVacancy m j).apart (assignedVacancy i n k)

/-- The physical support of a compressed assigned-strip vector. -/
theorem Binding.installedWave (D : Binding M) (m i : ℕ) (v : x.H.E)
    (h : M.compressed.P (stripWindow i) (D.compression.fixed m v) = v) :
    (D.assignedVacancy i m 0).reads (f.binding v) := by
  have he : D.assignedChain.level 0 (m,i) (f.binding v) = f.binding v := by
    simp only [D.assignedHead, pullOp, unitaryOp, mul_apply_eq_comp,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.symm_apply_apply, h]
  simpa only [he] using D.assignedWave m i 0 (f.binding v)

theorem Chain.adjointFixed {ι : Type} {S : Iso x.H x.H} (C : Chain x ι S) {v : x.H.E}
    (hv : ∀ j i, C.level j i v = 0) : S.toContinuousLinearMap.adjoint v = v := by
  have h := congrArg (fun T : Op x.H => T v) S.adjoint_comp_self
  change S.toContinuousLinearMap.adjoint (S v) = v at h
  rwa [C.identityOutside v hv] at h

theorem Chain.reverseStep {ι : Type} {S : Iso x.H x.H} (C : Chain x ι S)
    (j : ℕ) (i : ι) :
    S.toContinuousLinearMap.adjoint * C.level (j+1) i * S.toContinuousLinearMap =
      C.level j i := by
  have h : S.toContinuousLinearMap.adjoint * S.toContinuousLinearMap = 1 :=
    S.adjoint_comp_self
  rw [← C.step j i, ← mul_assoc S.toContinuousLinearMap.adjoint
    (S.toContinuousLinearMap * C.level j i) S.toContinuousLinearMap.adjoint,
    ← mul_assoc S.toContinuousLinearMap.adjoint S.toContinuousLinearMap (C.level j i),
    h, one_mul, mul_assoc, h, mul_one]

/-- The actual binding acts as the identity outside the two vacancy chains. -/
theorem Binding.identityOutside (D : Binding M) {v : x.H.E}
    (h₁ : ∀ j m, D.firstChain.level j m v = 0)
    (h₂ : ∀ j i, D.assignedChain.level j i v = 0) : f.binding v = v := by
  have h : M.fixed v = 0 := by
    apply (D.compression.fixedSum v).unique
    have hz (m : ℕ) : D.compression.fixed m v = 0 := by
      simpa only [D.firstHead] using h₁ 0 m
    simp only [hz]
    exact hasSum_zero
  simpa only [h, map_zero, zero_add, D.firstChain.adjointFixed h₁,
    D.assignedChain.identityOutside v h₂] using M.completion.2.2 v

/-- The old defect and the two families of copies used by the second
unilateral-shift pair. `lateCopy` starts after the full late-clock head. -/
inductive MovingPatch where
  | oldCopy (j depth : ℕ)
  | lateCopy (j depth : ℕ)
  | defect (j : ℕ)

def MovingPatch.window (key : MovingPatch) (old late : ℕ → ℕ)
    (defect : ℕ → ℝ) : Set ℝ :=
  match key with
  | .oldCopy j _ => Set.Ico (old j : ℝ) (old j+1)
  | .lateCopy j _ => Set.Ico (late j : ℝ) (late j+1)
  | .defect j => Set.Icc (defect j) (defect j+1)

/-- The second pair acts on the full old image and on its full late-clock
range. Their heads are exactly those of `LateRanges.OldImage`. -/
structure Moving {Q : ℕ → Op x.H} (O : LateRanges.OldImage M Q) where
  Iold : Iso x.H x.H
  Ilate : Iso x.H x.H
  oldChain : Chain x ℕ Iold
  lateChain : Chain x ℕ Ilate
  oldHead : ∀ j, oldChain.level 0 j = pullOp f.occupied (Q j)
  lateHead : lateChain.level 0 = Q
  orbit : ∀ v, f.occupied v =
    f.occupied (O.image v) + Ilate (Iold.toContinuousLinearMap.adjoint v)
  oldStrip : ℕ → ℕ
  lateStrip : ℕ → ℕ
  weights : ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ j,
    lo * (r j)^(5/3:ℝ) ≤ oldStrip j ∧ (oldStrip j : ℝ)+1 ≤ hi * (r j)^(5/3:ℝ) ∧
    lo * r j ≤ lateStrip j ∧ (lateStrip j : ℝ)+1 ≤ hi * r j
  patch : ∀ key : MovingPatch,
    Vacancy x (key.window oldStrip lateStrip O.lower)
  apart : Pairwise (fun i j => (patch i).apart (patch j))
  oldWave : ∀ j k v, (patch (.oldCopy j k)).reads (oldChain.level (k+1) j v)
  lateWave : ∀ j k v, (patch (.lateCopy j k)).reads (lateChain.level (k+1) j v)
  oldDefect : ∀ j v, (patch (.defect j)).reads ((1-M.moving) (f.occupied.symm (Q j v)))

theorem Moving.identityOutside {Q : ℕ → Op x.H} {O : LateRanges.OldImage M Q}
    (D : Moving O) {v : x.H.E}
    (h₁ : ∀ j i, D.oldChain.level j i v = 0)
    (h₂ : ∀ j i, D.lateChain.level j i v = 0) : f.occupied v = v := by
  have hz (j : ℕ) : Q j (f.occupied v) = 0 := by
    have he := h₁ 0 j
    rw [D.oldHead] at he
    simpa only [pullOp, unitaryOp, mul_apply_eq_comp,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.apply_symm_apply,
      map_zero] using congrArg f.occupied he
  have h : O.image v = 0 := by
    have ht := O.original (f.occupied v)
    simp only [hz, LinearIsometryEquiv.symm_apply_apply] at ht
    simpa only [map_zero, LinearIsometryEquiv.symm_apply_apply] using
      congrArg f.occupied.symm (ht.unique hasSum_zero)
  simpa only [h, map_zero, zero_add, D.oldChain.adjointFixed h₁,
    D.lateChain.identityOutside v h₂] using D.orbit v

/-- The reserves created for the later emission have their own physical
patches at (8r) and (16r). -/
def emissionPrice (output : Bool) (j : ℕ) : ℝ := (if output then 16 else 8) * r j

structure LaterVacancies (f : Factors x) (D₀ A : ℕ → Op x.H) where
  patch : ∀ (output : Bool) (j : ℕ),
    Vacancy x (Set.Ico (emissionPrice output j) (emissionPrice output j+1))
  apart : Pairwise (fun i j : Bool × ℕ => (patch i.1 i.2).apart (patch j.1 j.2))
  defect : ∀ j v, (patch false j).reads (D₀ j v)
  output : ∀ j v, (patch true j).reads (f.emission (A j v))

/-- Simultaneous vacancy choices on the actual binding and old placement.
The late columns are in the region where the binding is the identity. -/
structure Compatible (D : Binding M) {Q : ℕ → Op x.H} {O : LateRanges.OldImage M Q}
    (E : Moving O) {D₀ A : ℕ → Op x.H} (L : LaterVacancies f D₀ A) : Prop where
  firstApart : ∀ m j i, (D.firstVacancy m j).apart (E.patch i)
  assignedApart : ∀ i m j k, (D.assignedVacancy i m j).apart (E.patch k)
  bindingLate : ∀ j v, f.binding (Q j v) = Q j v
  laterFirstApart : ∀ m j side k, (D.firstVacancy m j).apart (L.patch side k)
  laterAssignedApart : ∀ i m j side k, (D.assignedVacancy i m j).apart (L.patch side k)
  laterMovingApart : ∀ i side k, (E.patch i).apart (L.patch side k)

end QG.Canonical.BindingRanges
