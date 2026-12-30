import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingOrderedCoefficients

/-! Block permutations of the physical ordered momentum and spin law. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Canonical.ReserveFibre
open scoped Classical ENNReal

namespace QG.Scalar.Binding.MovingOrderedPermutations

open HardFibreProduct MovingOrderedCoefficients
open MovingBlockSymmetrization (OrderedBlocks blockPerm orderedCoefficient)
open private branch branch_measurableEmbedding measurable_sigmaBranch occupationMeasure_eq
  from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private index sumBlockPerm appendBlocks appendBlocks_at appendBlocks_preserving appendMeasurableEquiv
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

private def coordinatePermute {m : ℕ} (V : Type*) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin m → V) where
  toFun f := f ∘ π
  invFun f := f ∘ π.symm
  left_inv f := by funext i; simp [Function.comp_def]
  right_inv f := by funext i; simp [Function.comp_def]

private theorem coordinatePermute_measurable {m : ℕ} {V : Type*} [MeasurableSpace V]
    (π : Equiv.Perm (Fin m)) : Measurable (coordinatePermute V π) :=
  Measurable.of_eval fun i => measurable_pi_apply (π i)

/-- Permute the two labelled coordinates within each occupation. -/
def occupationPermute (π : ∀ k : ℕ, Equiv.Perm (Fin k)) : Equiv.Perm Occupation :=
  Equiv.sigmaCongrRight fun k =>
    (coordinatePermute Space3 (π k)).prodCongr (coordinatePermute Component (π k))

private theorem occupationPermute_measurable (π : ∀ k : ℕ, Equiv.Perm (Fin k)) :
    Measurable (occupationPermute π) := by
  intro A hA
  change MeasurableSet[⨅ k, MeasurableSpace.map (Sigma.mk k) inferInstance]
    (occupationPermute π ⁻¹' A)
  rw [MeasurableSpace.measurableSet_iInf]
  intro k
  exact ((measurable_sigmaBranch k).comp
    ((coordinatePermute_measurable (π k)).prodMap (coordinatePermute_measurable (π k)))) hA

private abbrev spinPermute (π : ∀ k : ℕ, Equiv.Perm (Fin k)) : Equiv.Perm WaveIndex :=
  Equiv.sigmaCongrRight fun k => coordinatePermute Component (π k)

/-- The occupation permutation preserves physical Lebesgue and counting measure. -/
theorem occupationPermute_preserving (π : ∀ k : ℕ, Equiv.Perm (Fin k)) :
    MeasurePreserving (occupationPermute π) occupationMeasure occupationMeasure := by
  have hm := occupationPermute_measurable π
  refine ⟨hm, ?_⟩
  rw [occupationMeasure_eq, Measure.map_sum hm.aemeasurable]
  calc
    _ = Measure.sum (fun i : WaveIndex => Measure.map (branch (spinPermute π i)) (waveMeasure i)) := by
      congr 1
      funext i
      have hbranch := (branch_measurableEmbedding i).measurable
      have hshell := shell_perm_preserving (π i.1)
      exact (Measure.map_map (μ := waveMeasure i) hm hbranch).trans
        ((Measure.map_map (μ := waveMeasure i) (branch_measurableEmbedding (spinPermute π i)).measurable
          hshell.measurable).symm.trans (congrArg (Measure.map (branch (spinPermute π i))) hshell.map_eq))
    _ = _ := by
      ext A hA
      simp only [Measure.sum_apply _ hA]
      exact (spinPermute π).tsum_eq
        (fun i => Measure.map (branch i) (waveMeasure i) A)

variable {n k l : ℕ}

/-- Apply one permutation to each block, with separate families for the
travelling and filling occupations. -/
def orderedPermute (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin (n + 1)))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) : Equiv.Perm (OrderedOccupation n) :=
  (occupationPermute travel).prodCongr
    ((coordinatePermute Space3 hard).prodCongr (occupationPermute filling))

theorem orderedPermute_preserving (travel : ∀ k : ℕ, Equiv.Perm (Fin k))
    (hard : Equiv.Perm (Fin (n + 1))) (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) :
    MeasurePreserving (orderedPermute travel hard filling) (orderedMeasure n) (orderedMeasure n) :=
  (occupationPermute_preserving travel).prod
    ((shell_perm_preserving hard).prod (occupationPermute_preserving filling))

/-- The momentum part of the permutation after fixing the two occupation counts. -/
def permuteMomenta {h : ℕ} (t : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin h))
    (f : Equiv.Perm (Fin l)) (p : Shell k × Shell h × Shell l) : Shell k × Shell h × Shell l :=
  (p.1 ∘ t, p.2.1 ∘ b, p.2.2 ∘ f)

private theorem permuteMomenta_preserving (t : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin (n + 1)))
    (f : Equiv.Perm (Fin l)) (σ : Spins k) (τ : Spins l) :
    MeasurePreserving (permuteMomenta t b f)
      (branchMeasure n ⟨k,σ⟩ ⟨l,τ⟩) (branchMeasure n ⟨k,σ ∘ t⟩ ⟨l,τ ∘ f⟩) :=
  (shell_perm_preserving t).prod ((shell_perm_preserving b).prod (shell_perm_preserving f))

theorem orderedPermute_branch (travel : ∀ k : ℕ, Equiv.Perm (Fin k))
    (hard : Equiv.Perm (Fin (n + 1))) (filling : ∀ l : ℕ, Equiv.Perm (Fin l))
    (σ : Spins k) (τ : Spins l) (p : Shell k × Shell (n + 1) × Shell l) :
    orderedPermute travel hard filling (orderedBranch n ⟨k,σ⟩ ⟨l,τ⟩ p) =
      orderedBranch n ⟨k,σ ∘ travel k⟩ ⟨l,τ ∘ filling l⟩
        (permuteMomenta (travel k) hard (filling l) p) := rfl

/-- Pullback by an ordered block permutation on the physical L² class. -/
def pullback (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin (n + 1)))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) :
    Lp ℂ 2 (orderedMeasure n) →ₗᵢ[ℂ] Lp ℂ 2 (orderedMeasure n) :=
  Lp.compMeasurePreservingₗᵢ ℂ (orderedPermute travel hard filling)
    (orderedPermute_preserving travel hard filling)

theorem pullback_ae (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin (n + 1)))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) (f : Lp ℂ 2 (orderedMeasure n)) :
    (pullback travel hard filling f : OrderedOccupation n → ℂ) =ᵐ[orderedMeasure n]
      fun e => f (orderedPermute travel hard filling e) :=
  Lp.coeFn_compMeasurePreserving f (orderedPermute_preserving travel hard filling)

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Extracting the pullback permutes both momenta and spin labels on a fixed branch. -/
theorem extract_pullback_ae (travel : ∀ k : ℕ, Equiv.Perm (Fin k)) (hard : Equiv.Perm (Fin (n + 1)))
    (filling : ∀ l : ℕ, Equiv.Perm (Fin l)) (R : E →ₗ[ℂ] Lp ℂ 2 (orderedMeasure n)) (u : E)
    (σ : Spins k) (τ : Spins l) :
    (fun p => extract ((pullback travel hard filling).toLinearMap.comp R) u k l p σ τ)
      =ᵐ[branchMeasure n ⟨k,σ⟩ ⟨l,τ⟩] fun p =>
        extract R u k l (permuteMomenta (travel k) hard (filling l) p) (σ ∘ travel k) (τ ∘ filling l) := by
  refine (extract_ae_of ((pullback travel hard filling).toLinearMap.comp R) u
    (pullback_ae travel hard filling (R u)) σ τ).trans ?_
  simpa only [Filter.EventuallyEq, orderedPermute_branch] using
    (permuteMomenta_preserving (travel k) hard (filling l) σ τ).quasiMeasurePreserving.ae
      (extract_ae R u (σ ∘ travel k) (τ ∘ filling l)).symm

/-- Extend a permutation at one count by the identity at all other counts. -/
def atCount (t : Equiv.Perm (Fin k)) (j : ℕ) : Equiv.Perm (Fin j) :=
  if h : j = k then h.symm ▸ t else Equiv.refl _

@[simp] theorem atCount_self (t : Equiv.Perm (Fin k)) : atCount t k = t := by
  simp [atCount]

private theorem appendBlocks_permute {V : Type*} {h : ℕ} (t : Equiv.Perm (Fin k))
    (b : Equiv.Perm (Fin h)) (f : Equiv.Perm (Fin l)) (p : (Fin k → V) × (Fin h → V) × (Fin l → V)) :
    appendBlocks k h l p ∘ blockPerm t b f =
      appendBlocks k h l (p.1 ∘ t, p.2.1 ∘ b, p.2.2 ∘ f) := by
  funext i
  obtain ⟨j, rfl⟩ := (index k h l).surjective i
  have he : blockPerm t b f (index k h l j) = index k h l (sumBlockPerm (t,b,f) j) := by
    simp [blockPerm, Equiv.permCongr_apply]
  rw [Function.comp_apply, he, appendBlocks_at, appendBlocks_at]
  rcases j with j | (j | j) <;> rfl

/-- Invariance of the physical L² class implies the exact permutation clause
of `OrderedBlocks` for the corresponding whole-shell coefficient. -/
theorem extract_orderedCoefficient_permute (R : E →ₗ[ℂ] Lp ℂ 2 (orderedMeasure n)) (u : E)
    (t : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin (n + 1))) (f : Equiv.Perm (Fin l))
    (hinv : pullback (atCount t) b (atCount f) (R u) = R u) :
    ∀ᵐ p : Shell (k + ((n + 1) + l)) ∂volume, ∀ σ,
      orderedCoefficient (extract R u k l) (p ∘ blockPerm t b f) (σ ∘ blockPerm t b f) =
        orderedCoefficient (extract R u k l) p σ := by
  let ev := appendMeasurableEquiv k (n + 1) l
  have hmap := (appendBlocks_preserving k (n + 1) l).map_eq
  change Measure.map ev _ = volume at hmap
  rw [← hmap, ev.measurableEmbedding.ae_map_iff]
  have hbranch (σ : Spins k) (τ : Spins l) :
      ∀ᵐ p ∂branchMeasure n ⟨k,σ⟩ ⟨l,τ⟩,
        extract R u k l p σ τ =
          extract R u k l (permuteMomenta t b f p) (σ ∘ t) (τ ∘ f) := by
    simpa only [Filter.EventuallyEq, extract, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      hinv, atCount_self] using extract_pullback_ae (atCount t) b (atCount f) R u σ τ
  filter_upwards [ae_all_iff.mpr fun σ : Spins k => ae_all_iff.mpr fun τ : Spins l => hbranch σ τ]
    with p hp σ
  obtain ⟨s, rfl⟩ := (appendBlocks k (n + 1) l).surjective σ
  change orderedCoefficient (extract R u k l) (appendBlocks k (n + 1) l p ∘ blockPerm t b f)
      (appendBlocks k (n + 1) l s ∘ blockPerm t b f) =
    orderedCoefficient (extract R u k l) (appendBlocks k (n + 1) l p) (appendBlocks k (n + 1) l s)
  rw [appendBlocks_permute, appendBlocks_permute]
  have hscalar : s.2.1 ∘ b = (fun _ => sc) ↔ s.2.1 = (fun _ => sc) := by
    constructor
    · intro hs
      funext i
      obtain ⟨j,rfl⟩ := b.surjective i
      exact congrFun hs j
    · intro hs
      rw [hs]
      rfl
  simp only [orderedCoefficient, Equiv.symm_apply_apply, hscalar]
  split
  · exact (hp s.1 s.2.2).symm
  · rfl

/-- Reordering the blocks leaves the physical hard energy and centre momentum unchanged. -/
theorem centreTotals_orderedPermute (c : Constants) (travel : ∀ k : ℕ, Equiv.Perm (Fin k))
    (hard : Equiv.Perm (Fin (n + 1))) (filling : ∀ l : ℕ, Equiv.Perm (Fin l))
    (e : OrderedOccupation n) :
    centreTotals c (orderedPermute travel hard filling e).2 = centreTotals c e.2 := by
  rcases e with ⟨q,h,⟨l,p,σ⟩⟩
  have he : Body.energy c (h ∘ hard) = Body.energy c h :=
    Equiv.sum_comp hard (fun j => frequency c (h j))
  have hm : Body.momentum c (h ∘ hard) = Body.momentum c h :=
    congrArg (c.length • ·) (Equiv.sum_comp hard h)
  have hf : Body.momentum c (p ∘ filling l) = Body.momentum c p :=
    congrArg (c.length • ·) (Equiv.sum_comp (filling l) p)
  change (Body.energy c (h ∘ hard), Body.momentum c (h ∘ hard) + Body.momentum c (p ∘ filling l)) =
    (Body.energy c h, Body.momentum c h + Body.momentum c p)
  rw [he, hm, hf]

/-- The action on the physical graph changes only the ordered occupation. -/
theorem physicalGraph_orderedPermute (c : Constants) (travel : ∀ k : ℕ, Equiv.Perm (Fin k))
    (hard : Equiv.Perm (Fin (n + 1))) (filling : ∀ l : ℕ, Equiv.Perm (Fin l))
    (e : OrderedOccupation n) :
    physicalGraph c (orderedPermute travel hard filling e) =
      ((physicalGraph c e).1, orderedPermute travel hard filling e) :=
  Prod.ext (centreTotals_orderedPermute c travel hard filling e) rfl

end QG.Scalar.Binding.MovingOrderedPermutations
