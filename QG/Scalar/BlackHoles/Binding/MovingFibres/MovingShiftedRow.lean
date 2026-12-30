import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerFilling
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

/-! Shifted row membership for the normalized moving attachment. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (rowSpan scale)
open scoped BigOperators Classical

namespace QG.Scalar.Binding.MovingShiftedRow

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

/-- The summand of the frozen section with the primary triple in the last three slots. -/
def orderedTerm (p : Body.Calibration b) (c : Constants) {n : ℕ} (A : ℝ)
    (copy hard : Bool) (U : Set ℝ) (g : Space3 → Sector n) : Sector (n + 3) :=
  fun k σ =>
    let y := k ∘ Fin.natAdd n
    let z := k ∘ Fin.castAdd 3
    let q := Body.momentum c y
    if (∀ i : Fin 3, σ (Fin.natAdd n i) = sc) ∧
        Body.row p c A copy hard q z (σ ∘ Fin.castAdd 3) ∧ Body.price p c A hard z ∈ U then
      (∏ i, Body.marker A copy (frequency c (y i))) * g q z (σ ∘ Fin.castAdd 3)
    else 0

/-- The normalization of the physical symmetrization is absorbed by the
residual coefficient of the frozen section. -/
theorem symmetrize_eq_sectionWave {n : ℕ} {A : ℝ} {copy hard : Bool} {U : Set ℝ}
    {g : Space3 → Sector n} {u : Sector (n + 3)} (β : ℂ)
    (hu : u =ᵐ[volume] orderedTerm p c A copy hard U g) :
    (β • symmetrize u) =ᵐ[volume] Body.sectionWave p x A copy hard U
      (fun q k σ => (β / ((n + 3).factorial : ℂ)) * g q k σ) := by
  have he : ∀ᵐ k : Shell (n + 3) ∂volume, ∀ π : Equiv.Perm (Fin (n + 3)),
      u (k ∘ π) = orderedTerm p c A copy hard U g (k ∘ π) :=
    ae_all_iff.2 fun π => (QG.Boson.shell_perm_preserving π).quasiMeasurePreserving.ae hu
  filter_upwards [he] with k hk
  funext σ
  change β * ((∑ π : Equiv.Perm (Fin (n + 3)), u (k ∘ π) (σ ∘ π)) /
    ((n + 3).factorial : ℂ)) = ∑ π : Equiv.Perm (Fin (n + 3)),
      orderedTerm p c A copy hard U (fun q k σ => (β / ((n + 3).factorial : ℂ)) * g q k σ)
        (k ∘ π) (σ ∘ π)
  rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro π _
  rw [hk π]
  simp only [orderedTerm]
  split
  · ring
  · simp

/-- Where an ordered coefficient is supported on the frozen row and price
tests, its scalar marker factorization gives exactly the frozen summand. -/
theorem orderedTerm_of_factor {n : ℕ} {A : ℝ} {copy hard : Bool} {U : Set ℝ}
    {g : Space3 → Sector n} {u : Sector (n + 3)}
    (hfactor : ∀ᵐ k : Shell (n + 3) ∂volume, ∀ σ,
      let y := k ∘ Fin.natAdd n
      let z := k ∘ Fin.castAdd 3
      let q := Body.momentum c y
      u k σ = if ∀ i : Fin 3, σ (Fin.natAdd n i) = sc then
        (∏ i, Body.marker A copy (frequency c (y i))) * g q z (σ ∘ Fin.castAdd 3)
      else 0)
    (hsupport : ∀ᵐ k : Shell (n + 3) ∂volume, ∀ σ, u k σ ≠ 0 →
      let y := k ∘ Fin.natAdd n
      let z := k ∘ Fin.castAdd 3
      Body.row p c A copy hard (Body.momentum c y) z (σ ∘ Fin.castAdd 3) ∧
        Body.price p c A hard z ∈ U) :
    u =ᵐ[volume] orderedTerm p c A copy hard U g := by
  filter_upwards [hfactor, hsupport] with k hk hs
  funext σ
  simp only [orderedTerm]
  split
  · rename_i h
    have he := hk σ
    dsimp only at he
    rw [ite_eq_left h.1] at he
    exact he
  · rename_i h
    by_contra hn
    have hscalar : ∀ i : Fin 3, σ (Fin.natAdd n i) = sc := by
      by_contra hns
      have he := hk σ
      dsimp only at he
      rw [ite_eq_right hns] at he
      exact hn he
    exact h ⟨hscalar, hs σ hn⟩

/-- A realized sector with the exact frozen wave belongs to the shifted row. -/
theorem mem_rowSpan_of_sectionWave {m n : ℕ} {U : Set ℝ} {hard : Bool}
    {g : Space3 → Sector n} {v : x.H.E}
    (hzero : ∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0)
    (hsection : x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) true hard U g) :
    v ∈ rowSpan x p m true U := by
  exact subset_closure (Submodule.subset_span ⟨n, g, hard, hzero, hsection⟩)

private theorem symmetrize_relabel {n : ℕ} (u : Sector n) (ρ : Equiv.Perm (Fin n)) :
    symmetrize (fun k σ => u (k ∘ ρ) (σ ∘ ρ)) = symmetrize u := by
  funext k σ
  unfold symmetrize
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight ρ) (fun π : Equiv.Perm (Fin n) => u (k ∘ π) (σ ∘ π))

private theorem cast_symmetrize {l n : ℕ} (h : l = n) (u : Sector l) (β : ℂ) :
    (h ▸ (β • symmetrize u) : Sector n) = β • symmetrize (h ▸ u) := by
  cases h
  rfl

private theorem cast_wave_ae {l n : ℕ} (h : l = n) {u : Sector l} {v : x.H.E}
    (hw : x.F.wave l v =ᵐ[volume] u) :
    x.F.wave n v =ᵐ[volume] (h ▸ u) := by
  cases h
  exact hw

/-- The actual three-block normalization is compatible with the shifted
row, for any labeling that puts the primary triple last. -/
theorem mem_rowSpan_of_assemble {m n t h l : ℕ} {U : Set ℝ}
    {u : Sector (t + (h + l))} {g : Space3 → Sector n} {v : x.H.E}
    (hsize : t + (h + l) = n + 3) (ρ : Equiv.Perm (Fin (n + 3)))
    (hzero : ∀ j, j ≠ t + (h + l) → x.F.wave j v =ᵐ[volume] 0)
    (hwave : x.F.wave (t + (h + l)) v =ᵐ[volume] MovingBlockSymmetrization.assemble u)
    (hfact : (fun k σ => (hsize ▸ u : Sector (n + 3)) (k ∘ ρ) (σ ∘ ρ)) =ᵐ[volume]
      orderedTerm p c (scale m) true true U g) :
    v ∈ rowSpan x p m true U := by
  have he := cast_wave_ae hsize hwave
  rw [MovingBlockSymmetrization.assemble, cast_symmetrize, ← symmetrize_relabel (hsize ▸ u) ρ] at he
  exact mem_rowSpan_of_sectionWave (fun j hj => hzero j (fun h => hj (h.trans hsize)))
    (he.trans (symmetrize_eq_sectionWave _ hfact))

private theorem symmetrize_congr {n : ℕ} {u w : Sector n} (he : u =ᵐ[volume] w) :
    symmetrize u =ᵐ[volume] symmetrize w := by
  have hp : ∀ᵐ k : Shell n ∂volume, ∀ ρ : Equiv.Perm (Fin n), u (k ∘ ρ) = w (k ∘ ρ) :=
    ae_all_iff.2 fun ρ => (QG.Boson.shell_perm_preserving ρ).quasiMeasurePreserving.ae he
  filter_upwards [hp] with k hk
  funext σ
  simp only [symmetrize, hk]

private theorem symmetrize_chart_cover {n : ℕ} {ι : Type*} (w : Sector n) (S : Finset ι)
    (ρ : ι → Equiv.Perm (Fin n)) :
    symmetrize (fun k σ => ∑ i ∈ S, w (k ∘ ρ i) (σ ∘ ρ i)) =
      (S.card : ℂ) • symmetrize w := by
  funext k σ
  have hr (i : ι) :
      (∑ π : Equiv.Perm (Fin n), w ((k ∘ π) ∘ ρ i) ((σ ∘ π) ∘ ρ i)) /
          (n.factorial : ℂ) = symmetrize w k σ :=
    congrFun (congrFun (symmetrize_relabel w (ρ i)) k) σ
  change (∑ π : Equiv.Perm (Fin n), ∑ i ∈ S, w ((k ∘ π) ∘ ρ i) ((σ ∘ π) ∘ ρ i)) /
      (n.factorial : ℂ) = (S.card : ℂ) * symmetrize w k σ
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [hr, Finset.sum_const, nsmul_eq_mul]

/-- A finite cover of the ordered coefficient by relabelings of a primary-last
chart gives the same shifted-row conclusion. Its cardinality multiplies the
residual coefficient in the frozen section. -/
theorem mem_rowSpan_of_assemble_cover {m n t h l : ℕ} {U : Set ℝ}
    {u : Sector (t + (h + l))} {w : Sector (n + 3)} {g : Space3 → Sector n} {v : x.H.E}
    (hsize : t + (h + l) = n + 3) (S : Finset (Equiv.Perm (Fin (n + 3))))
    (hzero : ∀ j, j ≠ t + (h + l) → x.F.wave j v =ᵐ[volume] 0)
    (hwave : x.F.wave (t + (h + l)) v =ᵐ[volume] MovingBlockSymmetrization.assemble u)
    (hcover : (hsize ▸ u : Sector (n + 3)) =ᵐ[volume]
      (fun k σ => ∑ ρ ∈ S, w (k ∘ ρ) (σ ∘ ρ)))
    (hfact : w =ᵐ[volume] orderedTerm p c (scale m) true true U g) :
    v ∈ rowSpan x p m true U := by
  let β : ℂ := QG.Canonical.ReserveFibre.symmetrization t h l
  have he := cast_wave_ae hsize hwave
  rw [MovingBlockSymmetrization.assemble, cast_symmetrize] at he
  have hsym := symmetrize_congr hcover
  rw [symmetrize_chart_cover w S (fun i => i)] at hsym
  have he' : x.F.wave (n + 3) v =ᵐ[volume] (β * (S.card : ℂ)) • symmetrize w := by
    filter_upwards [he, hsym] with k hk hs
    rw [hk]
    change β • symmetrize (hsize ▸ u) k = (β * (S.card : ℂ)) • symmetrize w k
    rw [hs, mul_smul]
    rfl
  exact mem_rowSpan_of_sectionWave (fun j hj => hzero j (fun h => hj (h.trans hsize)))
    (he'.trans (symmetrize_eq_sectionWave _ hfact))

/-- A countable Hilbert sum of realized sectors in one shifted row belongs
to the same closed row span. -/
theorem mem_rowSpan_of_hasSum {ι : Type*} {m : ℕ} {U : Set ℝ} {v : x.H.E} {f : ι → x.H.E}
    (hf : ∀ i, f i ∈ rowSpan x p m true U) (hv : HasSum f v) :
    v ∈ rowSpan x p m true U := by
  let S := (Submodule.span ℂ {w : x.H.E | ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ j, j ≠ n + 3 → x.F.wave j w =ᵐ[volume] 0) ∧
    x.F.wave (n + 3) w =ᵐ[volume] Body.sectionWave p x (scale m) true hard U g}).topologicalClosure
  have hS : (S : Set x.H.E) = rowSpan x p m true U := Submodule.topologicalClosure_coe _
  rw [← hS] at hf ⊢
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hv
    (Eventually.of_forall fun s => S.sum_mem fun i _ => hf i)

open private Positioned index positioned_masks fillingEnergy fillingMomentum
  primaryMomentum secondaryMomentum momentum_split from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

/-- On the positioned chart of the normalized marker wave, nonvanishing
gives the row test for the very same labeling used in its marker factorization. -/
theorem positioned_wave_reads {a : Cell} {n first : ℕ} {C τ : ℝ} {V : Set ℝ}
    {travel : Shell n} {hard : Shell a.hardCount} {k : Shell (MovingFilling.size a)}
    (h10 : 10 ≤ a.scaleIndex) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (hb : MovingFilling.Bands p a) (hC : 0 ≤ C) (hτ : τ ≤ 1 / 2048)
    (hfloor : 2 + C ≤ a.scale ^ (1 / 10 : ℝ))
    (hcell : a.enlarged (Body.energy c hard) (Body.momentum c hard + Body.momentum c k) n travel c)
    (hleg : ∀ i, frequency c (hard i) / Body.energy c hard ∈ Set.Ioo (1 / 10 : ℝ) (15 / 100))
    (hV : V ⊆ MovingFilling.energyWindow p a C τ)
    (hpos : Positioned c a k)
    (hw : MovingMarkerFilling.wave c a C τ V k (vacancyScalarSpin (MovingFilling.size a)) ≠ 0)
    (σ : Spins n) :
    let idx := MovingCanonicalRow.fillingIndex a
    let fill := fun i => k (idx (.inl i))
    let primary := fun i => k (idx (.inr (.inl i)))
    let secondary := fun i => k (idx (.inr (.inr i)))
    MovingCanonicalRow.Reads p c travel hard fill secondary (Body.momentum c primary) σ := by
  let idx := MovingCanonicalRow.fillingIndex a
  let fill : Shell (a.scaleIndex ^ 8 * 2) := fun i => k (idx (.inl i))
  let primary : Shell 3 := fun i => k (idx (.inr (.inl i)))
  let secondary : Shell 3 := fun i => k (idx (.inr (.inr i)))
  let e : Fin (a.scaleIndex ^ 8) × Fin 2 ≃ Fin (a.scaleIndex ^ 8 * 2) := finProdFinEquiv
  have hfillAt (i : Fin (a.scaleIndex ^ 8 * 2)) :
      fill i = k (index a (.inl (e.symm i))) := rfl
  have hfillEnergy : Body.energy c fill = fillingEnergy c a k := by
    simp only [Body.energy, hfillAt, fillingEnergy]
    exact e.symm.sum_comp (fun i => frequency c (k (index a (.inl i))))
  have hfillMomentum : Body.momentum c fill = fillingMomentum c a k := by
    simp only [Body.momentum, hfillAt, fillingMomentum]
    exact congrArg (c.length • ·) (e.symm.sum_comp (fun i => k (index a (.inl i))))
  have hmomentum : Body.momentum c k =
      Body.momentum c fill + Body.momentum c primary + Body.momentum c secondary := by
    rw [hfillMomentum, add_assoc]
    exact momentum_split c a k
  have hm := positioned_masks p c hb hpos
  have hfill (i : Fin (a.scaleIndex ^ 8 * 2)) : frequency c (fill i) ∈ Body.filling a.scale :=
    (hm (.inl (e.symm i))).1.mpr trivial
  have hsec (i : Fin 3) : Body.secondMarker a.scale (frequency c (secondary i)) :=
    (hm (.inr (.inr i))).2.2.1.mpr trivial
  rw [MovingMarkerFilling.factor_ordered hb hpos] at hw
  simp only [MovingMarkerFilling.residualWeight] at hw
  split at hw
  · rename_i htests
    have hbin : fillingEnergy c a k ∈ V := htests.1
    have hcharge := (hV hbin).2.2.le
    rw [← hfillEnergy] at hcharge
    rw [hmomentum] at hcell
    exact MovingCanonicalRow.ordered_reads h10 hfirst hband hb hC hτ hfloor hcell hleg hfill hsec
      htests.2.2.1.le hcharge σ
  · simp at hw

open private fillWindow primaryWindow secondWindow boundaries from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

private def chartBands (c : Constants) (a : Cell) : MovingBlockSymmetrization.Block → Set Space3
  | .travel => frequency c ⁻¹' fillWindow a.scale
  | .hard => frequency c ⁻¹' primaryWindow a.scale
  | .filling => frequency c ⁻¹' secondWindow a.scale

private theorem chartBands_disjoint {a : Cell} (hb : MovingFilling.Bands p a) :
    Pairwise (fun i j => Disjoint (chartBands c a i) (chartBands c a j)) := by
  have h₁ : Disjoint (chartBands c a .travel) (chartBands c a .hard) :=
    Set.disjoint_left.mpr fun _ hf hp => (hp.2.trans (hb.primaryFilling.trans hf.1)).false
  have h₂ : Disjoint (chartBands c a .travel) (chartBands c a .filling) :=
    Set.disjoint_left.mpr fun _ hf hs => (hs.2.trans ((boundaries p hb).2.1.trans hf.1)).false
  have h₃ : Disjoint (chartBands c a .hard) (chartBands c a .filling) :=
    Set.disjoint_left.mpr fun _ hp hs => (hs.2.trans (hb.secondPrimary.trans hp.1)).false
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact h₁
  · exact h₂
  · exact h₁.symm
  · exact (hij rfl).elim
  · exact h₃
  · exact h₂.symm
  · exact h₃.symm
  · exact (hij rfl).elim

open private index from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization in
private def chartBlockIndex (a : Cell) :
    (Fin (a.scaleIndex ^ 8 * 2) ⊕ (Fin 3 ⊕ Fin 3)) ≃ Fin (MovingFilling.size a) :=
  index (a.scaleIndex ^ 8 * 2) 3 3

private theorem fillingIndex_eq_blocks (a : Cell) :
    MovingCanonicalRow.fillingIndex a = chartBlockIndex a := by
  change (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)).trans
      ((Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans finSumFinEquiv) =
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  apply Equiv.ext
  rintro (j | j)
  · change finSumFinEquiv (Sum.inl (finProdFinEquiv (finProdFinEquiv.symm j))) =
      finSumFinEquiv (Sum.inl j)
    rw [Equiv.apply_symm_apply]
  · rfl

open private label from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization in
private theorem positioned_iff_admitted {a : Cell} {k : Shell (MovingFilling.size a)} :
    Positioned c a k ↔ MovingBlockSymmetrization.Admitted (chartBands c a) k := by
  let e := MovingCanonicalRow.fillingIndex a
  have hblock (i : Fin (a.scaleIndex ^ 8 * 2) ⊕ (Fin 3 ⊕ Fin 3)) :
      MovingBlockSymmetrization.block (e i) = label i := by
    change label ((chartBlockIndex a).symm (e i)) = label i
    rw [show e = chartBlockIndex a from fillingIndex_eq_blocks a]
    exact congrArg label ((chartBlockIndex a).symm_apply_apply i)
  have hfill (i : Fin (a.scaleIndex ^ 8) × Fin 2) :
      e (.inl (finProdFinEquiv i)) = index a (.inl i) := by
    simp [e, MovingCanonicalRow.fillingIndex]
  constructor
  · intro hk j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [hblock]
    rcases i with i | (i | i)
    · obtain ⟨i, rfl⟩ := finProdFinEquiv.surjective i
      rw [hfill]
      exact hk.1 i
    · exact hk.2.1 i
    · exact hk.2.2 i
  · intro hk
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have hi := hk (e (.inl (finProdFinEquiv i)))
      rw [hblock, hfill] at hi
      exact hi
    · have hi := hk (e (.inr (.inl i)))
      rw [hblock] at hi
      exact hi
    · have hi := hk (e (.inr (.inr i)))
      rw [hblock] at hi
      exact hi

open private admitted_perm_iff stablePerm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization in
/-- Every sample in the filling event has the same number of permutations
into the ordered digit, primary and secondary bands. -/
theorem positioned_perm_count {a : Cell} {C τ : ℝ} {V : Set ℝ}
    {k : Shell (MovingFilling.size a)} (hb : MovingFilling.Bands p a)
    (hk : k ∈ MovingFilling.event c a C τ V) :
    (∑ π : Equiv.Perm (Fin (MovingFilling.size a)),
      if Positioned c a (k ∘ π) then (1 : ℕ) else 0) =
      (a.scaleIndex ^ 8 * 2).factorial * (3 : ℕ).factorial * (3 : ℕ).factorial := by
  classical
  obtain ⟨π, hπ⟩ := hk
  have hadm := positioned_iff_admitted.mp hπ.1
  have hρ (ρ : Equiv.Perm (Fin (MovingFilling.size a))) :
      Positioned c a ((k ∘ π) ∘ ρ) ↔
        MovingBlockSymmetrization.PreservesBlocks (n := a.scaleIndex ^ 8 * 2) (h := 3) (l := 3) ρ :=
    positioned_iff_admitted.trans (admitted_perm_iff (chartBands_disjoint hb) hadm ρ)
  calc
    _ = ∑ ρ : Equiv.Perm (Fin (MovingFilling.size a)),
        if Positioned c a ((k ∘ π) ∘ ρ) then (1 : ℕ) else 0 :=
      (Equiv.sum_comp (Equiv.mulLeft π) (fun ρ => if Positioned c a (k ∘ ρ) then (1 : ℕ) else 0)).symm
    _ = (stablePerm (a.scaleIndex ^ 8 * 2) 3 3).card := by
      simp only [hρ, stablePerm]
      exact Finset.sum_boole
        (MovingBlockSymmetrization.PreservesBlocks (n := a.scaleIndex ^ 8 * 2) (h := 3) (l := 3))
        Finset.univ
    _ = _ := MovingBlockSymmetrization.card_stablePerm _ _ _

open MovingBlockSymmetrization (Block blockPerm OrderedBlocks)

/-- Read the filling block of the original traveling, hard and filling shell. -/
def fillingTail (a : Cell) {t h : ℕ} (k : Shell (t + (h + MovingFilling.size a))) :
    Shell (MovingFilling.size a) := k ∘ Fin.natAdd t ∘ Fin.natAdd h

open private index sumBlockPerm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization in
private theorem fillingTail_blockPerm {a : Cell} {t h : ℕ}
    (k : Shell (t + (h + MovingFilling.size a))) (π : Equiv.Perm (Fin (MovingFilling.size a))) :
    fillingTail a (k ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π) =
      fillingTail a k ∘ π := by
  funext i
  have hi (j : Fin (MovingFilling.size a)) :
      index t h (MovingFilling.size a) (.inr (.inr j)) = Fin.natAdd t (Fin.natAdd h j) := rfl
  change k (blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π
    (Fin.natAdd t (Fin.natAdd h i))) = k (Fin.natAdd t (Fin.natAdd h (π i)))
  rw [← hi i, ← hi (π i)]
  simp [blockPerm, sumBlockPerm, Equiv.permCongr_apply]

private def chartMultiplicity (a : Cell) : ℕ :=
  (a.scaleIndex ^ 8 * 2).factorial * (3 : ℕ).factorial * (3 : ℕ).factorial

/-- Restrict to the ordered digit and marker bands and divide by the number
of within-band permutations before summing over filling relabelings. -/
def positionedChart (c : Constants) (a : Cell) {t h : ℕ}
    (u : Sector (t + (h + MovingFilling.size a))) : Sector (t + (h + MovingFilling.size a)) :=
  fun k σ => if Positioned c a (fillingTail a k) then u k σ / (chartMultiplicity a : ℂ) else 0

/-- The ordered chart and its filling permutations recover the full ordered coefficient. -/
theorem positioned_chart_cover {a : Cell} {t h : ℕ} {C τ : ℝ} {V : Set ℝ}
    {band : Block → Set Space3} {u : Sector (t + (h + MovingFilling.size a))}
    (hb : MovingFilling.Bands p a) (hu : OrderedBlocks band u)
    (hsupport : ∀ᵐ k : Shell (t + (h + MovingFilling.size a)) ∂volume, ∀ σ,
      u k σ ≠ 0 → fillingTail a k ∈ MovingFilling.event c a C τ V) :
    u =ᵐ[volume] fun k σ => ∑ π : Equiv.Perm (Fin (MovingFilling.size a)),
      positionedChart c a u (k ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π)
        (σ ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π) := by
  have hperm : ∀ᵐ k : Shell (t + (h + MovingFilling.size a)) ∂volume,
      ∀ π : Equiv.Perm (Fin (MovingFilling.size a)), ∀ σ,
        u (k ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π)
          (σ ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π) = u k σ :=
    ae_all_iff.2 fun π => hu.permute (Equiv.refl _) (Equiv.refl _) π
  filter_upwards [hperm, hsupport] with k hp hs
  funext σ
  have hterm (π : Equiv.Perm (Fin (MovingFilling.size a))) :
      positionedChart c a u (k ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π)
        (σ ∘ blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) π) =
      (if Positioned c a (fillingTail a k ∘ π) then (1 : ℂ) else 0) *
        (u k σ / (chartMultiplicity a : ℂ)) := by
    simp only [positionedChart, fillingTail_blockPerm, hp π]
    split <;> simp
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hzero : u k σ = 0
  · simp [hzero]
  · have hcount := positioned_perm_count hb (hs σ hzero)
    have hcount' :
        (∑ π : Equiv.Perm (Fin (MovingFilling.size a)),
          if Positioned c a (fillingTail a k ∘ π) then (1 : ℂ) else 0) =
          (chartMultiplicity a : ℂ) := by
      have he := congrArg (fun N : ℕ => (N : ℂ)) hcount
      simpa only [chartMultiplicity, Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero] using he
    rw [hcount', mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.factorial_pos _)))

/-- For the physical filling-event cover, only the marker factorization
of the restricted chart remains as a premise. -/
theorem mem_rowSpan_of_positioned_assemble {a : Cell} {m n t h : ℕ} {C τ : ℝ}
    {V U : Set ℝ} {band : Block → Set Space3} {u : Sector (t + (h + MovingFilling.size a))}
    {g : Space3 → Sector n} {v : x.H.E}
    (hsize : t + (h + MovingFilling.size a) = n + 3) (ρ : Equiv.Perm (Fin (n + 3)))
    (hb : MovingFilling.Bands p a) (hu : OrderedBlocks band u)
    (hsupport : ∀ᵐ k : Shell (t + (h + MovingFilling.size a)) ∂volume, ∀ σ,
      u k σ ≠ 0 → fillingTail a k ∈ MovingFilling.event c a C τ V)
    (hzero : ∀ j, j ≠ t + (h + MovingFilling.size a) → x.F.wave j v =ᵐ[volume] 0)
    (hwave : x.F.wave (t + (h + MovingFilling.size a)) v =ᵐ[volume] MovingBlockSymmetrization.assemble u)
    (hfact : (fun k σ => (hsize ▸ positionedChart c a u : Sector (n + 3))
      (k ∘ ρ) (σ ∘ ρ)) =ᵐ[volume] orderedTerm p c (scale m) true true U g) :
    v ∈ rowSpan x p m true U := by
  let β : ℂ := QG.Canonical.ReserveFibre.symmetrization t h (MovingFilling.size a)
  let π (i : Equiv.Perm (Fin (MovingFilling.size a))) := blockPerm (Equiv.refl (Fin t)) (Equiv.refl (Fin h)) i
  let S : Finset (Equiv.Perm (Fin (MovingFilling.size a))) := Finset.univ
  have hsym := symmetrize_congr (positioned_chart_cover hb hu hsupport)
  change symmetrize u =ᵐ[volume] symmetrize (fun k σ => ∑ i ∈ S,
    positionedChart c a u (k ∘ π i) (σ ∘ π i)) at hsym
  rw [symmetrize_chart_cover] at hsym
  have he : x.F.wave (t + (h + MovingFilling.size a)) v =ᵐ[volume]
      (β * (S.card : ℂ)) • symmetrize (positionedChart c a u) := by
    filter_upwards [hwave, hsym] with k hk hs
    rw [hk, MovingBlockSymmetrization.assemble]
    change β • symmetrize u k = (β * (S.card : ℂ)) • symmetrize (positionedChart c a u) k
    rw [hs, mul_smul]
    rfl
  have hcast := cast_wave_ae hsize he
  rw [cast_symmetrize, ← symmetrize_relabel (hsize ▸ positionedChart c a u) ρ] at hcast
  exact mem_rowSpan_of_sectionWave (fun j hj => hzero j (fun h => hj (h.trans hsize)))
    (hcast.trans (symmetrize_eq_sectionWave _ hfact))

end QG.Scalar.Binding.MovingShiftedRow
