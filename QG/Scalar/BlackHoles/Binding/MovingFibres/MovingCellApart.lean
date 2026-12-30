import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerFilling
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardSpinProfiles
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockRealization

/-! Physical momentum support separates distinct moving cells at one scale. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.MovingProduct
open QG.Canonical.BindingRanges (shape)
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.MovingCellApart

open MovingFillingFamilies
open MovingBlockSymmetrization (Block block movingBands Admitted HardScalar)

variable {b : Radius} {p : Body.Calibration b} {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ}

abbrev Partition (n h l L : ℕ) := (Fin n ⊕ Fin h ⊕ Fin l) ≃ Fin L

variable {n h l L : ℕ}

def hardTuple (parts : Partition n h l L) (k : Shell L) : Shell h :=
  fun j => k (parts (.inr (.inl j)))

def fillingTuple (parts : Partition n h l L) (k : Shell L) : Shell l :=
  fun j => k (parts (.inr (.inr j)))

/-- Every momentum belongs to the assigned travelling, hard or complementary
filling block. The hard spin string is scalar. -/
structure Chart (c : Constants) (a : ℝ) (parts : Partition n h l L)
    (k : Shell L) (σ : Spins L) : Prop where
  travel : ∀ j, k (parts (.inl j)) ∈ movingBands c a .travel
  hard : ∀ j, hardTuple parts k j ∈ movingBands c a .hard
  filling : ∀ j, fillingTuple parts k j ∈ movingBands c a .filling
  hard_scalar : ∀ j, σ (parts (.inr (.inl j))) = sc

private def orderedPartition (n h l : ℕ) : Partition n h l (n + (h + l)) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv).trans finSumFinEquiv

def permutedPartition (π : Equiv.Perm (Fin (n + (h + l)))) : Partition n h l (n + (h + l)) :=
  (orderedPartition n h l).trans π

theorem permutedPartition_hard (π : Equiv.Perm (Fin (n + (h + l)))) (k : Shell (n + (h + l))) :
    hardTuple (permutedPartition π) k = fun j => k (π (Fin.natAdd n (Fin.castAdd l j))) := by
  funext j
  simp [hardTuple, permutedPartition, orderedPartition]

theorem permutedPartition_filling (π : Equiv.Perm (Fin (n + (h + l)))) (k : Shell (n + (h + l))) :
    fillingTuple (permutedPartition π) k = fun j => k (π (Fin.natAdd n (Fin.natAdd h j))) := by
  funext j
  simp [fillingTuple, permutedPartition, orderedPartition]

private theorem orderedPartition_block (i : Fin n ⊕ Fin h ⊕ Fin l) :
    block (n := n) (h := h) (l := l) (orderedPartition n h l i) =
      Sum.elim (fun _ => Block.travel) (Sum.elim (fun _ => Block.hard) (fun _ => Block.filling)) i := by
  change (match (orderedPartition n h l).symm (orderedPartition n h l i) with
    | .inl _ => Block.travel
    | .inr (.inl _) => Block.hard
    | .inr (.inr _) => Block.filling) = _
  rw [Equiv.symm_apply_apply]
  rcases i with j | (j | j) <;> rfl

/-- The permuted support from symmetric-sector assembly supplies a chart. -/
theorem chart_of_admitted {c : Constants} {a : ℝ} {k : Shell (n + (h + l))}
    {σ : Spins (n + (h + l))} {π : Equiv.Perm (Fin (n + (h + l)))}
    (hk : Admitted (movingBands c a) (k ∘ π)) (hs : HardScalar (σ ∘ π)) :
    Chart c a (permutedPartition π) k σ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    simpa only [orderedPartition_block, Sum.elim_inl, Function.comp_apply, Equiv.trans_apply,
      permutedPartition] using
      hk (orderedPartition n h l (.inl j))
  · intro j
    simpa only [orderedPartition_block, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      Equiv.trans_apply, hardTuple, permutedPartition] using
      hk (orderedPartition n h l (.inr (.inl j)))
  · intro j
    simpa only [orderedPartition_block, Sum.elim_inr, Function.comp_apply, Equiv.trans_apply,
      fillingTuple, permutedPartition] using hk (orderedPartition n h l (.inr (.inr j)))
  · intro j
    exact hs (orderedPartition n h l (.inr (.inl j))) (by rw [orderedPartition_block]; rfl)

private theorem low_filling_apart {a : Cell} (ha : MovingFilling.Bands p a) :
    Disjoint (Body.low a.scale) (Body.filling a.scale) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hl : z ≤ a.scale ^ (-3 / 4 : ℝ) := hz.2
  have hf : a.scale ^ (-2 / 5 : ℝ) ≤ z := hw.1
  linarith only [hl, hf, ha.lowSecond, ha.secondPrimary, ha.primaryFilling,
    Real.rpow_pos_of_pos ha.scale (-3 / 5 : ℝ),
    Real.rpow_pos_of_pos ha.scale (-3 / 4 : ℝ)]

private theorem hard_filling_apart {a : Cell} (ha : MovingFilling.Bands p a) :
    Disjoint (Body.hardBand a.scale) (Body.filling a.scale) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  exact (hz.1.trans (hw.2.trans_lt ha.fillingHard)).false

/-- The filling energy charged in a chart is the single ambient filling-band
energy, irrespective of the chart or travelling count. -/
theorem Chart.filling_energy {c : Constants} {a : Cell} {parts : Partition n h l L}
    {k : Shell L} {σ : Spins L} (A : Chart c a.scale parts k σ) (ha : MovingFilling.Bands p a) :
    Body.bandSum c k (Body.filling a.scale) =
      Body.bandSum c (fillingTuple parts k) (Body.filling a.scale) := by
  let f (j : Fin L) := if frequency c (k j) ∈ Body.filling a.scale then frequency c (k j) else 0
  change (∑ j, f j) = _
  rw [← Equiv.sum_comp parts f, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have ht (j : Fin n) : f (parts (.inl j)) = 0 :=
    ite_eq_right fun hj => (Set.disjoint_left.mp (low_filling_apart ha)) (A.travel j) hj
  have hh (j : Fin h) : f (parts (.inr (.inl j))) = 0 :=
    ite_eq_right fun hj => (Set.disjoint_left.mp (hard_filling_apart ha)) (A.hard j).1 hj
  simp only [ht, hh, Finset.sum_const_zero, zero_add]
  rfl

private def hardSlots {c : Constants} {a : ℝ} {parts : Partition n h l L}
    {k : Shell L} {σ : Spins L} (A : Chart c a parts k σ) :
    Fin h ≃ {j : Fin L // k j ∈ movingBands c a .hard} :=
  Equiv.ofBijective (fun j => ⟨parts (.inr (.inl j)), A.hard j⟩)
    ⟨fun i j he => Sum.inl.inj (Sum.inr.inj (parts.injective (congrArg Subtype.val he))), by
      rintro ⟨i, hi⟩
      obtain ⟨j, rfl⟩ := parts.surjective i
      rcases j with j | (j | j)
      · exact ((Set.disjoint_left.mp (MovingBlockSymmetrization.movingBands_disjoint c a
          (show Block.travel ≠ Block.hard by decide))) (A.travel j) hi).elim
      · exact ⟨j, rfl⟩
      · exact ((Set.disjoint_left.mp (MovingBlockSymmetrization.movingBands_disjoint c a
          (show Block.filling ≠ Block.hard by decide))) (A.filling j) hi).elim⟩

/-- Two valid charts on one shell enumerate exactly the same hard indices. -/
theorem Chart.hard_perm {c : Constants} {a : ℝ} {k : Shell L} {σ ρ : Spins L}
    {n' l' : ℕ} {parts : Partition n h l L} {other : Partition n' h l' L}
    (A : Chart c a parts k σ) (B : Chart c a other k ρ) :
    ∃ π : Equiv.Perm (Fin h), hardTuple other k = hardTuple parts k ∘ π := by
  let π := (hardSlots B).trans (hardSlots A).symm
  refine ⟨π, ?_⟩
  funext j
  have he : hardSlots A (π j) = hardSlots B j :=
    (hardSlots A).apply_symm_apply (hardSlots B j)
  exact congrArg (fun i : {j : Fin L // k j ∈ movingBands c a .hard} => k i.val) he.symm

private theorem hardCount_ge (a : Cell) : 4 ≤ a.hardCount := by
  cases h : a.parity <;> simp [Cell.hardCount, h]

def HasSide {h : ℕ} (h4 : 4 ≤ h) (s : Bool) (y : Shell h) : Prop :=
  if s then 0 < MovingHardHanded.handedness h4 y else MovingHardHanded.handedness h4 y < 0

/-- A hard shape has the sign assigned to its cell. -/
def SelectedSide (a : Cell) (y : Shell a.hardCount) : Prop :=
  HasSide (hardCount_ge a) a.positive y

theorem hasSide_of_hard_ne_zero (c : Constants) {r : ℕ} (hr : r + 2 = 8 ∨ r + 2 = 9)
    (D : MovingHardQuotient.Bands (r + 2)) (h4 : 4 ≤ r + 2) {s : Bool} {q J i : ℕ}
    {y : Shell (r + 2)} (hy : (MovingHardSpinProfiles.ofHanded c hr D).hard s q J i y ≠ 0) :
    HasSide h4 s y := by
  have hs : y ∈ MovingHardHanded.side hr D q s :=
    (MovingHardSpinProfiles.ofHanded c hr D).hard_mem_side hy
  cases s <;> exact hs.2

theorem selectedSide_perm (a : Cell) (π : Equiv.Perm (Fin a.hardCount)) (y : Shell a.hardCount) :
    SelectedSide a (y ∘ π) ↔ SelectedSide a y := by
  simp only [SelectedSide, HasSide, MovingHardHanded.handedness_perm]

theorem selectedSide_mate_apart (a : Cell) (y : Shell a.hardCount) :
    ¬ (SelectedSide a y ∧ SelectedSide a.mate y) := by
  rintro ⟨ha, hm⟩
  cases s : a.positive <;> simp [SelectedSide, HasSide, Cell.mate, s] at ha hm <;>
    exact (ha.trans hm).false

/-- Physical support for one filling digit of a signed cell. Any witnessing
partition reads the same ambient filling-bin energy and hard handedness. -/
def event (F : Family p C τ m N) (c : Constants) (a : ActiveCell m)
    (i : Fin (N (rowCell a))) (L : ℕ) : Set (Shell L × Spins L) := {z |
  ∃ (n l : ℕ) (parts : Partition n a.val.hardCount l L),
    Chart c a.val.scale parts z.1 z.2 ∧
    Body.bandSum c (fillingTuple parts z.1) (Body.filling a.val.scale) ∈ F.bin a i ∧
    SelectedSide a.val (shape (hardTuple parts z.1))}

theorem event_global_bin (F : Family p C τ m N) (c : Constants)
    {a : ActiveCell m} {i : Fin (N (rowCell a))} {z : Shell L × Spins L}
    (hz : z ∈ event F c a i L) :
    Body.bandSum c z.1 (Body.filling (QG.Canonical.BindingRanges.scale m)) ∈ F.bin a i := by
  obtain ⟨n, l, parts, chart, hbin, _⟩ := hz
  have he := chart.filling_energy (a := (rowCell a).val) (F.bands (rowCell a))
  change Body.bandSum c z.1 (Body.filling a.val.scale) =
    Body.bandSum c (fillingTuple parts z.1) (Body.filling a.val.scale) at he
  rw [← he] at hbin
  simpa only [Cell.scale, a.property.1] using hbin

theorem event_apart_bins (F : Family p C τ m N) (c : Constants)
    {a z : ActiveCell m} {i : Fin (N (rowCell a))} {j : Fin (N (rowCell z))}
    (h : rowCell a ≠ rowCell z ∨ i.val ≠ j.val) (L : ℕ) :
    Disjoint (event F c a i L) (event F c z j L) :=
  Set.disjoint_left.mpr fun _ ha hz =>
    (Set.disjoint_left.mp (F.bin_apart h)) (event_global_bin F c ha) (event_global_bin F c hz)

theorem event_apart_nonmates (F : Family p C τ m N) (c : Constants)
    {a z : ActiveCell m} {i : Fin (N (rowCell a))} {j : Fin (N (rowCell z))}
    (hne : z.val ≠ a.val) (hmate : z.val ≠ a.val.mate) (L : ℕ) :
    Disjoint (event F c a i L) (event F c z j L) := by
  apply event_apart_bins F c (Or.inl ?_) L
  intro he
  exact ((representative_eq_iff _ _).mp (congrArg Subtype.val he)).elim hne hmate

theorem event_apart_mates (F : Family p C τ m N) (c : Constants)
    (a : ActiveCell m) (i : Fin (N (rowCell a))) (j : Fin (N (rowCell (mate a)))) (L : ℕ) :
    Disjoint (event F c a i L) (event F c (mate a) j L) := by
  apply Set.disjoint_left.mpr
  intro z ha hb
  obtain ⟨n, l, parts, A, _, hA⟩ := ha
  obtain ⟨n', l', other, B, _, hB⟩ := hb
  obtain ⟨π, hπ⟩ := A.hard_perm B
  have hs : HasSide (hardCount_ge a.val) (!a.val.positive)
      (shape (hardTuple (h := a.val.hardCount) other z.1)) := hB
  rw [hπ, vacancyShape_perm] at hs
  have hm : SelectedSide a.val.mate (shape (hardTuple parts z.1) ∘ π) := hs
  exact selectedSide_mate_apart _ _ ⟨hA, (selectedSide_perm a.val.mate π _).mp hm⟩

theorem event_of_filling_ne_zero (F : Family p C τ m N) (c : Constants)
    {a : ActiveCell m} {i : Fin (N (rowCell a))} {parts : Partition n a.val.hardCount l L}
    {k : Shell L} {σ : Spins L} {ρ : Spins l}
    (A : Chart c a.val.scale parts k σ)
    (hf : MovingMarkerFilling.fill F c a l i.val (fillingTuple parts k) ρ ≠ 0)
    (hs : SelectedSide a.val (shape (hardTuple parts k))) : (k, σ) ∈ event F c a i L := by
  have hf' := (MovingMarkerFilling.fill_nonzero_iff F c a l i.val (fillingTuple parts k) ρ).mp hf
  obtain ⟨hi, _, hbin⟩ := F.read_bin c hf'
  exact ⟨n, l, parts, A, (show (⟨i.val, hi⟩ : Fin (N (rowCell a))) = i from Fin.ext rfl) ▸ hbin, hs⟩

/-- The union over every digit supports a full signed row. -/
def cellEvent (F : Family p C τ m N) (c : Constants) (a : ActiveCell m) (L : ℕ) :
    Set (Shell L × Spins L) := ⋃ i, event F c a i L

/-- All digits of different signed cells at a common scale are separated. -/
theorem cellEvent_apart (F : Family p C τ m N) (c : Constants) {a z : ActiveCell m}
    (hne : a ≠ z) (L : ℕ) : Disjoint (cellEvent F c a L) (cellEvent F c z L) := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq'
  by_cases hm : z.val = a.val.mate
  · have he : z = mate a := Subtype.ext hm
    subst z
    exact (Set.disjoint_left.mp (event_apart_mates F c a i j L)) hi hj
  · exact (Set.disjoint_left.mp (event_apart_nonmates F c
      (fun he => hne (Subtype.ext he.symm)) hm L)) hi hj

/-- Two actual Fock columns supported in distinct same-scale cell events
are orthogonal across the whole occupation sum. -/
theorem inner_eq_zero_of_cellEvents (F : Family p C τ m N) {c : Constants} {x : Realized c}
    {a z : ActiveCell m} (hne : a ≠ z) {u v : x.H.E}
    (hu : ∀ L, ∀ᵐ k ∂volume, ∀ σ, x.F.wave L u k σ ≠ 0 → (k,σ) ∈ cellEvent F c a L)
    (hv : ∀ L, ∀ᵐ k ∂volume, ∀ σ, x.F.wave L v k σ ≠ 0 → (k,σ) ∈ cellEvent F c z L) :
    ⟪u, v⟫_ℂ = 0 := by
  rw [← (x.F.inner u v).tsum_eq]
  have hz (L : ℕ) : sectorInner (x.F.wave L u) (x.F.wave L v) = 0 := by
    rw [sectorInner, ← integral_zero (α := Shell L) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [hu L, hv L] with k hku hkv
    apply Finset.sum_eq_zero
    intro σ _
    by_cases hs : x.F.wave L u k σ = 0
    · simp [hs]
    · have ht : x.F.wave L v k σ = 0 := by
        by_contra ht
        exact (Set.disjoint_left.mp (cellEvent_apart F c hne L)) (hku σ hs) (hkv σ ht)
      simp [ht]
  simp [hz]

end QG.Scalar.Binding.MovingCellApart
