import QG.Canonical.BlackHoles.TrainTransfer
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex

/-! A single finite partition for every requested train cut. The complete
cells are right-closed, so a site at a cut belongs to the preceding cell. -/

noncomputable section

open Set Filter
open QG.Canonical.TrainTransfer
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.RecordTape
open scoped Classical Topology

namespace QG.Scalar.Binding

private theorem cells_count_pos {T : ℝ} (C : Cells T) : 0 < C.count := by
  have hT : 0 < T := by linarith [C.interior.1, C.interior.2]
  by_contra! h
  have he : (0 : Fin (C.count + 1)) = Fin.last C.count := Fin.ext (by simp; omega)
  exact hT.ne' (C.finish.symm.trans ((congrArg C.cut he).symm.trans C.start))

/-- The cell at a positive date is determined by its first right endpoint. -/
theorem cell_at_date {T y : ℝ} (C : Cells T) (hy : y ∈ Ioc 0 T) :
    ∃! i : Fin C.count, y ∈ Ioc (C.cut i.castSucc) (C.cut i.succ) := by
  let S := Finset.univ.filter fun j : Fin (C.count + 1) => y ≤ C.cut j
  have hlast : Fin.last C.count ∈ S := by simpa [S, C.finish] using hy.2
  let j := S.min' ⟨Fin.last C.count, hlast⟩
  have hj : y ≤ C.cut j := (Finset.mem_filter.mp (S.min'_mem _)).2
  have hnz : j.val ≠ 0 := by
    intro he
    have he' : j = 0 := Fin.ext (by simpa using he)
    exact hy.1.not_ge (by simpa [he', C.start] using hj)
  let i : Fin C.count := ⟨j.val - 1, by omega⟩
  have his : i.succ = j := Fin.ext (by simp [i]; omega)
  have hil : C.cut i.castSucc < y := by
    by_contra! h
    have hm : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hmin : j ≤ i.castSucc := S.min'_le _ hm
    rw [← his] at hmin
    exact (lt_of_lt_of_le i.castSucc_lt_succ hmin).false
  refine ⟨i, ⟨hil, his ▸ hj⟩, ?_⟩
  intro k hk
  apply le_antisymm
  · by_contra! h
    have hk' : i.succ ≤ k.castSucc := by exact Nat.succ_le_of_lt h
    exact (hk.1.trans_le ((C.ordered.monotone hk').trans' (his ▸ hj))).false
  · have hm : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩
    have hmin : j ≤ k.succ := S.min'_le _ hm
    rw [← his] at hmin
    exact Nat.le_of_succ_le_succ hmin

/-- With both margins installed as cuts, the union of complete cells includes
the final interior cut and excludes the first. -/
theorem complete_cells_iff {T y : ℝ} (C : Cells T) :
    C.covers y ↔ y ∈ Ioc C.margin (T - C.margin) := by
  constructor
  · rintro ⟨i, hi, hf, hy⟩
    exact ⟨hi.trans_lt hy.1, hy.2.trans hf⟩
  · intro hy
    obtain ⟨i, hi, _⟩ := cell_at_date C
      (show y ∈ Ioc 0 T from ⟨C.interior.1.trans hy.1, hy.2.trans (by linarith [C.interior.1])⟩)
    obtain ⟨m, hm⟩ := C.margins.1
    obtain ⟨n, hn⟩ := C.margins.2
    refine ⟨i, ?_, ?_, hi⟩
    · rw [← hm]
      apply C.ordered.monotone
      have hm' : m < i.succ := C.ordered.lt_iff_lt.mp (hm ▸ hy.1.trans_le hi.2)
      exact Nat.lt_succ_iff.mp hm'
    · rw [← hn]
      have hn' : i.castSucc < n := C.ordered.lt_iff_lt.mp (hn ▸ hi.1.trans_le hy.2)
      exact C.ordered.monotone (Nat.succ_le_of_lt hn')

theorem cells_right_approximation {T y : ℝ} (C : Cells T) (hy : y ∈ Icc 0 T) :
    ∃ j, 0 ≤ C.cut j - y ∧ C.cut j - y ≤ C.mesh := by
  rcases eq_or_lt_of_le hy.1 with he | hp
  · have hm := C.fine ⟨0, cells_count_pos C⟩
    have hg := C.ordered.monotone (Fin.castSucc_le_succ ⟨0, cells_count_pos C⟩)
    exact ⟨0, by rw [C.start, ← he, sub_self], by rw [C.start, ← he, sub_self]; linarith⟩
  · obtain ⟨i, hi, _⟩ := cell_at_date C ⟨hp, hy.2⟩
    exact ⟨i.succ, sub_nonneg.mpr hi.2, (sub_le_sub_left hi.1.le _).trans (C.fine i)⟩

private def timeGrid (T step : ℝ) : Finset ℝ :=
  (Finset.range (⌊T / step⌋₊ + 1)).image fun j : ℕ => (j : ℝ) * step

private theorem timeGrid_subset {T step : ℝ} (hT : 0 ≤ T) (hs : 0 < step) :
    ∀ z ∈ timeGrid T step, z ∈ Icc 0 T := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  have hj' : j ≤ ⌊T / step⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨by positivity, (le_div_iff₀ hs).mp ?_⟩
  exact (Nat.cast_le.mpr hj').trans (Nat.floor_le (div_nonneg hT hs.le))

private theorem timeGrid_between {T step x y : ℝ} (hs : 0 < step) (hx : 0 ≤ x)
    (hy : y ≤ T) (hgap : step < y - x) :
    ∃ z ∈ timeGrid T step, x < z ∧ z < y := by
  let k := ⌊x / step⌋₊ + 1
  have hx' : x / step < (k : ℝ) := by
    simpa only [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x / step)
  have hk' : (k : ℝ) ≤ x / step + 1 := by
    change ((⌊x / step⌋₊ + 1 : ℕ) : ℝ) ≤ x / step + 1
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (div_nonneg hx hs.le)) 1
  have hkx : x < k * step := (div_lt_iff₀ hs).mp hx'
  have hky : k * step < y := by
    have h := mul_le_mul_of_nonneg_right hk' hs.le
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at h
    linarith
  have hmem : k ≤ ⌊T / step⌋₊ := Nat.le_floor ((le_div_iff₀ hs).mpr (hky.le.trans hy))
  exact ⟨k * step, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hmem), rfl⟩,
    hkx, hky⟩

/-- One sorted finite partition containing the requested dates and both
special dates at T = 100. The mesh and both margins are controlled before
the receiver selects packets. -/
theorem train_cells_exists {T η : ℝ} (hT : 0 < T) (hη : 0 < η)
    (requested : Finset ℝ) (hin : ∀ y ∈ requested, y ∈ Icc 0 T) :
    ∃ C : Cells T, C.hasCuts requested ∧ C.margin ≤ η ∧ C.mesh ≤ η := by
  let m := min (T / 4) (η / 2)
  have hm₀ : 0 < m := lt_min (by positivity) (by positivity)
  have hmT : 2 * m < T := by linarith [min_le_left (T / 4) (η / 2)]
  let extra : Finset ℝ := if T = 100 then {20, 80} else ∅
  let S := insert 0 (insert T (insert m (insert (T - m) (requested ∪ extra ∪ timeGrid T η))))
  have hmem (x : ℝ) (hx : x ∈ S) : x ∈ Icc 0 T := by
    simp only [S, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | rfl | rfl | rfl | ((h | he) | hg)
    · exact ⟨le_rfl, hT.le⟩
    · exact ⟨hT.le, le_rfl⟩
    · exact ⟨hm₀.le, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact hin _ h
    · by_cases ht : T = 100
      · subst T
        simp only [extra, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> norm_num
      · simp [extra, ht] at he
    · exact timeGrid_subset hT.le hη _ hg
  have h₀ : 0 ∈ S := by simp [S]
  have h₁ : T ∈ S := by simp [S]
  have hc : 0 < S.card := Finset.card_pos.mpr ⟨0, h₀⟩
  let n := S.card - 1
  have hN : S.card = n + 1 := by omega
  let cut := S.orderEmbOfFin hN
  have hr : Set.range cut = (S : Set ℝ) := S.range_orderEmbOfFin hN
  have hs : StrictMono cut := cut.strictMono
  have hstart : cut 0 = 0 := by
    obtain ⟨j, hj⟩ : 0 ∈ Set.range cut := hr.symm ▸ h₀
    exact le_antisymm (hj ▸ hs.monotone (Fin.zero_le j)) (hmem _ (S.orderEmbOfFin_mem hN 0)).1
  have hfinish : cut (Fin.last n) = T := by
    obtain ⟨j, hj⟩ : T ∈ Set.range cut := hr.symm ▸ h₁
    exact le_antisymm (hmem _ (S.orderEmbOfFin_mem hN _)).2 (hj ▸ hs.monotone (Fin.le_last j))
  let C : Cells T := {
    count := n
    cut := cut
    ordered := hs
    start := hstart
    finish := hfinish
    margin := m
    mesh := η
    interior := ⟨hm₀, hmT⟩
    fine := by
      intro i
      by_contra! hgap
      obtain ⟨z, hz, hl, hu⟩ := timeGrid_between hη
        (hmem _ (S.orderEmbOfFin_mem hN i.castSucc)).1
        (hmem _ (S.orderEmbOfFin_mem hN i.succ)).2 hgap
      have hzs : z ∈ S := by simp [S, hz]
      obtain ⟨j, rfl⟩ : z ∈ Set.range cut := hr.symm ▸ hzs
      have hl' := hs.lt_iff_lt.mp hl
      have hu' := hs.lt_iff_lt.mp hu
      change i.val < j.val at hl'
      change j.val < i.val + 1 at hu'
      omega
    margins := by rw [hr]; simp [S] }
  have hreq : C.hasCuts requested := by
    change (∀ y ∈ requested, y ∈ Set.range cut) ∧ (T = 100 → 20 ∈ Set.range cut ∧ 80 ∈ Set.range cut)
    rw [hr]
    exact ⟨fun y hy => by simp [S, hy], fun ht => by simp [S, extra, ht]⟩
  exact ⟨C, hreq, (min_le_right _ _).trans (by linarith), le_rfl⟩

/-- The same requested set is retained at every scale, with one vanishing
mesh bound for all dates. -/
theorem train_cells_family {T : ℝ} (hT : 0 < T) (requested : Finset ℝ)
    (hin : ∀ y ∈ requested, y ∈ Icc 0 T) :
    ∃ C : ℝ → Cells T, (∀ R, (C R).hasCuts requested) ∧
      ∀ η > (0 : ℝ), ∀ᶠ R in atTop, (C R).margin ≤ η ∧ (C R).mesh ≤ η := by
  let step (R : ℝ) := (max 1 R)⁻¹
  have step_pos (R : ℝ) : 0 < step R := inv_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))
  choose C hcuts hmargin hmesh using fun R => train_cells_exists hT (step_pos R) requested hin
  refine ⟨C, hcuts, ?_⟩
  intro η hη
  have ht : Tendsto step atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    simp [step, max_eq_right hR]
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with R hR
  exact ⟨(hmargin R).trans (le_of_lt hR), (hmesh R).trans (le_of_lt hR)⟩

/-- Every interior time interval wider than the lattice spacing contains
a site strictly between its endpoints. -/
theorem train_site_in_interval {T R u v : ℝ} (band : QG.ScalarModel.BH.BandPackets)
    (hR : 0 < R) (hv : v ≤ T) (hwidth : band.sep / R ^ 2 < v - u) :
    ∃ k : ℕ, site T R band k ∈ Ioo u v := by
  let d := band.sep / R ^ 2
  have hd : 0 < d := div_pos band.positive.1 (by positivity)
  obtain ⟨z, hz, h₁, h₂⟩ := timeGrid_between hd (show 0 ≤ T - v by linarith)
    (le_refl (T - u)) (show d < (T - u) - (T - v) by linarith)
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨k, ?_⟩
  change u < T - k * band.sep / R ^ 2 ∧ T - k * band.sep / R ^ 2 < v
  rw [mul_div_assoc]
  change u < T - k * d ∧ T - k * d < v
  exact ⟨by linarith, by linarith⟩

private def siteSet {n : ℕ} {T : ℝ} (C : Cells T) (R : ℝ) (bands : Fin n → BandPackets)
    (harmonics : Finset ModeIndex) : Finset (ModeIndex × Fin n × ℕ) :=
  let cap := fun ν => ⌊T / ((bands ν).sep / R ^ 2)⌋₊ + 1
  (harmonics ×ˢ (Finset.univ.biUnion fun ν : Fin n => (Finset.range (cap ν)).image (ν, ·))).filter
    fun p => C.covers (site T R (bands p.2.1) p.2.2)

private theorem mem_siteSet {n : ℕ} {T R : ℝ} (hR : 0 < R) (C : Cells T)
    (bands : Fin n → BandPackets) (harmonics : Finset ModeIndex) (j : ModeIndex) (ν : Fin n) (k : ℕ) :
    (j, ν, k) ∈ siteSet C R bands harmonics ↔ j ∈ harmonics ∧ C.covers (site T R (bands ν) k) := by
  classical
  constructor
  · intro h
    have hf := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp hf.1).1, hf.2⟩
  · rintro ⟨hj, hC⟩
    have hp := (complete_cells_iff C).mp hC
    have hpos : 0 < site T R (bands ν) k := C.interior.1.trans hp.1
    let d := (bands ν).sep / R ^ 2
    have hd : 0 < d := div_pos (bands ν).positive.1 (by positivity)
    have hk : (k : ℝ) ≤ T / d := by
      apply (le_div_iff₀ hd).mpr
      change 0 < T - k * (bands ν).sep / R ^ 2 at hpos
      rw [mul_div_assoc] at hpos
      change (k : ℝ) * d ≤ T
      exact (sub_pos.mp hpos).le
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, ?_⟩, hC⟩
    exact Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hk)), rfl⟩⟩

/-- Sort a finite set by physical date, retaining every simultaneous address
by breaking ties with a fixed finite enumeration. -/
private theorem chronological {α : Type} [Fintype α] (time : α → ℝ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Monotone (time ∘ e) := by
  classical
  let base := Fintype.equivFin α
  let key (a : α) : ℝ ×ₗ Fin (Fintype.card α) := toLex (time a, base a)
  have hk : Function.Injective key := by
    intro a b h
    apply base.injective
    exact congrArg (fun k => (ofLex k).2) h
  let : LinearOrder α := LinearOrder.lift' key hk
  let iso := (Finset.univ : Finset α).orderIsoOfFin Finset.card_univ
  let e := iso.toEquiv.trans (Equiv.subtypeUnivEquiv fun a : α => Finset.mem_univ a)
  refine ⟨e, ?_⟩
  intro i j hij
  have h : key (e i) ≤ key (e j) := by
    change (iso i).val ≤ (iso j).val
    exact iso.monotone hij
  exact Prod.Lex.monotone_fst_ofLex h

/-- The tape and address fields of the canonical train, with each selected
site appearing once even when its date coincides with another. -/
structure TrainTape {n : ℕ} {T : ℝ} (C : Cells T) (R : ℝ) (bands : Fin n → BandPackets)
    (harmonics : Finset ModeIndex) where
  tape : Tape
  address : Fin tape.n ↪ ModeIndex × Fin n × ℕ
  complete : ∀ j ν k, (j, ν, k) ∈ Set.range address ↔ j ∈ harmonics ∧ C.covers (site T R (bands ν) k)
  dated : ∀ j, tape.time j ∈ Icc 0 T ∧ tape.time j = site T R (bands (address j).2.1) (address j).2.2

def trainTape {n : ℕ} {T R : ℝ} (hR : 0 < R) (C : Cells T) (bands : Fin n → BandPackets)
    (harmonics : Finset ModeIndex) (digits : ModeIndex × Fin n × ℕ → ℕ)
    (hDigits : ∀ p, 0 < digits p) : TrainTape C R bands harmonics := by
  classical
  let S := siteSet C R bands harmonics
  let time (p : S) := site T R (bands p.1.2.1) p.1.2.2
  let e := Classical.choose (chronological time)
  let address := e.toEmbedding.trans (Function.Embedding.subtype fun p => p ∈ S)
  refine {
    tape := ⟨Fintype.card ↥S, fun j => digits (address j), fun j => hDigits _, time ∘ e,
      Classical.choose_spec (chronological time)⟩
    address := address
    complete := ?_
    dated := ?_ }
  · intro j ν k
    rw [← mem_siteSet hR C bands harmonics]
    constructor
    · rintro ⟨p, hp⟩
      exact hp ▸ (e p).2
    · intro h
      exact ⟨e.symm ⟨_, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨_, h⟩)⟩
  · intro j
    have hv := (mem_siteSet hR C bands harmonics _ _ _).mp (e j).2
    have ht := (complete_cells_iff C).mp hv.2
    exact ⟨⟨(C.interior.1.trans ht.1).le, ht.2.trans (by linarith [C.interior.1])⟩, rfl⟩

/-- The prefix at a requested cut includes every complete addressed site
whose physical date is at or before that cut. -/
theorem TrainTape.through_site {n : ℕ} {T R u : ℝ} {C : Cells T} {bands : Fin n → BandPackets}
    {harmonics : Finset ModeIndex} (L : TrainTape C R bands harmonics) (j : Fin L.tape.n) :
    j ∈ L.tape.through u ↔ site T R (bands (L.address j).2.1) (L.address j).2.2 ≤ u := by
  simp [Tape.through, (L.dated j).2]

end QG.Scalar.Binding
