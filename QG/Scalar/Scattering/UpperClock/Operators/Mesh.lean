import QG.Scalar.Scattering.UpperClock.Operators.Cells

/-! Upper energy partition of `sp:II:timing`, before choosing radial widths. Every
prescribed coarse boundary is an actual endpoint, including a reserve start. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering

def widthBound (ε u : ℝ) :=
  min (ε * u * Real.exp (-u - 1/u))
    (min (Real.exp (-u^16)) (Real.exp (-Real.exp ((1+u)^501))))

theorem widthBound_pos {ε u : ℝ} (he : 0 < ε) (hu : 0 < u) : 0 < widthBound ε u := by
  unfold widthBound
  positivity

private theorem block_budget {ε l u : ℝ} (he : 0 < ε) (hl : 0 < l) (h : l < u) :
    ∃ δ > (0 : ℝ), δ ≤ l ∧ ∀ x ∈ Icc l u, δ ≤ widthBound ε x := by
  have hc : ContinuousOn (widthBound ε) (Icc l u) := by
    have hn : ∀ x ∈ Icc l u, x ≠ 0 := fun _ hx => (hl.trans_le hx.1).ne'
    unfold widthBound
    fun_prop (disch := exact hn)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.le) hc
  exact ⟨min l (widthBound ε x), lt_min hl (widthBound_pos he (hl.trans_le hx.1)),
    min_le_left _ _, fun y hy => (min_le_right _ _).trans (hmin hy)⟩

structure UpperMesh (b : ℕ → ℝ) (ε : ℝ) where
  start : 0 < b 0
  inc : StrictMono b
  grows : Tendsto b atTop atTop
  budget : ℕ → ℝ
  bound : ∀ n, budget n ≤ b n ∧ ∀ x ∈ Icc (b n) (b (n+1)), budget n ≤ widthBound ε x
  part : ∀ n, Subdivision (b n) (b (n+1)) (budget n)

def upperMesh (b : ℕ → ℝ) (ε : ℝ) (he : 0 < ε) (h0 : 0 < b 0)
    (hi : StrictMono b) (ht : Tendsto b atTop atTop) : UpperMesh b ε := by
  have h (n : ℕ) := block_budget he (h0.trans_le (hi.monotone (Nat.zero_le n)))
    (hi (Nat.lt_succ_self n))
  choose δ hδ hbound using h
  exact ⟨h0, hi, ht, δ, hbound, fun n => subdivision _ _ _ (hi (Nat.lt_succ_self n)) (hδ n)⟩

namespace UpperMesh
variable {b : ℕ → ℝ} {ε : ℝ} (M : UpperMesh b ε)

abbrev Index := Σ n, Fin (M.part n).count
def lower (i : M.Index) := (M.part i.1).point i.2.val
def upper (i : M.Index) := (M.part i.1).point (i.2.val + 1)
def cell (i : M.Index) := Ico (M.lower i) (M.upper i)

theorem endpoints (i : M.Index) :
    b i.1 ≤ M.lower i ∧ M.lower i < M.upper i ∧ M.upper i ≤ b (i.1+1) := by
  let s := M.part i.1
  exact ⟨s.start.symm.le.trans (s.mono.monotone (Nat.zero_le _)),
    s.mono (Nat.lt_succ_self _), (s.mono.monotone i.2.isLt).trans s.stop.le⟩

theorem boundary (n : ℕ) : ∃ i : M.Index, M.lower i = b n :=
  ⟨⟨n, 0, (M.part n).positive⟩, (M.part n).start⟩

theorem covers : (⋃ i, M.cell i) = Ici (b 0) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact (M.inc.monotone (Nat.zero_le _)).trans ((M.endpoints i).1.trans hi.1)
  · intro hx
    obtain ⟨N, hN⟩ := (M.grows.eventually (eventually_gt_atTop x)).exists
    have h := Ico_subset_biUnion_Ico N b (show x ∈ Ico (b 0) (b N) from ⟨hx, hN⟩)
    simp only [mem_iUnion] at h
    obtain ⟨n, _, hn⟩ := h
    obtain ⟨j, hj⟩ := (M.part n).covers hn
    exact ⟨⟨n, j⟩, hj⟩

theorem disjoint : Pairwise (fun i j => Disjoint (M.cell i) (M.cell j)) := by
  rintro ⟨n,i⟩ ⟨m,j⟩ h
  rcases lt_trichotomy n m with hl | rfl | hg
  · exact Set.disjoint_left.mpr fun _ hi hj =>
      (((M.part n).subset i hi).2.trans_le (M.inc.monotone hl)).not_ge ((M.part m).subset j hj).1
  · exact (M.part n).disjoint fun e => h (by change i = j at e; rw [e])
  · exact Set.disjoint_left.mpr fun _ hi hj =>
      (((M.part m).subset j hj).2.trans_le (M.inc.monotone hg)).not_ge ((M.part n).subset i hi).1

theorem locallyFinite : LocallyFinite M.cell := by
  intro x
  obtain ⟨N, hN⟩ := (M.grows.eventually (eventually_gt_atTop x)).exists
  refine ⟨Iio (b N), Iio_mem_nhds hN, ?_⟩
  let embed : (Σ n : Fin N, Fin (M.part n.val).count) → M.Index := fun i => ⟨i.1.val, i.2⟩
  apply (finite_range embed).subset
  rintro ⟨n,j⟩ ⟨y, hy, hyN⟩
  have hn : n < N := M.inc.lt_iff_lt.mp (((M.part n).subset j hy).1.trans_lt hyN)
  exact ⟨⟨⟨n, hn⟩, j⟩, rfl⟩

theorem widths (i : M.Index) :
    let l := M.lower i
    let u := M.upper i
    0 < l ∧ l < u ∧ u / l ≤ 2 ∧ u-l ≤ ε*u*Real.exp (-u-1/u) ∧
      u-l ≤ Real.exp (-u^16) ∧ u-l ≤ Real.exp (-Real.exp ((1+u)^501)) := by
  obtain ⟨hl, hlu, hu⟩ := M.endpoints i
  have hp := M.start.trans_le ((M.inc.monotone (Nat.zero_le _)).trans hl)
  have hs : M.upper i - M.lower i ≤ M.budget i.1 := (M.part i.1).small _ i.2.isLt
  have ht := hs.trans ((M.bound i.1).2 _ ⟨hl.trans hlu.le, hu⟩)
  exact ⟨hp, hlu, (div_le_iff₀ hp).mpr (by linarith [(M.bound i.1).1]),
    (le_min_iff.mp ht).1, le_min_iff.mp (le_min_iff.mp ht).2⟩

end UpperMesh

/-- The bottom cell block ends at the reserve. Above that endpoint,
include every dyadic boundary, in particular each prescribed power of eight. -/
def layers (B E : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => B
  | 1 => E
  | n+2 => 2 ^ (N+n)

theorem particle_mesh (B E ε : ℝ) (hB : 0 < B) (hE : B < E) (he : 0 < ε) :
    ∃ b : ℕ → ℝ, b 0 = B ∧ b 1 = E ∧ (∀ j : ℕ, E < 2^j → (2:ℝ)^j ∈ Set.range b) ∧
      (∀ j : ℕ, 4*E ≤ 8^j → (8:ℝ)^j ∈ Set.range b) ∧ Nonempty (UpperMesh b ε) := by
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hex : ∃ n : ℕ, E < (2:ℝ)^n := (ht.eventually (eventually_gt_atTop E)).exists
  let N := Nat.find hex
  let b := layers B E N
  have hi : StrictMono b := by
    apply strictMono_nat_of_lt_succ
    rintro (_ | _ | n)
    · exact hE
    · simpa only [b, layers, Nat.add_zero] using Nat.find_spec hex
    · exact pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (show N+n < N+(n+1) by omega)
  have hd (j : ℕ) (h : E < (2:ℝ)^j) : (2:ℝ)^j ∈ Set.range b := by
    have hle : N ≤ j := Nat.find_min' hex h
    exact ⟨j - N + 2, by simp only [b, layers, Nat.add_sub_of_le hle]⟩
  have hg : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun x => ?_
    obtain ⟨j, hj⟩ := (ht.eventually (eventually_gt_atTop (max x E))).exists
    obtain ⟨n, hn⟩ := hd j ((le_max_right _ _).trans_lt hj)
    filter_upwards [eventually_ge_atTop n] with i hi'
    exact ((le_max_left _ _).trans hj.le).trans (hn.ge.trans (hi.monotone hi'))
  refine ⟨b, rfl, rfl, hd, ?_, ⟨upperMesh b ε he hB hi hg⟩⟩
  intro j hj
  rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul] at hj ⊢
  exact hd _ (by linarith)

end QG.Scalar.Scattering
