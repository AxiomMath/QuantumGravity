import QG.Scalar.Scattering.Products.OrderedPower

/-! Coherent testing on a finite interval of occupations. -/

noncomputable section
open Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} (S : Sectors H)

def orderedLow (n : ℕ) : Submodule ℂ H.E where
  carrier := {v | ∀ m, n < m → orderedCount S m v = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hu hv m hm := by rw [map_add, hu m hm, hv m hm, add_zero]
  smul_mem' z _ hv m hm := by rw [map_smul, hv m hm, smul_zero]

theorem orderedLow_mono {m n : ℕ} (h : m ≤ n) : orderedLow S m ≤ orderedLow S n :=
  fun _ hv k hk => hv k (h.trans_lt hk)

theorem orderedLow_of_count {m n : ℕ} (h : m ≤ n) {v : H.E}
    (hv : orderedCount S m v = v) : v ∈ orderedLow S n := by
  intro k hk
  have hkm := (h.trans_lt hk).ne'
  rw [← hv, orderedCount_count, ite_eq_right hkm]

theorem orderedLow_vac : S.vac ∈ orderedLow S 0 := by
  rw [← orderedPower_zero S 0]
  exact orderedLow_of_count S le_rfl (orderedCount_power S 0 0)

theorem orderedLow_sum {n : ℕ} {v : H.E} (hv : v ∈ orderedLow S n) :
    ∑ k ∈ Finset.range (n+1), orderedCount S k v = v := by
  have h : HasSum (fun k => orderedCount S k v) v := wickVertexDyadic_numberSector_sum S v
  exact (hasSum_sum_of_ne_finset_zero (s := Finset.range (n+1))
    (f := fun k => orderedCount S k v)
    (fun k hk => hv k (Nat.lt_of_succ_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hk))))).unique h

theorem orderedLow_ext {n : ℕ} (T U : Op H)
    (h : ∀ k ≤ n, ∀ v, T (orderedPower S k v) = U (orderedPower S k v))
    {x : H.E} (hx : x ∈ orderedLow S n) : T x = U x := by
  rw [← orderedLow_sum S hx, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hker : Submodule.span ℂ (range (orderedPower S k)) ≤ (T-U).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact sub_eq_zero.mpr (h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) v)
  exact sub_eq_zero.mp (show orderedCount S k x ∈ (T-U).ker from
    closure_minimal hker (T-U).isClosed_ker (orderedPower_span S k x))

/-- A column given one input occupation at a time. -/
def orderedAct (X : ℕ → Op H) (n : ℕ) : Op H :=
  ∑ k ∈ Finset.range (n+1), X k

/-- A normal symbol on commuting coherent vectors, with at most two
additional particles from an application. -/
structure OrderedExpansion (X : ℕ → Op H) (σ : realFrameSpace → realFrameSpace → ℂ) : Prop where
  input : ∀ n v, X n (orderedCount S n v) = X n v
  output : ∀ n v, X n v ∈ orderedLow S (n+2)
  series : ∀ v : realFrameSpace, ∃ y, HasSum (fun n => X n (S.expVec (configuration v))) y ∧
    ∀ u : realFrameSpace, ⟪S.expVec (configuration u), y⟫_ℂ =
      σ u v * Complex.exp (⟪u,v⟫_ℝ : ℂ)

namespace OrderedExpansion
variable {S} {X Y : ℕ → Op H} {σ τ : realFrameSpace → realFrameSpace → ℂ}

theorem act_power (h : OrderedExpansion S X σ) {m n : ℕ} (hm : m ≤ n) (u : realFrameSpace) :
    orderedAct X n (orderedPower S m u) = X m (S.expVec (configuration u)) := by
  rw [orderedAct, sum_apply, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hm))]
  · exact h.input _ _
  · intro k _ hk
    rw [← h.input k, orderedPower, orderedCount_count, ite_eq_right hk, map_zero]

theorem act_count (h : OrderedExpansion S X σ) {m n : ℕ} (hm : m ≤ n) (v : H.E) :
    orderedAct X n (orderedCount S m v) = X m v := by
  rw [orderedAct, sum_apply, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr
    (Nat.lt_succ_of_le hm))]
  · exact h.input _ _
  · intro k _ hk
    rw [← h.input k, orderedCount_count, ite_eq_right hk, map_zero]

theorem act_low (h : OrderedExpansion S X σ) {m n : ℕ} (hm : m ≤ n)
    {v : H.E} (hv : v ∈ orderedLow S m) :
    orderedAct X n v ∈ orderedLow S (m+2) := by
  rw [← orderedLow_sum S hv, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hkm := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [h.act_count (hkm.trans hm)]
  exact orderedLow_mono S (Nat.add_le_add_right hkm 2) (h.output k v)

theorem add (h : OrderedExpansion S X σ) (g : OrderedExpansion S Y τ) :
    OrderedExpansion S (X + Y) (fun u v => σ u v + τ u v) where
  input n v := by simp only [Pi.add_apply, add_apply, h.input, g.input]
  output n v := Submodule.add_mem _ (h.output n v) (g.output n v)
  series v := by
    obtain ⟨y, hy, ey⟩ := h.series v
    obtain ⟨z, hz, ez⟩ := g.series v
    refine ⟨y+z, hy.add hz, fun u => ?_⟩
    rw [inner_add_right, ey, ez, add_mul]

theorem smul (h : OrderedExpansion S X σ) (a : ℂ) :
    OrderedExpansion S (a • X) (fun u v => a * σ u v) where
  input n v := by simp only [Pi.smul_apply, smul_apply, h.input]
  output n v := Submodule.smul_mem _ a (h.output n v)
  series v := by
    obtain ⟨y, hy, ey⟩ := h.series v
    refine ⟨a • y, hy.const_smul a, fun u => ?_⟩
    rw [inner_smul_right, ey, mul_assoc]

theorem series_scale (h : OrderedExpansion S X σ) (v : realFrameSpace) (t : ℝ) :
    ∃ y, HasSum (fun n => (t : ℂ)^n • X n (S.expVec (configuration v))) y ∧
      ∀ u : realFrameSpace, ⟪S.expVec (configuration u), y⟫_ℂ =
        σ u (t • v) * Complex.exp (⟪u,t • v⟫_ℝ : ℂ) := by
  obtain ⟨y, hy, ey⟩ := h.series (t • v)
  refine ⟨y, hy.congr_fun ?_, ey⟩
  intro n
  symm
  rw [← h.input n (S.expVec (configuration (t • v)))]
  change X n (orderedPower S n (t • v)) = _
  rw [orderedPower_smul, map_smul]
  exact congrArg ((t : ℂ)^n • ·) (h.input n _)

end OrderedExpansion

end QG.Scalar.Scattering
