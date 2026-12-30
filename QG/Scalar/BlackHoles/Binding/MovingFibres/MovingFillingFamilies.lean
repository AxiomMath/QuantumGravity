import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

/-! Scale-wise disjoint filling supports shared by the two mate signs. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology ComplexConjugate
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.Scalar.Binding.MovingFilling

namespace QG.Scalar.Binding.MovingFillingFamilies

open private mid_pos from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private radius_pos lower_le_edge from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMesh

theorem midpoint_bounds (a : Cell) :
    r a.dyad / 5 ≤ a.mid ∧ a.mid ≤ ((a.scaleIndex : ℝ) + 1) ^ 4 := by
  have hlo : r a.dyad / 5 ≤ a.mid := by
    unfold Cell.mid
    linarith [lower_le_edge a a.index, lower_le_edge a (a.index + 1)]
  refine ⟨hlo, ?_⟩
  have hr : a.mid ^ (1 / 4 : ℝ) - 1 / 2 ≤ (a.scaleIndex : ℝ) := Nat.le_ceil _
  have hR : a.mid ^ (1 / 4 : ℝ) ≤ (a.scaleIndex : ℝ) + 1 := by linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (mid_pos a).le _) hR 4
  rw [← Real.rpow_natCast, ← Real.rpow_mul (mid_pos a).le] at hpow
  norm_num at hpow
  exact hpow

theorem index_bound (a : Cell) (h : a.band.Nonempty) :
    (a.index : ℝ) < 2 * (r a.dyad) ^ 3 := by
  obtain ⟨η, hη⟩ := h
  have hcap : edge a a.index < 21 * r a.dyad / 10 :=
    hη.1.trans_lt (hη.2.trans_le (min_le_left _ _))
  rw [edge, min_lt_iff] at hcap
  have hn := hcap.resolve_left (lt_irrefl _)
  have hR := radius_pos a.dyad
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hR.le,
    Real.rpow_ofNat, ← div_eq_mul_inv] at hn
  have hi : (a.index : ℝ) / (r a.dyad) ^ 2 < 2 * r a.dyad := by linarith only [hn, hR]
  have hx := (div_lt_iff₀ (pow_pos hR 2)).mp hi
  convert hx using 1
  ring

/-- The full signed cell labels with nonempty bands at a fixed rounded scale. -/
abbrev ActiveCell (m : ℕ) := {a : Cell // a.scaleIndex = m ∧ a.band.Nonempty}

theorem activeCell_finite (m : ℕ) : Finite (ActiveCell m) := by
  let J := ⌈5 * ((m : ℝ) + 1) ^ 4⌉₊
  let K := ⌈2 * (r J) ^ 3⌉₊
  have hJ (a : ActiveCell m) : a.val.dyad ≤ J := by
    have hmid := midpoint_bounds a.val
    rw [a.property.1] at hmid
    have hb : r a.val.dyad ≤ 5 * ((m : ℝ) + 1) ^ 4 := by linarith only [hmid.1, hmid.2]
    have hd : (a.val.dyad : ℝ) ≤ r a.val.dyad := by
      unfold r
      exact_mod_cast (Nat.lt_pow_self (n := a.val.dyad) (by decide : 1 < (2 : ℕ))).le
    exact_mod_cast (hd.trans (hb.trans (Nat.le_ceil _)) : (a.val.dyad : ℝ) ≤ (J : ℝ))
  have hK (a : ActiveCell m) : a.val.index ≤ K := by
    have hr : r a.val.dyad ≤ r J := pow_le_pow_right₀ (by norm_num) (hJ a)
    have hp := pow_le_pow_left₀ (radius_pos a.val.dyad).le hr 3
    have hi := (index_bound a.val a.property.2).le.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    exact_mod_cast (hi.trans (Nat.le_ceil _) : (a.val.index : ℝ) ≤ (K : ℝ))
  let e (a : ActiveCell m) : Fin (J + 1) × Bool × Bool × Fin (K + 1) :=
    (⟨a.val.dyad, Nat.lt_succ_of_le (hJ a)⟩, a.val.positive, a.val.parity,
      ⟨a.val.index, Nat.lt_succ_of_le (hK a)⟩)
  apply Finite.of_injective e
  intro a b h
  have hd := congrArg (fun q => q.1.val) h
  have hc := congrArg (fun q => q.2.1) h
  have hp := congrArg (fun q => q.2.2.1) h
  have hi := congrArg (fun q => q.2.2.2.val) h
  apply Subtype.ext
  change a.val.dyad = b.val.dyad at hd
  change a.val.positive = b.val.positive at hc
  change a.val.parity = b.val.parity at hp
  change a.val.index = b.val.index at hi
  suffices ∀ x y : Cell, x.dyad = y.dyad → x.positive = y.positive →
      x.parity = y.parity → x.index = y.index → x = y from
    this a.val b.val hd hc hp hi
  intro x y
  cases x
  cases y
  simp only [Cell.mk.injEq]
  exact fun h₁ h₂ h₃ h₄ => ⟨h₁, h₂, h₃, h₄⟩

/-- The representative whose positive flag is false. Its other three labels are unchanged. -/
def representative (a : Cell) : Cell := {a with positive := false}

@[simp] theorem representative_mate (a : Cell) : representative a.mate = representative a := rfl
@[simp] theorem representative_scaleIndex (a : Cell) :
    (representative a).scaleIndex = a.scaleIndex := rfl

theorem representative_eq_iff (a b : Cell) :
    representative a = representative b ↔ b = a ∨ b = a.mate := by
  cases a with
  | mk j s p i =>
    cases b with
    | mk j' s' p' i' =>
      cases s <;> cases s' <;> simp [representative, Cell.mate, Cell.mk.injEq, eq_comm]

/-- An active representative counts both signs only once. -/
abbrev RowCell (m : ℕ) :=
  {a : Cell // a.positive = false ∧ a.scaleIndex = m ∧ a.band.Nonempty}

instance (m : ℕ) : Finite (RowCell m) :=
  haveI := activeCell_finite m
  Finite.of_injective (fun a : RowCell m => (⟨a.val, a.property.2⟩ : ActiveCell m))
    (fun _ _ h => Subtype.ext (congrArg (fun q : ActiveCell m => q.val) h))

def rowCell {m : ℕ} (a : ActiveCell m) : RowCell m :=
  ⟨representative a.val, rfl, a.property.1, a.property.2⟩

def mate {m : ℕ} (a : ActiveCell m) : ActiveCell m :=
  ⟨a.val.mate, a.property.1, a.property.2⟩

@[simp] theorem rowCell_mate {m : ℕ} (a : ActiveCell m) : rowCell (mate a) = rowCell a := rfl

private theorem distinct_points {ι : Type*} [Finite ι] (U : ι → Set ℝ)
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ f : ι → ℝ, Function.Injective f ∧ ∀ i, f i ∈ U i := by
  let _ := Fintype.ofFinite ι
  have H (s : Finset ι) : ∃ f : ι → ℝ, Set.InjOn f s ∧ ∀ i ∈ s, f i ∈ U i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f, hf, hU⟩ := ih
      obtain ⟨x, hx⟩ := hne i
      obtain ⟨l, u, hxc, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((ho i).mem_nhds hx)
      obtain ⟨y, hy, hyf⟩ :=
        (Set.Ioo_infinite (hxc.1.trans hxc.2)).exists_notMem_finite (s.finite_toSet.image f)
      let g (j : ι) := if j = i then y else f j
      refine ⟨g, ?_, ?_⟩
      · intro j hj k hk he
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hj hk
        rcases hj with rfl | hj <;> rcases hk with rfl | hk
        · rfl
        · exact (hyf ⟨k, hk, by simpa [g, ne_of_mem_of_not_mem hk hi] using he.symm⟩).elim
        · exact (hyf ⟨j, hj, by simpa [g, ne_of_mem_of_not_mem hj hi] using he⟩).elim
        · exact hf hj hk (by simpa [g, ne_of_mem_of_not_mem hj hi, ne_of_mem_of_not_mem hk hi] using he)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [g] using hsub hy
        · simpa [g, ne_of_mem_of_not_mem hj hi] using hU j hj
  obtain ⟨f, hf, hm⟩ := H Finset.univ
  exact ⟨f, fun _ _ he => hf (Finset.mem_univ _) (Finset.mem_univ _) he, fun i => hm i (Finset.mem_univ _)⟩

/-- A finite family of nonempty open subsets of the real line admits disjoint subintervals. -/
theorem disjoint_subintervals {ι : Type*} [Finite ι] (U : ι → Set ℝ)
    (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ l u : ι → ℝ, (∀ i, l i < u i ∧ Ioo (l i) (u i) ⊆ U i) ∧
      Pairwise fun i j => Disjoint (Ioo (l i) (u i)) (Ioo (l j) (u j)) := by
  obtain ⟨f, hf, hm⟩ := distinct_points U ho hne
  let W (i : ι) := U i ∩ ⋂ j : {j : ι // j ≠ i}, Metric.ball (f i) (dist (f i) (f j.val) / 2)
  have hW (i : ι) : IsOpen (W i) := (ho i).inter (isOpen_iInter_of_finite fun _ => Metric.isOpen_ball)
  have hmem (i : ι) : f i ∈ W i := by
    refine ⟨hm i, mem_iInter.mpr fun j => ?_⟩
    rw [Metric.mem_ball, dist_self]
    exact half_pos (dist_pos.mpr (hf.ne (Ne.symm j.property)))
  have hb (i : ι) := mem_nhds_iff_exists_Ioo_subset.mp ((hW i).mem_nhds (hmem i))
  choose l u hlu hsub using hb
  refine ⟨l, u, fun i => ⟨(hlu i).1.trans (hlu i).2, (hsub i).trans inter_subset_left⟩, ?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hyi hyj
  have hi := Metric.mem_ball.mp (mem_iInter.mp (hsub i hyi).2 ⟨j, hij.symm⟩)
  have hj := Metric.mem_ball.mp (mem_iInter.mp (hsub j hyj).2 ⟨i, hij⟩)
  have ht := dist_triangle (f i) y (f j)
  rw [dist_comm (f i) y] at ht
  rw [dist_comm (f j) (f i)] at hj
  linarith

/-- A distinct energy interval for every representative and digit at a fixed scale. -/
structure Family {b : Radius} (p : Body.Calibration b) (C τ : ℝ) (m : ℕ)
    (N : RowCell m → ℕ) where
  constant_pos : 0 < C
  bands : ∀ a : RowCell m, Bands p a.val
  lower : (Σ a : RowCell m, Fin (N a)) → ℝ
  upper : (Σ a : RowCell m, Fin (N a)) → ℝ
  interval : ∀ q, lower q < upper q ∧
    Ioo (lower q) (upper q) ⊆ energyWindow p q.1.val C τ
  apart : Pairwise fun q s => Disjoint (Ioo (lower q) (upper q)) (Ioo (lower s) (upper s))

variable {b : Radius} {p : Body.Calibration b} {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ}
variable (F : Family p C τ m N) (c : Constants)

theorem uniform_family_exists (p : Body.Calibration b) {C τ : ℝ} (hC : 0 < C) :
    ∃ first : ℕ, ∀ m ≥ first, ∀ N : RowCell m → ℕ, Nonempty (Family p C τ m N) := by
  obtain ⟨first, hs⟩ := uniform_bands p
  refine ⟨first, fun m hm N => ?_⟩
  have hband (a : RowCell m) : Bands p a.val :=
    hs a.val (by rw [a.property.2.1]; exact hm)
  let U (q : Σ a : RowCell m, Fin (N a)) := energyWindow p q.1.val C τ
  obtain ⟨l, u, h, hd⟩ := disjoint_subintervals U
    (fun q => energyWindow_open p q.1.val C τ)
    (fun q => ⟨target p q.1.val, target_mem_energyWindow p (hband q.1) hC⟩)
  exact ⟨⟨hC, hband, l, u, h, hd⟩⟩

namespace Family

def bin (a : ActiveCell m) (i : Fin (N (rowCell a))) : Set ℝ :=
  Ioo (F.lower ⟨rowCell a, i⟩) (F.upper ⟨rowCell a, i⟩)

theorem bin_spec (a : ActiveCell m) (i : Fin (N (rowCell a))) :
    IsOpen (F.bin a i) ∧ (F.bin a i).Nonempty ∧ F.bin a i ⊆ energyWindow p a.val C τ :=
  ⟨isOpen_Ioo, nonempty_Ioo.mpr (F.interval ⟨rowCell a, i⟩).1,
    (F.interval ⟨rowCell a, i⟩).2⟩

theorem bin_apart {a b : ActiveCell m} {i : Fin (N (rowCell a))} {j : Fin (N (rowCell b))}
    (h : rowCell a ≠ rowCell b ∨ i.val ≠ j.val) : Disjoint (F.bin a i) (F.bin b j) := by
  apply F.apart
  intro he
  rcases h with h | h
  · exact h (congrArg Sigma.fst he)
  · exact h (congrArg (fun t : Σ a : RowCell m, Fin (N a) => t.2.val) he)

/-- The exact canonically supported all-scalar filling in a signed cell. -/
def fill (a : ActiveCell m) (l i : ℕ) : Sector l :=
  MovingFilling.fill c a.val C τ (F.bin a) l i

@[simp] theorem fill_mate (a : ActiveCell m) (l i : ℕ) :
    F.fill c (mate a) l i = F.fill c a l i := rfl

theorem fill_at_size (a : ActiveCell m) (i : Fin (N (rowCell a))) :
    F.fill c a (size a.val) i = wave c a.val C τ (F.bin a i) :=
  MovingFilling.fill_at_size c a.val C τ (F.bin a) i

theorem valid (a : ActiveCell m) (i : Fin (N (rowCell a))) :
    SymmetricSector (F.fill c a (size a.val) i) := by
  rw [F.fill_at_size c]
  obtain ⟨ho, hn, hs⟩ := F.bin_spec a i
  exact wave_valid p c (F.bands (rowCell a)) F.constant_pos ho hn hs

theorem unit (a : ActiveCell m) (i : Fin (N (rowCell a))) :
    sectorInner (F.fill c a (size a.val) i) (F.fill c a (size a.val) i) = 1 := by
  rw [F.fill_at_size c]
  obtain ⟨ho, hn, hs⟩ := F.bin_spec a i
  exact wave_unit p c (F.bands (rowCell a)) F.constant_pos ho hn hs

theorem read_bin {a : ActiveCell m} {l i : ℕ} {k : Shell l} {σ : Spins l}
    (hk : F.fill c a l i k σ ≠ 0) :
    ∃ hi : i < N (rowCell a), l = size a.val ∧
      Body.bandSum c k (Body.filling a.val.scale) ∈ F.bin a ⟨i, hi⟩ := by
  by_cases hl : l = size a.val
  · subst l
    by_cases hi : i < N (rowCell a)
    · change F.fill c a (size a.val) (⟨i, hi⟩ : Fin (N (rowCell a))) k σ ≠ 0 at hk
      rw [F.fill_at_size c] at hk
      obtain ⟨ho, hn, hs⟩ := F.bin_spec a ⟨i, hi⟩
      exact ⟨hi, rfl, (wave_reads p c (F.bands (rowCell a)) F.constant_pos ho hn hs hk).2.2.1⟩
    · simp [Family.fill, MovingFilling.fill, hi] at hk
  · simp [Family.fill, MovingFilling.fill, hl] at hk

/-- The exact frozen moving-row conditions for the extended filling family. -/
theorem fill_reads (a : ActiveCell m) (l i : ℕ) :
    ∀ᵐ k : Shell l ∂volume, ∀ σ, F.fill c a l i k σ ≠ 0 →
      let D := Body.bandSum c k (Body.filling a.val.scale)
      let primary := {h | Body.marker a.val.scale true h ≠ 0}
      let secondary := {h | Body.secondMarker a.val.scale h}
      |D - (a.val.mid / Body.kappa p true) ^ (8 / 3 : ℝ) / a.val.scale| ≤
          a.val.scale ^ (-1 + 2 * τ : ℝ) ∧
        ‖QG.Canonical.BodyPlacement.bandMomentum c k (Body.filling a.val.scale)‖ ≤
          a.val.scale ^ (-1 + 2 * τ : ℝ) ∧
        ‖QG.Canonical.BodyPlacement.bandMomentum c k primary‖ ≤ a.val.scale ^ (-1 + τ : ℝ) ∧
        ‖QG.Canonical.BodyPlacement.bandMomentum c k secondary‖ ≤ a.val.scale ^ (-1 + τ : ℝ) ∧
        ‖Body.momentum c k‖ ≤ C * a.val.scale ^ (-1 + 2 * τ : ℝ) ∧
        |Body.charge p true (a.val.scale * D) - a.val.mid| ≤ C * a.val.scale ^ (-5 / 3 + 2 * τ : ℝ) ∧
        Even (Finset.univ.filter (fun j => σ j = sc)).card ∧
        ∀ j, frequency c (k j) ∈ Body.filling a.val.scale ∪ primary ∪ secondary :=
  Eventually.of_forall fun k σ hk =>
    MovingFilling.fill_reads p c (F.bands (rowCell a)) F.constant_pos (F.bin_spec a) l i k σ hk

/-- Different representatives or digits have disjoint supports on every physical sector. -/
theorem fill_apart {a b : ActiveCell m} {i j : ℕ}
    (h : rowCell a ≠ rowCell b ∨ i ≠ j) (l : ℕ) (k : Shell l) (σ ρ : Spins l) :
    F.fill c a l i k σ = 0 ∨ F.fill c b l j k ρ = 0 := by
  by_contra! hn
  obtain ⟨hi, _, hI⟩ := F.read_bin c hn.1
  obtain ⟨hj, _, hJ⟩ := F.read_bin c hn.2
  have he : a.val.scale = b.val.scale := by
    unfold Cell.scale
    rw [a.property.1, b.property.1]
  rw [← he] at hJ
  exact Set.disjoint_left.mp (F.bin_apart (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) h) hI hJ

theorem fill_apart_of_ne_mate {a b : ActiveCell m} (h : b.val ≠ a.val) (hm : b.val ≠ a.val.mate)
    (l i j : ℕ) (k : Shell l) (σ ρ : Spins l) :
    F.fill c a l i k σ = 0 ∨ F.fill c b l j k ρ = 0 := by
  apply F.fill_apart c (Or.inl ?_) l k σ ρ
  intro he
  rcases (representative_eq_iff a.val b.val).mp (congrArg Subtype.val he) with he | he
  · exact h he
  · exact hm he

theorem fill_conj (a : ActiveCell m) (l i : ℕ) (k : Shell l) (σ : Spins l) :
    conj (F.fill c a l i k σ) = F.fill c a l i k σ := by
  by_cases hl : l = size a.val
  · subst l
    by_cases hi : i < N (rowCell a)
    · change conj (F.fill c a (size a.val) (⟨i, hi⟩ : Fin (N (rowCell a))) k σ) = _
      rw [F.fill_at_size c]
      exact wave_conj c a.val C τ (F.bin a ⟨i, hi⟩) k σ
    · simp [Family.fill, MovingFilling.fill, hi]
  · simp [Family.fill, MovingFilling.fill, hl]

theorem fill_pairing_zero {a b : ActiveCell m} {i j : ℕ}
    (h : rowCell a ≠ rowCell b ∨ i ≠ j) (l : ℕ) :
    sectorInner (F.fill c a l i) (F.fill c b l j) = 0 := by
  unfold sectorInner
  have hz (k : Shell l) (σ : Spins l) :
      conj (F.fill c a l i k σ) * F.fill c b l j k σ = 0 := by
    rcases F.fill_apart c h l k σ σ with h₁ | h₂
    · simp [h₁]
    · simp [h₂]
  simp only [hz, Finset.sum_const_zero, integral_zero]

end Family

end QG.Scalar.Binding.MovingFillingFamilies
