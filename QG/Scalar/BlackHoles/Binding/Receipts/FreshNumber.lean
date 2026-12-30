import QG.Canonical.BlackHoles.Capture
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
The number exchange on the certified fresh-write splits.
-/

noncomputable section
open scoped Classical InnerProductSpace
open QG.Recognition QG.Witness QG.Scalar.Records
open QG.ScalarModel QG.Canonical.NumberRails Set

namespace QG.Scalar.Binding.FreshNumber

private def triangular (m : ℕ) : ℕ := (m+1).choose 2

private theorem triangular_succ (m : ℕ) :
    triangular (m+1) = triangular m + (m+1) := by
  unfold triangular
  rw [Nat.choose_succ_succ' (m+1) 1, Nat.choose_one_right]
  exact Nat.add_comm (m+1) ((m+1).choose 2)

private theorem triangular_strictMono : StrictMono triangular :=
  strictMono_nat_of_lt_succ fun m => by rw [triangular_succ]; omega

private def diagonalOrder (p : Pattern) : ℕ := triangular (p 0 + p 1) + p 0

private theorem diagonalOrder_range (p : Pattern) :
    triangular (p 0 + p 1) ≤ diagonalOrder p ∧
    diagonalOrder p < triangular (p 0 + p 1 + 1) := by
  rw [triangular_succ]
  unfold diagonalOrder
  omega

private theorem diagonalOrder_injective : Function.Injective diagonalOrder := by
  intro p q hpq
  have hp := diagonalOrder_range p
  have hq := diagonalOrder_range q
  have hs : p 0 + p 1 = q 0 + q 1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have htri : triangular (p 0 + p 1 + 1) ≤ triangular (q 0 + q 1) :=
        triangular_strictMono.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have htri : triangular (q 0 + q 1 + 1) ≤ triangular (p 0 + p 1) :=
        triangular_strictMono.monotone (Nat.succ_le_of_lt hgt)
      omega
  have h₀ : p 0 = q 0 := by
    unfold diagonalOrder at hpq
    rw [hs] at hpq
    exact Nat.add_left_cancel hpq
  have h₁ : p 1 = q 1 := by omega
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem exists_diagonal (k : ℕ) :
    ∃ m, triangular m ≤ k ∧ k < triangular (m+1) := by
  induction k with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨m, hlo, hhi⟩ := ih
    by_cases h : k+1 < triangular (m+1)
    · exact ⟨m, by omega, h⟩
    · refine ⟨m+1, by omega, ?_⟩
      rw [triangular_succ (m+1)]
      omega

private theorem diagonalOrder_surjective : Function.Surjective diagonalOrder := by
  intro k
  obtain ⟨m, hlo, hhi⟩ := exists_diagonal k
  let r := k - triangular m
  have hr : r ≤ m := by rw [triangular_succ] at hhi; omega
  let p : Pattern := ![r, m-r]
  refine ⟨p, ?_⟩
  have hsum : r + (m-r) = m := by omega
  change triangular (r + (m-r)) + r = k
  rw [hsum]
  omega

private theorem orderDoublet_eq_swap (p : Pattern) :
    BH.orderDoublet p = Equiv.swap 0 2 (diagonalOrder p) := by
  let m := p 0 + p 1
  change (if m = 1 then p 1 else if m = 0 then 2 else m*(m+1)/2+p 0) =
    Equiv.swap 0 2 (triangular m+p 0)
  by_cases h₁ : m = 1
  · rw [ite_eq_left h₁]
    have ht : triangular m = 1 := by rw [h₁]; decide
    rw [ht]
    have hm : p 0 + p 1 = 1 := h₁
    rcases Nat.eq_zero_or_pos (p 0) with hz | hp
    · have hy : p 1 = 1 := by omega
      simp [hy, hz, Equiv.swap_apply_of_ne_of_ne (by decide : (1 : ℕ) ≠ 0) (by decide : (1 : ℕ) ≠ 2)]
    · have hx : p 0 = 1 := by omega
      have hy : p 1 = 0 := by omega
      simpa only [hx, hy] using (Equiv.swap_apply_right (a := (0 : ℕ)) (b := 2)).symm
  · by_cases h₀ : m = 0
    · rw [ite_eq_right h₁, ite_eq_left h₀]
      have hx : p 0 = 0 := by have hm : p 0 + p 1 = 0 := h₀; omega
      rw [h₀, hx]
      exact (Equiv.swap_apply_left (a := (0 : ℕ)) (b := 2)).symm
    · rw [ite_eq_right h₁, ite_eq_right h₀]
      have ht : 3 ≤ triangular m :=
        triangular_strictMono.monotone (show 2 ≤ m by omega)
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      unfold triangular
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm m (m+1)]

/-- The certified diagonal order is bijective, including the specially ordered vacuum and one-particle states. -/
theorem orderDoublet_bijective : Function.Bijective (BH.orderDoublet : Pattern → ℕ) := by
  have h : BH.orderDoublet = Equiv.swap 0 2 ∘ diagonalOrder := funext orderDoublet_eq_swap
  rw [h]
  exact (Equiv.swap 0 2).bijective.comp ⟨diagonalOrder_injective, diagonalOrder_surjective⟩

def orderEquiv : Pattern ≃ ℕ := Equiv.ofBijective BH.orderDoublet orderDoublet_bijective

@[simp] theorem orderEquiv_apply (p : Pattern) : orderEquiv p = BH.orderDoublet p := rfl

/-- Exchange the parity of the number address with the fresh bit, keeping the quotient. -/
def parityExchange (z : ℕ × Fin 2) : ℕ × Fin 2 :=
  (2*(z.1/2) + z.2.val, ⟨z.1 % 2, Nat.mod_lt _ (by decide)⟩)

theorem parityExchange_involutive : Function.Involutive parityExchange := by
  rintro ⟨k, j⟩
  have hj := j.isLt
  apply Prod.ext
  · change 2 * ((2*(k/2) + j.val)/2) + k % 2 = k
    omega
  · apply Fin.ext
    change (2*(k/2) + j.val) % 2 = j.val
    omega

/-- Parity exchange in the canonical doublet coordinates. -/
def doubletExchange (z : Pattern × Fin 2) : Pattern × Fin 2 :=
  let y := parityExchange (orderEquiv z.1, z.2)
  (orderEquiv.symm y.1, y.2)

theorem doubletExchange_involutive : Function.Involutive doubletExchange := by
  intro z
  have h := parityExchange_involutive (orderEquiv z.1, z.2)
  apply Prod.ext
  · change orderEquiv.symm
      (parityExchange (orderEquiv (orderEquiv.symm (parityExchange (orderEquiv z.1, z.2)).1),
        (parityExchange (orderEquiv z.1, z.2)).2)).1 = z.1
    rw [Equiv.apply_symm_apply]
    exact orderEquiv.symm_apply_eq.mpr (congrArg Prod.fst h)
  · change (parityExchange (orderEquiv (orderEquiv.symm (parityExchange (orderEquiv z.1, z.2)).1),
      (parityExchange (orderEquiv z.1, z.2)).2)).2 = z.2
    rw [Equiv.apply_symm_apply]
    exact congrArg Prod.snd h

theorem doubletExchange_order (p : Pattern) (j : Fin 2) :
    BH.orderDoublet (doubletExchange (p,j)).1 = 2*(BH.orderDoublet p/2) + j.val :=
  orderEquiv.apply_symm_apply _

theorem doubletExchange_bit (p : Pattern) (j : Fin 2) :
    (doubletExchange (p,j)).2.val = BH.orderDoublet p % 2 := rfl

/-- Replace the counts on the two selected rails, leaving all other counts fixed. -/
def replaceRails (rails : Fin 2 ↪ Fin 5) (n : Fin 5 → ℕ) (p : Pattern) : Fin 5 → ℕ :=
  fun l => if h : l ∈ range rails then p (Classical.choose h) else n l

@[simp] theorem replaceRails_on (rails : Fin 2 ↪ Fin 5) (n : Fin 5 → ℕ) (p : Pattern) (j : Fin 2) :
    replaceRails rails n p (rails j) = p j := by
  have h : rails j ∈ range rails := mem_range_self j
  rw [replaceRails, dite_eq_left h, rails.injective (Classical.choose_spec h)]

theorem replaceRails_off (rails : Fin 2 ↪ Fin 5) (n : Fin 5 → ℕ) (p : Pattern)
    {l : Fin 5} (h : l ∉ range rails) :
    replaceRails rails n p l = n l := by rw [replaceRails, dite_eq_right h]

abbrev Address := (Fin 5 → ℕ) × Fin 2

/-- The same exchange on an arbitrary ordered pair of rails in the five-mode frame. -/
def exchange (rails : Fin 2 ↪ Fin 5) (z : Address) : Address :=
  let y := doubletExchange (z.1 ∘ rails, z.2)
  (replaceRails rails z.1 y.1, y.2)

theorem exchange_rails (rails : Fin 2 ↪ Fin 5) (n : Fin 5 → ℕ) (j : Fin 2) :
    (exchange rails (n,j)).1 ∘ rails = (doubletExchange (n ∘ rails,j)).1 := by
  funext k
  exact replaceRails_on rails n _ k

theorem exchange_off (rails : Fin 2 ↪ Fin 5) (n : Fin 5 → ℕ) (j : Fin 2)
    {l : Fin 5} (h : l ∉ range rails) : (exchange rails (n,j)).1 l = n l :=
  replaceRails_off rails n _ h

theorem exchange_order (rails : Fin 2 ↪ Fin 5) (n : Fin 5 → ℕ) (j : Fin 2) :
    BH.orderDoublet ((exchange rails (n,j)).1 ∘ rails) =
      2*(BH.orderDoublet (n ∘ rails)/2) + j.val := by
  rw [exchange_rails, doubletExchange_order]

theorem exchange_spent (rails : Fin 2 ↪ Fin 5) (n : Fin 5 → ℕ) (j : Fin 2) :
    (exchange rails (n,j)).2.val = BH.orderDoublet (n ∘ rails) % 2 := rfl

theorem exchange_involutive (rails : Fin 2 ↪ Fin 5) : Function.Involutive (exchange rails) := by
  rintro ⟨n,j⟩
  let m := (exchange rails (n,j)).1
  let a := (exchange rails (n,j)).2
  have hma : (m ∘ rails,a) = doubletExchange (n ∘ rails,j) :=
    Prod.ext (exchange_rails rails n j) rfl
  have h := doubletExchange_involutive (n ∘ rails,j)
  apply Prod.ext
  · funext l
    change (exchange rails (m,a)).1 l = n l
    by_cases hl : l ∈ range rails
    · obtain ⟨k,rfl⟩ := hl
      have he := (exchange_rails rails m a).trans (congrArg Prod.fst
        ((congrArg doubletExchange hma).trans h))
      exact congrFun he k
    · rw [exchange_off rails m a hl]
      exact exchange_off rails n j hl
  · change (doubletExchange (m ∘ rails,a)).2 = j
    exact congrArg Prod.snd ((congrArg doubletExchange hma).trans h)

/-- The number-index clauses of the certified fresh-write action. -/
theorem action_indices (rails : Fin 2 ↪ Fin 5) (n : Fin 5 → ℕ) (j : Fin 2) :
    ∃ (m : Fin 5 → ℕ) (a : Fin 2),
      (∀ l, l ∉ range rails → m l = n l) ∧
      let k := BH.orderDoublet (n ∘ rails)
      BH.orderDoublet (m ∘ rails) = 2*(k/2) + j.val ∧ a.val = k%2 :=
  ⟨(exchange rails (n,j)).1, (exchange rails (n,j)).2, fun _ h => exchange_off rails n j h,
    exchange_order rails n j, exchange_spent rails n j⟩

private theorem numberBasis_inner (p q : Pattern) :
    ⟪basis p, basis q⟫_ℂ = if p = q then 1 else 0 := by
  unfold basis
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : p = q
  · subst q
    simp
  · simp [h]

private theorem numberBasis_norm (p : Pattern) : ‖basis p‖ = 1 := by
  unfold basis
  rw [lp.norm_single (E := fun _ : Pattern => ℂ) (by simp : 0 < (2 : ENNReal)), norm_one]

private theorem numberBasis_total : Total basis := by
  apply (totalSpan _).mpr
  intro v
  refine mem_closure_of_tendsto (lp.hasSum_single (by simp) v)
    (Filter.Eventually.of_forall fun s => Submodule.sum_mem _ fun p _ => ?_)
  have hp : basis p ∈ Submodule.span ℂ (range basis) :=
    Submodule.subset_span (mem_range_self p)
  have he : lp.single 2 p (v p) = v p • basis p := by
    apply lp.ext
    funext q
    by_cases h : p = q
    · subst q
      simp [basis]
    · simp [basis, lp.single_apply, Ne.symm h]
  rw [he]
  exact Submodule.smul_mem _ _ hp

private theorem map_mem_of_total {H K : Hilbert} {ι : Type} {u : ι → H.E}
    (hu : Total u) (T : Between H K) (S : Submodule ℂ K.E)
    (hS : IsClosed (S : Set K.E)) (h : ∀ i, T (u i) ∈ S) (x : H.E) : T x ∈ S := by
  have hs : Submodule.span ℂ (range u) ≤ S.comap T.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  exact closure_minimal hs (hS.preimage T.continuous) ((totalSpan _).mp hu x)

private theorem pair_total_of_total {H K L : Hilbert} {ι κ : Type}
    (J : Split H K L) {u : ι → H.E} {v : κ → K.E}
    (hu : Total u) (hv : Total v) : Total (fun p : ι × κ => J.pair (u p.1) (v p.2)) := by
  apply (totalSpan _).mpr
  let S := Submodule.span ℂ (range fun p : ι × κ => J.pair (u p.1) (v p.2))
  have hs : Submodule.span ℂ {w | ∃ x y, w = J.pair x y} ≤ S.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    refine map_mem_of_total hv (pairWith (swapLegs J) x) S.topologicalClosure
      S.isClosed_topologicalClosure (fun j => ?_) y
    exact map_mem_of_total hu (pairWith J (v j)) S.topologicalClosure
      S.isClosed_topologicalClosure (fun i =>
        S.le_topologicalClosure (Submodule.subset_span (mem_range_self (i,j)))) x
  intro z
  exact closure_minimal hs S.isClosed_topologicalClosure (J.full z)

private def splitBasis {H K L : Hilbert} (number : Split Number H K)
    (spent : Split K Qubit L) (z : (Pattern × Fin 2) × H.E) : L.E :=
  spent.pair (number.pair (basis z.1.1) z.2) (ket z.1.2)

private theorem splitBasis_total {H K L : Hilbert} (number : Split Number H K)
    (spent : Split K Qubit L) : Total (splitBasis number spent) := by
  have hId : Total (id : H.E → H.E) := by
    apply (totalSpan _).mpr
    rw [range_id, Submodule.span_univ, Submodule.top_coe]
    exact dense_univ
  have hn := pair_total_of_total number numberBasis_total hId
  have h := pair_total_of_total spent hn (ket_total (Fin 2))
  apply (totalSpan _).mpr
  apply ((totalSpan _).mp h).mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨⟨p,v⟩,j⟩,rfl⟩
  exact ⟨((p,j),v),rfl⟩

private theorem splitBasis_exchange_exists {H K L : Hilbert} (number : Split Number H K)
    (spent : Split K Qubit L) :
    ∃ U : Unitary L L, ∀ z,
      U (splitBasis number spent z) = splitBasis number spent (doubletExchange z.1, z.2) := by
  have h := splitBasis_total number spent
  have hinner (z w : (Pattern × Fin 2) × H.E) :
      ⟪splitBasis number spent z, splitBasis number spent w⟫_ℂ =
        if z.1 = w.1 then ⟪z.2,w.2⟫_ℂ else 0 := by
    unfold splitBasis
    rw [spent.inner, number.inner, numberBasis_inner z.1.1 w.1.1, ket_inner z.1.2 w.1.2]
    by_cases hp : z.1.1 = w.1.1 <;> simp [Prod.ext_iff, hp]
  refine totalEquiv h ((totalSpan _).mpr ?_) (Matrix.ext fun z w => ?_)
  · apply ((totalSpan _).mp h).mono (Submodule.span_mono ?_)
    rintro _ ⟨⟨z,v⟩,rfl⟩
    refine ⟨(doubletExchange z,v), ?_⟩
    change splitBasis number spent (doubletExchange (doubletExchange z),v) = _
    rw [doubletExchange_involutive]
  · rw [Matrix.gram_apply, Matrix.gram_apply]
    rw [hinner, hinner]
    exact if_congr doubletExchange_involutive.injective.eq_iff.symm rfl rfl

/-- The exchange of the rail address parity and the fresh qubit on the supplied splits. -/
def swap {H K L : Hilbert} (number : Split Number H K) (spent : Split K Qubit L) :
    Unitary L L :=
  (splitBasis_exchange_exists number spent).choose

theorem swap_apply {H K L : Hilbert} (number : Split Number H K) (spent : Split K Qubit L)
    (p : Pattern) (v : H.E) (j : Fin 2) :
    swap number spent (spent.pair (number.pair (basis p) v) (ket j)) =
      spent.pair (number.pair (basis (doubletExchange (p,j)).1) v)
        (ket (doubletExchange (p,j)).2) :=
  (splitBasis_exchange_exists number spent).choose_spec ((p,j),v)

theorem swap_involutive {H K L : Hilbert} (number : Split Number H K) (spent : Split K Qubit L) :
    Function.Involutive (swap number spent) := by
  have he : (swap number spent).trans (swap number spent) = LinearIsometryEquiv.refl ℂ L.E := by
    apply unitaryOnTotal (splitBasis_total number spent)
    intro z
    change swap number spent (swap number spent (splitBasis number spent z)) =
      splitBasis number spent z
    unfold swap
    rw [(splitBasis_exchange_exists number spent).choose_spec,
      (splitBasis_exchange_exists number spent).choose_spec]
    change splitBasis number spent (doubletExchange (doubletExchange z.1),z.2) = _
    rw [doubletExchange_involutive]
  intro x
  exact DFunLike.congr_fun he x

private theorem swap_commute_remainder {H K L : Hilbert} (number : Split Number H K)
    (spent : Split K Qubit L) (Y : Op H) :
    Commute (unitaryOp (swap number spent)) (spent.left.pull (number.right.pull Y)) := by
  apply onTotal (splitBasis_total number spent)
  rintro ⟨⟨p,j⟩,v⟩
  simp only [mul_apply_eq_comp, splitBasis, spent.first, number.second]
  change swap number spent (spent.pair (number.pair (basis p) (Y v)) (ket j)) =
    spent.left.pull (number.right.pull Y)
      (swap number spent (spent.pair (number.pair (basis p) v) (ket j)))
  rw [swap_apply, swap_apply, spent.first, number.second]

private theorem preparation_exists {H K M N L : Hilbert} (source : Split H K M)
    (target : Split N K L) (enter : Iso H N) :
    ∃ zero : Iso M L, ∀ v u, zero (source.pair v u) = target.pair (enter v) u := by
  let v (p : H.E × K.E) := target.pair (enter p.1) p.2
  have hgram : Matrix.gram ℂ v = Matrix.gram ℂ (fun p : H.E × K.E => source.pair p.1 p.2) := by
    ext p q
    rw [Matrix.gram_apply, Matrix.gram_apply]
    change ⟪target.pair (enter p.1) p.2, target.pair (enter q.1) q.2⟫_ℂ =
      ⟪source.pair p.1 p.2, source.pair q.1 q.2⟫_ℂ
    rw [target.inner, source.inner, enter.inner_map_map]
  have hnorm := QG.Registration.combination_norm hgram
  let zero := (Finsupp.linearCombination ℂ v).extendOfIsometry (pairTotal source) hnorm
  refine ⟨zero, fun z u => ?_⟩
  have h := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ v) (pairTotal source) hnorm
    (Finsupp.single (z,u) 1)
  simpa only [Finsupp.linearCombination_single, one_smul] using h

section Columns

open QG.ScalarModel.Null
variable {c : Constants} {x : Realized c} {w : Field x} {J : ℝ} {F : BH.Barrier}
  {f : Factors x} {B : QG.Canonical.BH.System w f J F} {i : Bool} {R κ : ℝ} {L : QG.Canonical.BH.Strip B}
  (A : QG.Canonical.BH.Columns L i R κ) {output : Hilbert} (spent : Split x.H Qubit output)

/-- The vector action required by the certified fresh write, on all occupations and remainders. -/
theorem action (n : Fin 5 → ℕ) (j : Fin 2) :
    ∃ (m : Fin 5 → ℕ) (a : Fin 2), (∀ l, l ∉ range A.rails → m l = n l) ∧
      let k := BH.orderDoublet (n ∘ A.rails)
      BH.orderDoublet (m ∘ A.rails) = 2*(k/2) + j.val ∧ a.val = k%2 ∧
      ∀ v : A.physical.rem.E, swap A.number.split spent (spent.pair (A.physical.V n v) (ket j)) =
        spent.pair (A.physical.V m v) (ket a) := by
  let m := (exchange A.rails (n,j)).1
  let a := (exchange A.rails (n,j)).2
  refine ⟨m, a, fun _ h => exchange_off A.rails n j h, exchange_order A.rails n j,
    exchange_spent A.rails n j, fun v => ?_⟩
  have hrest : (fun k : Others A.rails => m k.val) = fun k => n k.val :=
    funext fun k => exchange_off A.rails n j k.property
  have hrails : m ∘ A.rails = (doubletExchange (n ∘ A.rails,j)).1 := exchange_rails A.rails n j
  rw [← A.number.columns n v, ← A.number.columns m v, hrest, hrails, swap_apply]
  rfl

/-- The exchange lies in the algebra generated by the two rails and the spent qubit. -/
theorem localSwap :
    unitaryOp (swap A.number.split spent) ∈
      generated ((spent.left.pull '' A.algebra) ∪ range spent.right.pull) := by
  intro T hT
  have hqubit (Y : Op Qubit) : Commute T (spent.right.pull Y) :=
    hT _ (Or.inl (Or.inr (mem_range_self Y)))
  let e : Qubit.E := ket (0 : Fin 2)
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).norm_eq_one 0
  let T₀ := sandwich (pairWith spent e) T
  have hT₀ : spent.left.pull T₀ = T := left_of_commute spent e he T hqubit
  have hnumber (X : Op Number) : Commute T₀ (A.number.split.left.pull X) := by
    have hmem : A.number.split.left.pull X ∈ A.algebra := by
      change A.number.split.left.pull X ∈ A.physical.axes (range A.rails)
      rw [← A.number.algebra]
      exact mem_range_self X
    have hcomm := hT _ (Or.inl (Or.inl ⟨_, hmem, rfl⟩))
    apply ContinuousLinearMap.ext
    intro v
    have hp := DFunLike.congr_fun hcomm.eq (spent.pair v e)
    rw [← hT₀] at hp
    simp only [mul_apply_eq_comp, spent.first] at hp
    have hslice := congrArg (fun z => (pairWith spent e).adjoint z) hp
    simpa only [pairWith_adjoint, inner_self_eq_norm_sq_to_K, he, one_pow,
      RCLike.ofReal_one, one_smul, mul_apply_eq_comp] using hslice
  let e₀ := basis (0 : Pattern)
  have he₀ : ‖e₀‖ = 1 := numberBasis_norm _
  let Y := sandwich (pairWith (swapLegs A.number.split) e₀) T₀
  have hY : A.number.split.right.pull Y = T₀ :=
    left_of_commute (swapLegs A.number.split) e₀ he₀ T₀ hnumber
  rw [← hT₀, ← hY]
  exact swap_commute_remainder A.number.split spent Y

/-- The certified fresh write on supplied source and spent splits. -/
def ofSplits {input : Hilbert} (source : Split BH.Letters Qubit input) : QG.Canonical.BH.FreshWrite A :=
  let prepare := preparation_exists source spent (A.atTime (QG.Canonical.BH.trappedTime B i R))
  { input := input
    source := source
    output := output
    spent := spent
    swap := swap A.number.split spent
    action := action A spent
    zero := prepare.choose
    preparation := prepare.choose_spec
    localSwap := localSwap A spent }

end Columns

end QG.Scalar.Binding.FreshNumber
