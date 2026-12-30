import QG.Canonical.Controller
import QG.Recognition.Total

/-! Occupation permutations and their bounded physical generators. -/

noncomputable section
open scoped Classical InnerProductSpace Nat
namespace QG.Scalar.Laboratory
open ScalarModel QG.Recognition

/-- The complete ordinary columns span a dense subspace. -/
theorem labColumnTotal {H : Hilbert} {ι : Type} (D : Columns H ι) :
    Total (fun a : ι × D.rem.E => D.V a.1 a.2) := by
  apply (totalSpan _).mpr
  have h : Set.range (fun a : ι × D.rem.E => D.V a.1 a.2) = ⋃ i, Set.range (D.V i) := by
    ext x
    simp only [Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, v⟩, rfl⟩
      exact ⟨i, v, rfl⟩
    · rintro ⟨i, v, rfl⟩
      exact ⟨⟨i, v⟩, rfl⟩
  rw [h]
  exact D.total

/-- The complete occupation columns implement any bijection of the
occupation index without moving the original spectator. -/
theorem labOccupation_permutation {H : Hilbert} {ι : Type} (D : Columns H ι) (p : ι ≃ ι) :
    ∃ U : Unitary H H, ∀ i v, U (D.V i v) = D.V (p i) v := by
  let a := fun q : ι × D.rem.E => D.V q.1 q.2
  let b := fun q : ι × D.rem.E => D.V (p q.1) q.2
  have ha : Total a := labColumnTotal D
  have hb : Total b := by
    have h : Set.range b = Set.range a := by
      ext z
      constructor
      · rintro ⟨⟨i, v⟩, rfl⟩
        exact ⟨(p i, v), rfl⟩
      · rintro ⟨⟨i, v⟩, rfl⟩
        exact ⟨(p.symm i, v), by simp [a, b]⟩
    exact (totalSpan _).mpr (h ▸ (totalSpan _).mp ha)
  have hGram : Matrix.gram ℂ a = Matrix.gram ℂ b := by
    ext ⟨i,v⟩ ⟨j,u⟩
    change ⟪D.V i v, D.V j u⟫_ℂ = ⟪D.V (p i) v, D.V (p j) u⟫_ℂ
    by_cases hij : i = j
    · subst j
      rw [(D.V i).inner_map_map, (D.V (p i)).inner_map_map]
    · rw [D.orthogonal i j hij, D.orthogonal (p i) (p j) (fun h => hij (p.injective h))]
  obtain ⟨U,hU⟩ := totalEquiv ha hb hGram
  exact ⟨U, fun i v => hU (i, v)⟩

/-- A two-cycle on the occupation indices remains involutive on the entire
physical space, including superpositions across all original columns. -/
theorem labOccupation_involution {H : Hilbert} {ι : Type} (D : Columns H ι)
    {p : ι → ι} (hp : Function.Involutive p) :
    ∃ U : Unitary H H, Function.Involutive U ∧ ∀ i v, U (D.V i v) = D.V (p i) v := by
  obtain ⟨U, hU⟩ := labOccupation_permutation D hp.toPerm
  refine ⟨U, ?_, hU⟩
  have he : U.trans U = LinearIsometryEquiv.refl ℂ H.E := by
    apply unitaryOnTotal (labColumnTotal D)
    rintro ⟨i,v⟩
    change U (U (D.V i v)) = D.V i v
    rw [hU, hU]
    exact congrArg (fun j => D.V j v) (hp i)
  exact fun v => DFunLike.congr_fun he v

private theorem lab_exp_apply_eigen {H : Hilbert} (T : Op H) (v : H.E) (a : ℂ)
    (h : T v = a • v) : NormedSpace.exp T v = Complex.exp a • v := by
  have hpow (n : ℕ) : (T ^ n) v = a ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  let ev : Op H →L[ℂ] H.E := ContinuousLinearMap.apply ℂ H.E v
  have h1 := ev.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v
  have hw (n : ℕ) : ev ((n !⁻¹ : ℂ) • T ^ n) = (((n !⁻¹ : ℂ) • a ^ n) : ℂ) • v := by
    change (n !⁻¹ : ℂ) • (T ^ n) v = _
    rw [hpow, smul_smul]
    rfl
  simp only [hw] at h1
  rw [Complex.exp_eq_exp_ℂ]
  exact h1.unique h2

/-- The generator is π on the antisymmetric columns and zero on the
fixed columns of the full physical two-cycle. -/
theorem labLog_of_involution {c : Constants} {x : Realized c} {w : Field x}
    {ι : Type} [Fintype ι] {A : OscFrame w ι} (D : Lab.Ordinary A)
    (m : Lab.Step ι) (U : Unitary x.H x.H) (hU : Function.Involutive U)
    (hstep : Canonical.Timing.does D U m) :
    Canonical.Timing.logGate D m ((Real.pi / 2) • (1 - unitaryOp U)) := by
  let K : Op x.H := (Real.pi / 2) • (1 - unitaryOp U)
  have hSelf : (unitaryOp U).adjoint = unitaryOp U := by
    have h : U.symm = U := LinearIsometryEquiv.ext fun v => by
      apply U.injective
      rw [U.apply_symm_apply, hU v]
    exact U.adjoint_eq_symm.trans (congrArg unitaryOp h)
  have hK : IsSelfAdjoint K := by
    change star ((Real.pi / 2) • (1 - unitaryOp U)) = (Real.pi / 2) • (1 - unitaryOp U)
    rw [star_smul, star_trivial, star_sub, star_one, ContinuousLinearMap.star_eq_adjoint, hSelf]
  have hOne : ‖(1 : Op x.H)‖ ≤ 1 :=
    (LinearIsometryEquiv.refl ℂ x.H.E).toLinearIsometry.norm_toContinuousLinearMap_le
  have hNorm : ‖K‖ ≤ Real.pi := by
    calc
      _ = (Real.pi / 2) * ‖(1 : Op x.H) - unitaryOp U‖ := by
        dsimp only [K]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (Real.pi / 2) * (1 + 1) := mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add hOne U.toLinearIsometry.norm_toContinuousLinearMap_le))
        (by positivity)
      _ = _ := by ring
  refine ⟨hK, hNorm, U, hstep, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    let p := (1 / 2 : ℂ) • (v + U v)
    let q := (1 / 2 : ℂ) • (v - U v)
    have hv : p + q = v := by
      dsimp [p, q]
      module
    have hp : U p = p := by
      simp only [p, map_smul, map_add, hU v, add_comm]
    have hq : U q = -q := by
      simp only [q, map_smul, map_sub, hU v]
      module
    let T := (-Complex.I) • K
    have coeff (z : x.H.E) : T z = (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • (z - U z) := by
      simp only [T, K, smul_apply, one_apply_eq_self, sub_apply, ← Complex.coe_smul, smul_smul]
      rfl
    have hP : T p = (0 : ℂ) • p := by rw [coeff, hp, sub_self, smul_zero, zero_smul]
    have hQ : T q = (- (Real.pi : ℂ) * Complex.I) • q := by
      rw [coeff, hq, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      congr 1
      push_cast
      ring
    have he : Complex.exp (- (Real.pi : ℂ) * Complex.I) = -1 := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    change NormedSpace.exp T v = U v
    rw [← hv, map_add, map_add, lab_exp_apply_eigen T p 0 hP,
      lab_exp_apply_eigen T q _ hQ, Complex.exp_zero, he, one_smul, neg_one_smul, hp, hq]
  · intro v hv
    change (Real.pi / 2) • (v - U v) = 0
    rw [hv, sub_self, smul_zero]

section GateLocality

variable {ι : Type}

private theorem localGates_commute {F G : (ι → ℕ) → (ι → ℕ)} {A B : Set ι}
    (hAB : Disjoint A B)
    (hF : ∀ a i, i ∉ A → F a i = a i)
    (hG : ∀ a i, i ∉ B → G a i = a i)
    (hFA : ∀ a b, Set.EqOn a b A → Set.EqOn (F a) (F b) A)
    (hGB : ∀ a b, Set.EqOn a b B → Set.EqOn (G a) (G b) B) : Function.Commute F G := by
  intro a
  funext i
  by_cases hi : i ∈ A
  · have h : Set.EqOn (G a) a A := fun j hj => hG a j (Set.disjoint_left.mp hAB hj)
    exact (hFA (G a) a h hi).trans (hG (F a) i (Set.disjoint_left.mp hAB hi)).symm
  · by_cases hj : i ∈ B
    · have h : Set.EqOn (F a) a B := fun j hj => hF a j (Set.disjoint_left.mp hAB.symm hj)
      exact (hF (G a) i hi).trans (hGB (F a) a h hj).symm
    · rw [hF (G a) i hi, hG (F a) i hj, hF a i hi, hG a i hj]

private theorem commuting_involutions_comp {F G : (ι → ℕ) → (ι → ℕ)}
    (hF : Function.Involutive F) (hG : Function.Involutive G) (hFG : Function.Commute F G) :
    Function.Involutive (G ∘ F) := by
  intro a
  change G (F (G (F a))) = a
  rw [hFG (F a), hF a, hG a]

open private token_congr from QG.Canonical.Propagation

private theorem labPropagate_local (I J : Lab.Row ι) :
    ∀ a b, Set.EqOn a b (Set.range I ∪ Set.range J) →
      Set.EqOn (Canonical.Timing.propagate I J a) (Canonical.Timing.propagate I J b)
        (Set.range I ∪ Set.range J) := by
  intro a b h i hi
  have hr : Lab.ready J a ↔ Lab.ready J b := by
    unfold Lab.ready
    simp only [fun j => h (Set.mem_union_right _ ⟨j, rfl⟩)]
  have ht (k : Fin 4) : Lab.tokenAt J a k ↔ Lab.tokenAt J b k := by
    unfold Lab.tokenAt
    simp only [fun j => h (Set.mem_union_right _ ⟨j, rfl⟩)]
  have ht' := token_congr (I := I) (fun j => h (Set.mem_union_left _ ⟨j, rfl⟩))
  rw [Canonical.Timing.propagate, Canonical.Timing.propagate, ht']
  cases t : Canonical.Timing.token I b with
  | none => exact h hi
  | some k =>
    change Lab.toggle J k a i = Lab.toggle J k b i
    have hUpdate (n : ℕ) : Function.update a (J k) n i = Function.update b (J k) n i := by
      by_cases hk : i = J k
      · subst i
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, h hi]
    simp only [Lab.toggle, hr, ht, ite_apply, hUpdate, h hi]

/-- The two frozen transfers for a copy form an involution. -/
theorem labCopy_involution {c : Constants} {x : Realized c} {w : Field x}
    [Fintype ι] {A : OscFrame w ι} (D : Lab.Ordinary A) (J : Lab.Writers ι)
    (hJ : ∀ b, Function.Injective (J true b))
    (hInside : ∀ b, Disjoint (Set.range (J false b)) (Set.range (J true b)))
    (hApart : Disjoint (Set.range (J false false) ∪ Set.range (J true false))
      (Set.range (J false true) ∪ Set.range (J true true))) :
    ∃ U : Unitary x.H x.H, Function.Involutive U ∧ Canonical.Timing.does D U (.copy J) := by
  let F := Canonical.Timing.propagate (J false false) (J true false)
  let G := Canonical.Timing.propagate (J false true) (J true true)
  have hF := Canonical.Timing.propagate_involutive (hJ false) (hInside false)
  have hG := Canonical.Timing.propagate_involutive (hJ true) (hInside true)
  have hFG : Function.Commute F G := localGates_commute hApart
    (fun _ _ h => Canonical.Timing.propagate_spectator _ (fun hm => h (Set.mem_union_right _ hm)))
    (fun _ _ h => Canonical.Timing.propagate_spectator _ (fun hm => h (Set.mem_union_right _ hm)))
    (labPropagate_local _ _) (labPropagate_local _ _)
  obtain ⟨U,hU,hAct⟩ := labOccupation_involution D.toColumns (commuting_involutions_comp hF hG hFG)
  exact ⟨U, hU, hAct⟩

/-- Disjoint copy cells implement the two exact `propagate` transfers by
one bounded logarithm on the ordinary occupation carrier. -/
theorem labCopy_logGate {c : Constants} {x : Realized c} {w : Field x}
    [Fintype ι] {A : OscFrame w ι} (D : Lab.Ordinary A) (J : Lab.Writers ι)
    (hJ : ∀ b, Function.Injective (J true b))
    (hInside : ∀ b, Disjoint (Set.range (J false b)) (Set.range (J true b)))
    (hApart : Disjoint (Set.range (J false false) ∪ Set.range (J true false))
      (Set.range (J false true) ∪ Set.range (J true true))) :
    ∃ K : Op x.H, Canonical.Timing.logGate D (.copy J) K := by
  obtain ⟨U, hU, hAct⟩ := labCopy_involution D J hJ hInside hApart
  exact ⟨_, labLog_of_involution D _ U hU hAct⟩

private theorem labExchange_spectator (I J : Lab.OnePair ι) (a : ι → ℕ) {i : ι}
    (hi : i ∉ Set.range I ∪ Set.range J) : Lab.exchangeOne I J a i = a i := by
  have hI (b : Bool) : i ≠ I b := fun h => hi (Set.mem_union_left _ ⟨b,h.symm⟩)
  have hJ (b : Bool) : i ≠ J b := fun h => hi (Set.mem_union_right _ ⟨b,h.symm⟩)
  simp only [Lab.exchangeOne, ite_apply, Lab.exchangeBit, hI, hJ, ite_false, ite_self]

private theorem labExchange_local (I J : Lab.OnePair ι) :
    ∀ a b, Set.EqOn a b (Set.range I ∪ Set.range J) →
      Set.EqOn (Lab.exchangeOne I J a) (Lab.exchangeOne I J b) (Set.range I ∪ Set.range J) := by
  intro a b h i hi
  have hI (b' : Bool) : a (I b') = b (I b') := h (Set.mem_union_left _ ⟨b', rfl⟩)
  have hJ (b' : Bool) : a (J b') = b (J b') := h (Set.mem_union_right _ ⟨b', rfl⟩)
  have hg : (Lab.code I a ∧ Lab.code J a) ↔ (Lab.code I b ∧ Lab.code J b) := by
    simp only [Lab.code, hI, hJ]
  unfold Lab.exchangeOne
  rw [if_congr hg rfl rfl]
  by_cases hg' : Lab.code I b ∧ Lab.code J b
  · rw [ite_eq_left hg', ite_eq_left hg']
    simp only [Lab.exchangeBit, hI, hJ, h hi]
  · rw [ite_eq_right hg', ite_eq_right hg', h hi]

private theorem labExchange_on_rails {I J : Lab.OnePair ι}
    (hI : Function.Injective I) (hJ : Function.Injective J)
    (hIJ : Disjoint (Set.range I) (Set.range J)) {a : ι → ℕ}
    (h : Lab.code I a ∧ Lab.code J a) (b : Bool) :
    Lab.exchangeOne I J a (I b) = a (J b) ∧ Lab.exchangeOne I J a (J b) = a (I b) := by
  have hI' : I false ≠ I true := fun h => Bool.false_ne_true (hI h)
  have hJ' : J false ≠ J true := fun h => Bool.false_ne_true (hJ h)
  have hSep (b b' : Bool) : I b ≠ J b' :=
    fun he => Set.disjoint_left.mp hIJ ⟨b, rfl⟩ ⟨b', he.symm⟩
  cases b <;> simp [Lab.exchangeOne, Lab.exchangeBit, h, hI', hJ',
    Ne.symm hI', Ne.symm hJ', hSep, fun b b' => Ne.symm (hSep b b')]

private theorem labExchange_involutive {I J : Lab.OnePair ι}
    (hI : Function.Injective I) (hJ : Function.Injective J)
    (hIJ : Disjoint (Set.range I) (Set.range J)) : Function.Involutive (Lab.exchangeOne I J) := by
  intro a
  by_cases h : Lab.code I a ∧ Lab.code J a
  · have ha := labExchange_on_rails hI hJ hIJ h
    have h' : Lab.code I (Lab.exchangeOne I J a) ∧ Lab.code J (Lab.exchangeOne I J a) := by
      simp only [Lab.code, (ha false).1, (ha true).1, (ha false).2, (ha true).2]
      exact ⟨h.2,h.1⟩
    have hb := labExchange_on_rails hI hJ hIJ h'
    funext i
    by_cases hi : i ∈ Set.range I ∪ Set.range J
    · rcases hi with ⟨b,rfl⟩ | ⟨b,rfl⟩
      · exact (hb b).1.trans (ha b).2
      · exact (hb b).2.trans (ha b).1
    · rw [labExchange_spectator I J _ hi, labExchange_spectator I J _ hi]
  · have he : Lab.exchangeOne I J a = a := ite_eq_right h
    rw [he, he]

/-- The two frozen optical transfers form an involution. -/
theorem labTransfer_involution {c : Constants} {x : Realized c} {w : Field x}
    [Fintype ι] {A : OscFrame w ι} (D : Lab.Ordinary A) (I J : Lab.Rails ι)
    (hI : Lab.live I) (hJ : Lab.live J) (hSep : Disjoint (Set.range (Function.uncurry I)) (Set.range (Function.uncurry J))) :
    ∃ U : Unitary x.H x.H, Function.Involutive U ∧ Canonical.Timing.does D U (.transfer I J) := by
  have hIaddr {b b' i j : Bool} (h : I b i = I b' j) : (b,i) = (b',j) :=
    hI (show Function.uncurry I (b,i) = Function.uncurry I (b',j) from h)
  have hJaddr {b b' i j : Bool} (h : J b i = J b' j) : (b,i) = (b',j) :=
    hJ (show Function.uncurry J (b,i) = Function.uncurry J (b',j) from h)
  have hI' (b : Bool) : Function.Injective (I b) :=
    fun _ _ h => congrArg Prod.snd (hIaddr h)
  have hJ' (b : Bool) : Function.Injective (J b) :=
    fun _ _ h => congrArg Prod.snd (hJaddr h)
  have hSep' (b : Bool) : Disjoint (Set.range (I b)) (Set.range (J b)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i,hi⟩ ⟨j,hj⟩
    exact Set.disjoint_left.mp hSep ⟨(b,i),hi⟩ ⟨(b,j),hj⟩
  have hApart : Disjoint (Set.range (I false) ∪ Set.range (J false))
      (Set.range (I true) ∪ Set.range (J true)) := by
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    rcases h₁ with ⟨i,hi⟩ | ⟨i,hi⟩ <;> rcases h₂ with ⟨j,hj⟩ | ⟨j,hj⟩
    · exact Bool.false_ne_true (congrArg Prod.fst (hIaddr (hi.trans hj.symm)))
    · exact Set.disjoint_left.mp hSep ⟨(false,i),hi⟩ ⟨(true,j),hj⟩
    · exact Set.disjoint_left.mp hSep ⟨(true,j),hj⟩ ⟨(false,i),hi⟩
    · exact Bool.false_ne_true (congrArg Prod.fst (hJaddr (hi.trans hj.symm)))
  let F := Lab.exchangeOne (I false) (J false)
  let G := Lab.exchangeOne (I true) (J true)
  have hF := labExchange_involutive (hI' false) (hJ' false) (hSep' false)
  have hG := labExchange_involutive (hI' true) (hJ' true) (hSep' true)
  have hFG : Function.Commute F G := localGates_commute hApart
    (fun a _ => labExchange_spectator _ _ a) (fun a _ => labExchange_spectator _ _ a)
    (labExchange_local _ _) (labExchange_local _ _)
  obtain ⟨U,hU,hAct⟩ := labOccupation_involution D.toColumns (commuting_involutions_comp hF hG hFG)
  exact ⟨U, hU, hAct⟩

/-- Transfer the two encoded qubits along distinct physical rails. The
occupation guards, action on all other columns, and fixed-space zero of
the generator are those of the frozen transfer. -/
theorem labTransfer_logGate {c : Constants} {x : Realized c} {w : Field x}
    [Fintype ι] {A : OscFrame w ι} (D : Lab.Ordinary A) (I J : Lab.Rails ι)
    (hI : Lab.live I) (hJ : Lab.live J) (hSep : Disjoint (Set.range (Function.uncurry I)) (Set.range (Function.uncurry J))) :
    ∃ K : Op x.H, Canonical.Timing.logGate D (.transfer I J) K := by
  obtain ⟨U, hU, hAct⟩ := labTransfer_involution D I J hI hJ hSep
  exact ⟨_, labLog_of_involution D _ U hU hAct⟩

end GateLocality

end QG.Scalar.Laboratory
