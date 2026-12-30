import QG.Scalar.BlackHoles.Records.Memory.PhysicalPeakEntropy
import QG.Scalar.BlackHoles.Records.Histories.Comparison

/-! The zero-offset coherent comparison and the actual measured record. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

section Paths

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable (t : Schedule F d R s₀)

/-- A path of nonzero probability has enough initial mass for every prefix. -/
theorem central_path_prefix_budget (π : Path t) (hπ : probability t π ≠ 0)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    (∑ u : t.Port, if u.val < m then (π u).val * t.freq u else 0) ≤ s₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    let u : t.Port := ⟨m, hm⟩
    have hc : contactLaw t u (prior t π u.val) (π u).val ≠ 0 := by
      intro h
      exact hπ (Finset.prod_eq_zero (Finset.mem_univ u) h)
    have hu := contactLaw_support t u hc
    have hprev := ih (Nat.le_of_succ_le hm)
    have hsum : (∑ j : t.Port, if j.val < m + 1 then (π j).val * t.freq j else 0) =
        (∑ j : t.Port, if j.val < m then (π j).val * t.freq j else 0) +
          (π u).val * t.freq u := by
      rw [← show (∑ j : t.Port, if j = u then (π j).val * t.freq j else 0) =
          (π u).val * t.freq u by simp, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = u
      · subst j
        simp [u]
      · have hne : j.val ≠ m := fun h => hj (Fin.ext h)
        by_cases hlt : j.val < m
        · simp [hj, hlt, Nat.lt_succ_of_lt hlt]
        · simp [hj, hlt, show ¬ j.val < m + 1 by omega]
    rw [hsum]
    change (π u).val * t.freq u ≤ s₀ - ∑ j : t.Port,
      if j.val < m then (π j).val * t.freq j else 0 at hu
    omega

/-- Nonzero complete paths use at most the initial number of unweighted quanta. -/
theorem central_path_occupation_budget (π : Path t) (hπ : probability t π ≠ 0) :
    (∑ u : t.Port, (π u).val) ≤ s₀ := by
  have hb := central_path_prefix_budget t π hπ (m := t.slots * t.rounds) le_rfl
  simp only [Fin.isLt, ite_true] at hb
  refine (Finset.sum_le_sum fun u _ => ?_).trans hb
  have hu : t.index u ∈ (Set.univ : Set (Fin t.slots)) := Set.mem_univ _
  have hf : 1 ≤ t.freq u := (t.whole.mapsTo hu).2.1
  exact Nat.le_mul_of_pos_right _ hf

/-- The body pairing includes its remaining-level label. -/
def centralLevelPair (d : Mesh) (R : ℝ) (s e : ℕ) (v w : ℕ → ℂ) : ℂ :=
  if s = e then levelPair d R s v w else 0

private theorem central_step_overflow (u : t.Port) (z : Draw t) {s : ℕ} (hs : s ≤ s₀)
    (k : ℕ) (hk : s < k * t.freq u) (v : ℕ → ℂ) :
    stepVector t u z s k v = 0 := by
  funext b
  unfold stepVector
  apply Finset.sum_eq_zero
  intro a _
  by_cases hb : b < D d R s
  · have hz : contact t u s b 0 k = 0 := by
      by_contra hn
      exact hk.not_ge (vacuumColumn_support t u hs hb hn).1
    simp [hb, hz]
  · simp [hb]

/-- Summing one shared future letter preserves the residual-level pairing
even across distinct incoming levels. -/
theorem central_crossStep_isometry (hR : 0 < R) (u : t.Port) (z : Draw t)
    {s e : ℕ} (hs : s ≤ s₀) (he : e ≤ s₀) (v w : ℕ → ℂ) :
    (∑ k : Fin (s₀ + 1), centralLevelPair d R (s - k.val * t.freq u)
      (e - k.val * t.freq u) (stepVector t u z s k.val v) (stepVector t u z e k.val w)) =
        centralLevelPair d R s e v w := by
  by_cases hse : s = e
  · subst e
    simpa only [centralLevelPair, ite_true] using stepVector_isometry t u z hR hs v w
  · rw [centralLevelPair, ite_eq_right hse]
    apply Finset.sum_eq_zero
    intro k _
    unfold centralLevelPair
    split_ifs with hk
    · have hh : s < (k.val * t.freq u) ∨ e < (k.val * t.freq u) := by omega
      rcases hh with hh | hh
      · rw [central_step_overflow t u z hs _ hh]
        simp [levelPair]
      · rw [central_step_overflow t u z he _ hh]
        simp [levelPair]
    · rfl

/-- Join the requested prefix to a common continuation. -/
def centralSplice (m : ℕ) (π σ : Path t) : Path t :=
  fun u => if u.val < m then π u else σ u

/-- Summing the residual pairing over a shared suffix gives the exact pairing
of the specified prefixes, with multiplicity from the unused path digits. -/
theorem central_suffix_pair_sum (hR : 0 < R) (z : Draw t) {m n : ℕ}
    (hmn : m ≤ n) (hn : n ≤ t.slots * t.rounds) (π σ : Path t) (v w : ℕ → ℂ) :
    (∑ τ : Path t,
      centralLevelPair d R (prior t (centralSplice t m π τ) n) (prior t (centralSplice t m σ τ) n)
        (pathVector t z (centralSplice t m π τ) n v)
        (pathVector t z (centralSplice t m σ τ) n w)) =
      (s₀ + 1 : ℂ) ^ (t.slots * t.rounds - (n - m)) *
        centralLevelPair d R (prior t π m) (prior t σ m)
          (pathVector t z π m v) (pathVector t z σ m w) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    have hp (π τ : Path t) : ∀ u : t.Port, u.val < m → centralSplice t m π τ u = π u :=
      fun u hu => ite_eq_left hu
    have hpre (π τ : Path t) : prior t (centralSplice t m π τ) m = prior t π m :=
      prior_eq_of_prefix_agrees t (hp π τ)
    have hvec (a τ : Path t) (v : ℕ → ℂ) :
        pathVector t z (centralSplice t m a τ) m v = pathVector t z a m v :=
      pathVector_congr t v hn (fun _ _ => rfl) (hp a τ)
    simp only [hpre, hvec, Finset.sum_const, Finset.card_univ,
      Nat.sub_self, Nat.sub_zero, nsmul_eq_mul]
    congr 1
    simp [Driven.Path, Schedule.Port]
  | succ n hmn ih =>
    let u : t.Port := ⟨n, hn⟩
    let f (j : ℕ) (τ : Path t) :=
      centralLevelPair d R (prior t (centralSplice t m π τ) j) (prior t (centralSplice t m σ τ) j)
        (pathVector t z (centralSplice t m π τ) j v)
        (pathVector t z (centralSplice t m σ τ) j w)
    let shift (k : Fin (s₀ + 1)) : Path t ≃ Path t := Equiv.addRight (Pi.single u k)
    have hshift (a τ : Path t) (k : Fin (s₀ + 1)) (j : t.Port) (hj : j.val < n) :
        centralSplice t m a (shift k τ) j = centralSplice t m a τ j := by
      have hne : j ≠ u := ne_of_lt (show j < u from hj)
      simp [centralSplice, shift, Pi.add_apply, Pi.single_eq_of_ne hne]
    have hstep : (s₀ + 1 : ℂ) * (∑ τ, f (n + 1) τ) = ∑ τ, f n τ := by
      calc
        _ = ∑ _ : Fin (s₀ + 1), ∑ τ, f (n + 1) τ := by simp
        _ = ∑ k, ∑ τ, f (n + 1) (shift k τ) :=
          Finset.sum_congr rfl fun k _ => ((shift k).sum_comp _).symm
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro τ _
          have hp (a : Path t) (k : Fin (s₀ + 1)) :
              prior t (centralSplice t m a (shift k τ)) n = prior t (centralSplice t m a τ) n :=
            prior_eq_of_prefix_agrees t (hshift a τ k)
          have hu (a : Path t) (k : Fin (s₀ + 1)) :
              centralSplice t m a (shift k τ) u = τ u + k := by
            simp [centralSplice, show ¬ u.val < m from Nat.not_lt.mpr hmn,
              shift, Pi.add_apply, Pi.single_eq_same]
          have hstep' (k : Fin (s₀ + 1)) :
              f (n + 1) (shift k τ) =
                centralLevelPair d R (prior t (centralSplice t m π τ) n - (τ u + k).val * t.freq u)
                  (prior t (centralSplice t m σ τ) n - (τ u + k).val * t.freq u)
                  (stepVector t u z (prior t (centralSplice t m π τ) n) (τ u + k).val
                    (pathVector t z (centralSplice t m π τ) n v))
                  (stepVector t u z (prior t (centralSplice t m σ τ) n) (τ u + k).val
                    (pathVector t z (centralSplice t m σ τ) n w)) := by
            change centralLevelPair d R (prior t (centralSplice t m π (shift k τ)) (u.val + 1))
              (prior t (centralSplice t m σ (shift k τ)) (u.val + 1))
              (pathVector t z (centralSplice t m π (shift k τ)) (u.val + 1) v)
              (pathVector t z (centralSplice t m σ (shift k τ)) (u.val + 1) w) = _
            simp only [prior_succ, pathVector_succ, hu]
            simp only [show u.val = n from rfl, hp,
              pathVector_congr t v (Nat.le_of_succ_le hn) (fun _ _ => rfl) (hshift π τ k),
              pathVector_congr t w (Nat.le_of_succ_le hn) (fun _ _ => rfl) (hshift σ τ k)]
          let pairing (k : Fin (s₀ + 1)) :=
            centralLevelPair d R (prior t (centralSplice t m π τ) n - k.val * t.freq u)
              (prior t (centralSplice t m σ τ) n - k.val * t.freq u)
              (stepVector t u z (prior t (centralSplice t m π τ) n) k.val
                (pathVector t z (centralSplice t m π τ) n v))
              (stepVector t u z (prior t (centralSplice t m σ τ) n) k.val
                (pathVector t z (centralSplice t m σ τ) n w))
          calc
            _ = ∑ k, pairing (τ u + k) := Finset.sum_congr rfl fun k _ => hstep' k
            _ = ∑ k, pairing k := Equiv.sum_comp (Equiv.addLeft (τ u)) pairing
            _ = _ := central_crossStep_isometry t hR u z (Nat.sub_le _ _) (Nat.sub_le _ _) _ _
    apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero s₀ : (s₀ + 1 : ℂ) ≠ 0)
    change (s₀ + 1 : ℂ) * (∑ τ, f (n + 1) τ) = _
    rw [hstep, ih (Nat.le_of_succ_le hn), ← mul_assoc, mul_comm (s₀ + 1 : ℂ), ← pow_succ,
      show t.slots * t.rounds - (n + 1 - m) + 1 = t.slots * t.rounds - (n - m) by omega]

/-- The finite alphabet of future letters at the selected depth. -/
abbrev CentralTail (m : ℕ) := {u : t.Port // m ≤ u.val} → Fin (s₀ + 1)

/-- Attach a tail to a representative of a prefix. -/
def centralTailPath (m : ℕ) (π : Path t) (a : CentralTail t m) : Path t :=
  fun u => if h : m ≤ u.val then a ⟨u, h⟩ else π u

/-- A complete path consists of a unique fixed-suffix representative and
an independent variable tail. -/
def centralHistoryCoordinates (m : ℕ) (τ : Path t) :
    Path t ≃ (↥(fixedSuffixHistories t m τ) × CentralTail t m) where
  toFun π := (⟨centralSplice t m π τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu =>
    ite_eq_right (Nat.not_lt.mpr hu)⟩⟩, fun u => π u.val)
  invFun a := centralTailPath t m a.1.val a.2
  left_inv π := by
    funext u
    by_cases hu : m ≤ u.val
    · simp [centralTailPath, hu]
    · simp [centralTailPath, centralSplice, hu, Nat.lt_of_not_ge hu]
  right_inv a := by
    apply Prod.ext
    · apply Subtype.ext
      funext u
      by_cases hu : m ≤ u.val
      · simpa [centralSplice, Nat.not_lt.mpr hu] using
          ((Finset.mem_filter.mp a.1.property).2 u hu).symm
      · simp [centralTailPath, centralSplice, hu, Nat.lt_of_not_ge hu]
    · funext u
      simp [centralTailPath, u.property]

/-- The number of full paths representing one tail is the full prefix
alphabet size. -/
theorem central_prefix_count {m : ℕ} (hm : m ≤ t.slots * t.rounds) (τ : Path t) :
    (fixedSuffixHistories t m τ).card = (s₀ + 1) ^ m := by
  let cut := Equiv.piEquivPiSubtypeProd (fun j : t.Port => m ≤ j.val) (fun _ => Fin (s₀ + 1))
  let E : ↥(fixedSuffixHistories t m τ) ≃ ({j : t.Port // ¬ m ≤ j.val} → Fin (s₀ + 1)) :=
    { toFun := fun a => (cut a.val).2
      invFun := fun a => ⟨cut.symm ((cut τ).1, a), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by intro j hj; simp [cut, hj]⟩⟩
      left_inv := fun a => by
        apply Subtype.ext
        apply cut.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext (funext fun j => ((Finset.mem_filter.mp a.property).2 j.val j.property).symm) rfl
      right_inv := fun a => by simp }
  let J : {j : t.Port // ¬ m ≤ j.val} ≃ Fin m :=
    { toFun := fun j => ⟨j.val.val, Nat.lt_of_not_ge j.property⟩
      invFun := fun j => ⟨⟨j.val, j.isLt.trans_le hm⟩, Nat.not_le.mpr j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr E, Fintype.card_fun, Fintype.card_congr J]
  simp

/-- A future trace sums each independent tail once and returns exactly the
pairing of the two selected prefixes. -/
theorem central_tail_pairing (hR : 0 < R) (z : Draw t) {m : ℕ}
    (hm : m ≤ t.slots * t.rounds) (π σ : Path t) (v w : ℕ → ℂ) :
    let n := t.slots * t.rounds
    (∑ a : CentralTail t m,
      centralLevelPair d R (prior t (centralTailPath t m π a) n)
        (prior t (centralTailPath t m σ a) n)
        (pathVector t z (centralTailPath t m π a) n v)
        (pathVector t z (centralTailPath t m σ a) n w)) =
      centralLevelPair d R (prior t π m) (prior t σ m)
        (pathVector t z π m v) (pathVector t z σ m w) := by
  intro n
  let E := centralHistoryCoordinates t m π
  let f (a : CentralTail t m) :=
    centralLevelPair d R (prior t (centralTailPath t m π a) n)
      (prior t (centralTailPath t m σ a) n)
      (pathVector t z (centralTailPath t m π a) n v)
      (pathVector t z (centralTailPath t m σ a) n w)
  have hpath (τ : Path t) (b : Path t) :
      centralSplice t m b τ = centralTailPath t m b (E τ).2 := by
    funext j
    by_cases hj : m ≤ j.val
    · simp [E, centralHistoryCoordinates, centralTailPath, centralSplice, hj, Nat.not_lt.mpr hj]
    · simp [centralTailPath, centralSplice, hj, Nat.lt_of_not_ge hj]
  have hs := central_suffix_pair_sum t hR z hm le_rfl π σ v w
  simp_rw [hpath] at hs
  change (∑ τ, f (E τ).2) = _ at hs
  rw [← E.symm.sum_comp (fun τ => f (E τ).2), Fintype.sum_prod_type] at hs
  simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, central_prefix_count t hm, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one] at hs
  have he : t.slots * t.rounds - (t.slots * t.rounds - m) = m := by omega
  rw [he] at hs
  have hz : (s₀ + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s₀
  exact mul_left_cancel₀ (pow_ne_zero m hz) hs

end Paths

section Guides

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

private def centralDigitEquiv (D₀ : Receiver t L P) :
    OldIndex D₀ ⊕ (t.Port × Canonical.GuideOffset.Mode R) ≃ Fin P.n :=
  Equiv.ofBijective (Sum.elim Subtype.val (Function.uncurry D₀.fresh)) (by
    constructor
    · intro a b hab
      rcases a with a | a <;> rcases b with b | b
      · exact congrArg Sum.inl (Subtype.ext hab)
      · exact (fresh_not_old D₀ b.1 b.2 ((show a.val = D₀.fresh b.1 b.2 from hab) ▸ a.property)).elim
      · exact (fresh_not_old D₀ a.1 a.2 ((show b.val = D₀.fresh a.1 a.2 from hab.symm) ▸ b.property)).elim
      · exact congrArg Sum.inr (D₀.distinct hab)
    · intro j
      by_cases hj : j ∈ D₀.old
      · exact ⟨Sum.inl ⟨j, hj⟩, rfl⟩
      · have he : j ∈ Set.range (Function.uncurry D₀.fresh) := by
          by_contra hn
          exact hj ((Set.ext_iff.mp D₀.split j).mpr hn)
        obtain ⟨a, ha⟩ := he
        exact ⟨Sum.inr a, ha⟩)

/-- All digits of a zero-offset guide string count the old occupations plus
the occupations of its exact fresh path. -/
theorem central_guideString_occupation (D₀ : Receiver t L P) (π : Path t) (a : OldString D₀) :
    (∑ j : Fin P.n, (guideString D₀ π a j).val) =
      oldNumber D₀ a + ∑ u : t.Port, (π u).val := by
  rw [← (centralDigitEquiv D₀).sum_comp (fun j => (guideString D₀ π a j).val),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · exact Finset.sum_congr rfl fun j _ =>
      congrArg Fin.val (congrFun (oldPart_guideString D₀ π a) j)
  · exact Finset.sum_congr rfl fun u _ => letter_units D₀ (guideString_letter D₀ π a) u

/-- The measured suffix agrees precisely when the future path letters agree.
All old digits are already in the cut. -/
theorem central_guideString_suffix (D₀ : Receiver t L P) (hR : 0 < R)
    {y : ℝ} (hy : 120 ≤ y) (π σ : Path t) (a b : OldString D₀) :
    identical P (P.through y)ᶜ (guideString D₀ π a) (guideString D₀ σ b) ↔
      ∀ u : t.Port, measuredPrefixLength L y ≤ u.val → π u = σ u := by
  constructor
  · intro he u hu
    let k : Canonical.GuideOffset.Mode R := 0
    have hn : D₀.fresh u k ∉ P.through y := by
      intro hj
      rcases (measuredCut_mem_iff D₀ hR hy _).mp hj with ho | ⟨v, hv, l, hl⟩
      · exact fresh_not_old D₀ u k ho
      · have huv : (v, l) = (u, k) := D₀.distinct hl
        exact (not_lt_of_ge hu) (by simpa only [show v = u from congrArg Prod.fst huv] using hv)
    have h := congrArg Fin.val (he (D₀.fresh u k) (Finset.mem_compl.mpr hn))
    rw [guideString_letter D₀ π a u k, guideString_letter D₀ σ b u k] at h
    exact Fin.ext (by simpa [k] using h)
  · intro he j hj
    have hn := Finset.mem_compl.mp hj
    have ho : j ∉ D₀.old := fun ho => hn ((measuredCut_mem_iff D₀ hR hy _).mpr (.inl ho))
    have hf : j ∈ Set.range (Function.uncurry D₀.fresh) := by
      by_contra hn'
      exact ho ((Set.ext_iff.mp D₀.split j).mpr hn')
    obtain ⟨⟨u, k⟩, rfl⟩ := hf
    have hu : measuredPrefixLength L y ≤ u.val := le_of_not_gt fun h =>
      hn ((measuredCut_mem_iff D₀ hR hy _).mpr (.inr ⟨u, h, k, rfl⟩))
    apply Fin.ext
    change (guideString D₀ π a (D₀.fresh u k)).val = (guideString D₀ σ b (D₀.fresh u k)).val
    rw [guideString_letter D₀ π a u k, guideString_letter D₀ σ b u k, he u hu]

private theorem central_cutNumber_le (S : P.Part) (b : P.String) :
    cutNumber S (cut S b) ≤ ∑ j : Fin P.n, (b j).val := by
  change (∑ j : ↥S, (b j.val).val) ≤ _
  rw [Finset.sum_coe_sort S (fun j => (b j).val)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)

end Guides

section TransposedGram

variable {ι : Type} [Fintype ι]

private theorem centralPSD_read_mu (G : Matrix ι ι ℂ) (hG : G.PosSemidef)
    (hw : 0 < G.trace.re) (a b : ι) :
    (normalizedPSDState G hG hw).read (mu a b) = (G.trace.re : ℂ)⁻¹ * G b a := by
  rw [mu, ← densityOperator_entry]
  let e := EuclideanSpace.basisFun ι ℂ
  change ⟪e b, (densityOperator (normalizedPSDState G hG hw)).toLinearMap (e a)⟫_ℂ = _
  rw [normalizedPSDState_densityOperator]
  change ⟪e b, Matrix.toLin e.toBasis e.toBasis (((G.trace.re : ℂ)⁻¹) • G) (e a)⟫_ℂ = _
  rw [← e.repr_apply_apply, ← e.coe_toBasis_repr_apply]
  change e.toBasis.repr (Matrix.toLin e.toBasis e.toBasis
    (((G.trace.re : ℂ)⁻¹) • G) (e.toBasis a)) b = _
  rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]
  rfl

theorem centralPSD_entropy_eigenvalues (G : Matrix ι ι ℂ) (hG : G.PosSemidef)
    (hw : 0 < G.trace.re) :
    entropy (normalizedPSDState G hG hw) =
      ∑ i, entropyWeight (hG.isHermitian.eigenvalues i / G.trace.re) := by
  let b := hG.isHermitian.eigenvectorBasis
  let p (i : ι) := hG.isHermitian.eigenvalues i / G.trace.re
  have hp (i : ι) : 0 ≤ p i := div_nonneg (hG.eigenvalues_nonneg i) hw.le
  have ht : (∑ i, p i) = 1 := by
    have he := congrArg Complex.re hG.isHermitian.trace_eq_sum_eigenvalues
    change G.trace.re = (∑ i, (hG.isHermitian.eigenvalues i : ℂ)).re at he
    rw [← Complex.ofReal_sum, Complex.ofReal_re] at he
    show (∑ i, hG.isHermitian.eigenvalues i / G.trace.re) = 1
    rw [← Finset.sum_div, ← he, div_self hw.ne']
  let pureBasis (i : ι) : State (Register ι) := Density.pure (b i) (b.norm_eq_one i)
  obtain ⟨σ, hσ', _, _⟩ := finite_mixture Finset.univ pureBasis p (fun i _ => hp i) ht
  have hσ (T : Op (Register ι)) : σ.read T = ∑ i, (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ := by
    rw [hσ']
    exact Finset.sum_congr rfl fun i _ => by
      change _ * (Density.pure (b i) (b.norm_eq_one i)).read T = _
      rw [pureRead (H := Register ι) (b i) (b.norm_eq_one i) T]
  let ρ := normalizedPSDState G hG hw
  have hoperator' : (densityOperator ρ).toLinearMap = (densityOperator σ).toLinearMap := by
    apply b.toBasis.ext
    intro i
    change (densityOperator ρ).toLinearMap (b i) = densityOperator σ (b i)
    rw [normalizedPSDState_densityOperator, densityOperator_apply_of_spectral_read σ b p hσ i]
    have hei : G.toEuclideanLin (b i) = (hG.isHermitian.eigenvalues i : ℂ) • b i := by
      apply WithLp.ofLp_injective 2
      change G *ᵥ ⇑(b i) = (hG.isHermitian.eigenvalues i : ℂ) • ⇑(b i)
      ext j
      have hij := congrFun (hG.isHermitian.mulVec_eigenvectorBasis i) j
      simpa only [b, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using hij
    rw [map_smul, LinearMap.smul_apply, hei, smul_smul]
    apply congrArg (fun c : ℂ => c • b i)
    simp only [p, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    exact mul_comm _ _
  have hoperator : densityOperator ρ = densityOperator σ :=
    ContinuousLinearMap.ext fun x => LinearMap.congr_fun hoperator' x
  have hread (T : Op (Register ι)) : ρ.read T = σ.read T := by
    change readFunctional ρ T = readFunctional σ T
    rw [expand_mu T]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      change _ * ρ.read (mu a b) = _ * σ.read (mu a b)
      rw [mu, ← densityOperator_entry, hoperator, densityOperator_entry]
  let e := Fintype.equivFin ι
  have he := entropy_spectral ρ (b.reindex e) (p ∘ e.symm)
    (fun i => hp (e.symm i)) ((e.symm.sum_comp p).trans ht) (by
      intro T
      refine ((hread T).trans (hσ T)).trans ?_
      simpa only [Function.comp_apply, OrthonormalBasis.reindex_apply] using
        (e.symm.sum_comp (fun i => (p i : ℂ) * ⟪b i, T (b i)⟫_ℂ)).symm)
  change EntropyRead ρ (∑ j, (entropyWeight ∘ p) (e.symm j)) at he
  rw [e.symm.sum_comp (entropyWeight ∘ p)] at he
  exact entropyRead_unique (finiteEntropy ρ) he

/-- The matrix-unit convention gives the transpose of the Gram as the
density matrix. Transposition preserves its entropy. -/
theorem centralPSD_entropy_transpose (G : Matrix ι ι ℂ) (hG : G.PosSemidef)
    (hw : 0 < G.trace.re) :
    entropy (normalizedPSDState Gᵀ (Matrix.posSemidef_transpose_iff.mpr hG)
      (by simpa only [Matrix.trace_transpose] using hw)) = entropy (normalizedPSDState G hG hw) := by
  rw [centralPSD_entropy_eigenvalues, centralPSD_entropy_eigenvalues, Matrix.trace_transpose]
  have he := (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff
    (Matrix.posSemidef_transpose_iff.mpr hG).isHermitian hG.isHermitian).mpr (Matrix.charpoly_transpose G)
  simp only [he]

private theorem centralPSD_read_sum (G : Matrix ι ι ℂ) (hG : G.PosSemidef)
    (hw : 0 < G.trace.re) (htrace : G.trace.re = 1) (T : Op (Register ι)) :
    (normalizedPSDState Gᵀ (Matrix.posSemidef_transpose_iff.mpr hG)
      (by simpa only [Matrix.trace_transpose] using hw)).read T =
      ∑ a, ∑ b, G a b * ⟪ket a, T (ket b)⟫_ℂ := by
  let ρ := normalizedPSDState Gᵀ (Matrix.posSemidef_transpose_iff.mpr hG)
    (by simpa only [Matrix.trace_transpose] using hw)
  change readFunctional ρ T = _
  conv_lhs => rw [expand_mu T]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    change ⟪ket a, T (ket b)⟫_ℂ * ρ.read (mu a b) = _
    dsimp only [ρ]
    rw [centralPSD_read_mu, Matrix.trace_transpose, Matrix.transpose_apply,
      htrace, Complex.ofReal_one, inv_one, one_mul, mul_comm]

end TransposedGram

section Physical

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Central columns use the old input coefficients on literal tape strings. -/
theorem central_zero_guide_expand (V : Run Q r) (π : Path Q.timing) (l : Fin Q.load.old) :
    V.inverse.offsetGuide 0 π (ket l) =
      ∑ a : OldString Q.radiation,
        ⟪ket a, V.inverse.oldInput (ket l)⟫_ℂ • ket (guideString Q.radiation π a) := by
  rw [V.inverse.offsetColumns.1, guide_eq_guideFromOld, guideFromOld]
  change guideEmbed Q.radiation π (V.inverse.oldInput (ket l)) = _
  conv_lhs =>
    rw [← (EuclideanSpace.basisFun (OldString Q.radiation) ℂ).sum_repr'
      (V.inverse.oldInput (ket l))]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun a _ => by
    change _ • guideEmbed Q.radiation π (ket a) = _
    rw [guideEmbed_ket]
    rfl

/-- Coherence of two installed guide columns on a measured cut is selected
by equality of their future letters. This uses the installed layout. -/
theorem central_guideCut_entry (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    (T : Op (Register (CutString (Q.tape.through y))))
    (π σ : Path Q.timing) (l k : Fin Q.load.old) :
    ⟪V.inverse.offsetGuide 0 π (ket l),
      V.read.d.past y
        (isometry (V.occupiedRead.coords.layout (Q.tape.through y)).symm.toLinearIsometry T)
        (V.inverse.offsetGuide 0 σ (ket k))⟫_ℂ =
      if ∀ u : Q.timing.Port, measuredPrefixLength Q.route y ≤ u.val → π u = σ u then
        ∑ a : OldString Q.radiation, ∑ b : OldString Q.radiation,
          conj ⟪ket a, V.inverse.oldInput (ket l)⟫_ℂ *
            (⟪ket b, V.inverse.oldInput (ket k)⟫_ℂ *
              ⟪ket (cut (Q.tape.through y) (guideString Q.radiation π a)),
                T (ket (cut (Q.tape.through y) (guideString Q.radiation σ b)))⟫_ℂ)
      else 0 := by
  rw [central_zero_guide_expand, central_zero_guide_expand]
  conv_lhs => rw [sum_inner]
  simp only [map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right]
  change (∑ a : OldString Q.radiation, ∑ b : OldString Q.radiation, _ *
    (_ * ⟪ket (guideString Q.radiation π a), V.read.d.read (Q.tape.through y)
      (isometry (V.occupiedRead.coords.layout (Q.tape.through y)).symm.toLinearIsometry T)
      (ket (guideString Q.radiation σ b))⟫_ℂ)) = _
  simp_rw [V.occupiedRead.coords.action, central_guideString_suffix Q.radiation hR hy]
  split_ifs
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · simp

private theorem central_occupiedEffect_ket (V : Run Q r) (S : Q.tape.Part)
    (labels : Finset (CutString S)) (a : Q.tape.String) (ha : cut S a ∈ labels) :
    occupiedEffect V.occupiedRead.coords S labels (ket a) = ket a := by
  apply (EuclideanSpace.basisFun Q.tape.String ℂ).repr.injective
  ext b
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  change ⟪ket b, _⟫_ℂ = ⟪ket b, ket a⟫_ℂ
  rw [occupiedEffect, V.occupiedRead.coords.action, occupiedProjection_ket, ite_eq_left ha,
    ket_inner, ket_inner]
  have he : identical Q.tape Sᶜ b a ∧ cut S b = cut S a ↔ b = a := by
    constructor
    · rintro ⟨hs, hc⟩
      funext j
      by_cases hj : j ∈ S
      · exact congrFun hc ⟨j, hj⟩
      · exact hs j (Finset.mem_compl.mpr hj)
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
  rw [← he]
  split_ifs <;> simp_all

/-- Common support for the actual and central cuts. All installed failure
labels are charged once, including when they overlap the occupation set. -/
def centralCommonLabels (V : Run Q r) (S : Q.tape.Part) : Finset (CutString S) :=
  occupied S (V.oldReceipt.cap + Q.start) (V.occupiedRead.flags S)

theorem centralCommonLabels_actual (V : Run Q r) (S : Q.tape.Part) :
    V.occupiedLabels S ⊆ centralCommonLabels V S :=
  V.occupiedRead.budget S

theorem centralCommonLabels_rank (V : Run Q r) (S : Q.tape.Part) :
    (centralCommonLabels V S).card ≤
      (S.card + (V.oldReceipt.cap + Q.start)).choose (V.oldReceipt.cap + Q.start) +
        (V.occupiedRead.flags S).card :=
  occupied_card S _ _

/-- The old count cap needed for the comparison columns. It concerns the
ideal old input of the installed comparison. -/
def CentralOldSupport (V : Run Q r) : Prop :=
  ∀ (l : Fin Q.load.old) (a : OldString Q.radiation),
    V.oldReceipt.cap < oldNumber Q.radiation a →
      ⟪ket a, V.inverse.oldInput (ket l)⟫_ℂ = 0

theorem centralCommonLabels_support (V : Run Q r) (hR : 0 < R)
    (hold : CentralOldSupport V) (S : Q.tape.Part) (ρ : State Letters)
    {β : State Q.tape.H} (hβ : Reduced (V.inverse.read 0) ρ β) :
    β.read (occupiedEffect V.occupiedRead.coords S (centralCommonLabels V S)) = 1 := by
  let X := occupiedEffect V.occupiedRead.coords S (centralCommonLabels V S)
  have hfix (v : Letters.E) :
      V.inverse.divide.left.pull X (V.inverse.transfer 0 v) = V.inverse.transfer 0 v := by
    rw [V.inverse.coherent]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun l _ => ?_
    by_cases hπ : probability Q.timing π = 0
    · rw [loaded_amplitude_eq_zero Q.timing Q.load hR r π hπ v 0 j (Finset.mem_range.mp hj) l,
        zero_smul, zero_smul]
    · congr 1
      rw [V.inverse.divide.first]
      congr 1
      rw [central_zero_guide_expand, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul]
      by_cases ha : oldNumber Q.radiation a ≤ V.oldReceipt.cap
      · have hc : cut S (guideString Q.radiation π a) ∈ centralCommonLabels V S := by
          apply Finset.mem_union_left
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, (central_cutNumber_le S _).trans ?_⟩
          rw [central_guideString_occupation]
          exact Nat.add_le_add ha (central_path_occupation_budget Q.timing π hπ)
        rw [central_occupiedEffect_ket V S _ _ hc]
      · rw [hold l a (lt_of_not_ge ha), zero_smul, zero_smul]
  rw [show occupiedEffect V.occupiedRead.coords S (centralCommonLabels V S) = X from rfl,
    hβ, show V.inverse.read 0 X = 1 from ?_, readOne]
  apply ContinuousLinearMap.ext
  intro v
  change (V.inverse.transfer 0).toContinuousLinearMap.adjoint
    (V.inverse.divide.left.pull X (V.inverse.transfer 0 v)) = v
  rw [hfix, adjointIso]

/-- The central comparison followed by the installed dated cut and its
coordinate layout, with no approximation of its channel. -/
def centralCutChannel (V : Run Q r) (y : ℝ) :
    Channel Letters (Register (CutString (Q.tape.through y))) :=
  postChannel (process V.inverse.divide.left (V.inverse.transfer 0))
    (postChannel (V.read.d.split (Q.tape.through y)).left
      (inclusionChannel (V.occupiedRead.coords.layout (Q.tape.through y)).symm.toLinearIsometry))

theorem centralCutChannel_pull (V : Run Q r) (y : ℝ)
    (T : Op (Register (CutString (Q.tape.through y)))) :
    (centralCutChannel V y).pull T =
      V.inverse.read 0 (V.read.d.past y
        (isometry (V.occupiedRead.coords.layout (Q.tape.through y)).symm.toLinearIsometry T)) := by
  simp only [centralCutChannel, postChannel_pull, inclusion_pull]
  rfl

private theorem central_layout_cancel {H K : Hilbert} (U : Unitary H K) (T : Op K) :
    isometry U.symm.toLinearIsometry (isometry U.toLinearIsometry T) = T := by
  apply operatorDiag
  intro v
  change ⟪v, sandwich U.symm.toLinearIsometry.toContinuousLinearMap
    (sandwich U.toLinearIsometry.toContinuousLinearMap T) v⟫_ℂ = _
  rw [sandwichEntry, sandwichEntry]
  change ⟪U (U.symm v), T (U (U.symm v))⟫_ℂ = _
  rw [U.apply_symm_apply]

/-- The coordinate idle split with the left leg expressed on the installed
physical marginal carrier. -/
def centralIdleSplit (V : Run Q r) (y : ℝ) (I : Type) [Fintype I] :
    Split (V.read.d.H (Q.tape.through y)) (Register I)
      (joint (Register (CutString (Q.tape.through y))) I) := by
  let U := V.occupiedRead.coords.layout (Q.tape.through y)
  let D := idleSplit (CutString (Q.tape.through y)) I
  refine ⟨fun x z => D.pair (U.symm x) z, ?_, ?_,
    postChannel D.left (inclusionChannel U.toLinearIsometry), D.right, ?_, ?_⟩
  · intro x y z w
    rw [D.inner, U.symm.inner_map_map]
  · refine D.full.mono (Submodule.span_mono ?_)
    rintro v ⟨x, z, rfl⟩
    exact ⟨U x, z, by rw [U.symm_apply_apply]⟩
  · intro T x z
    rw [postChannel_pull, inclusion_pull, D.first]
    have he : isometry U.toLinearIsometry T (U.symm x) = U.symm (T x) := by
      change U.toLinearIsometry.toContinuousLinearMap.adjoint (T (U (U.symm x))) = _
      have ha : U.toLinearIsometry.toContinuousLinearMap.adjoint =
          U.symm.toLinearIsometry.toContinuousLinearMap := U.adjoint_eq_symm
      rw [ha, U.apply_symm_apply]
      rfl
    rw [he]
  · intro T x z
    exact D.second _ _ _

theorem centralIdleSplit_left (V : Run Q r) (y : ℝ) (I : Type) [Fintype I]
    (T : Op (V.read.d.H (Q.tape.through y))) :
    (centralIdleSplit V y I).left.pull T =
      (idleSplit (CutString (Q.tape.through y)) I).left.pull
        (isometry (V.occupiedRead.coords.layout (Q.tape.through y)).toLinearIsometry T) := by
  rw [centralIdleSplit, postChannel_pull, inclusion_pull]

theorem centralIdleSplit_right (V : Run Q r) (y : ℝ) (I : Type) [Fintype I] :
    (centralIdleSplit V y I).right = (idleSplit (CutString (Q.tape.through y)) I).right := rfl

/-- A single normalized finite-idle input is sent through the exact central
channel on every cut. The right marginal is shared by all of those cuts. -/
theorem centralIdle_witness (V : Run Q r) {I : Type} [Fintype I]
    (ρ : State Letters) (ω : State (joint Letters I))
    (hω : Reduced (idleSplit (Fin 3) I).left.pull ω ρ)
    (u : State (Register I)) (hu : Reduced (idleSplit (Fin 3) I).right.pull ω u)
    (β : State Q.tape.H) (hβ : Reduced (V.inverse.read 0) ρ β) (y : ℝ) :
    ∃ (q : State (joint (Register (CutString (Q.tape.through y))) I))
      (v : State (V.read.d.H (Q.tape.through y))),
      Applies (centralCutChannel V y) ω q ∧ Reduced (V.read.d.past y) β v ∧
        Reduced (centralIdleSplit V y I).left.pull q v ∧
        Reduced (centralIdleSplit V y I).right.pull q u := by
  obtain ⟨q, hq, hread⟩ := extendedState (centralCutChannel V y) ω
  obtain ⟨v, hv⟩ := channelState (V.read.d.split (Q.tape.through y)).left β
  refine ⟨q, v, hq, fun T => (hv T).symm, fun T => ?_, fun T => ?_⟩
  · let S := Q.tape.through y
    let U := V.occupiedRead.coords.layout S
    have hp := (productAction_idle (ι := I) (centralCutChannel V y)).2.2.2
      (isometry U.toLinearIsometry T) 1
    have htotal : (idleSplit (CutString S) I).right.pull 1 = 1 :=
      (idleSplit (CutString S) I).right.total
    rw [htotal, id_eq, (idleSplit (Fin 3) I).right.total, mul_one, mul_one] at hp
    rw [centralIdleSplit_left, hread, hp, ← hω, centralCutChannel_pull,
      central_layout_cancel, ← hβ]
    exact (hv T).symm
  · rw [centralIdleSplit_right, applies_idle_right _ hq, ← hu]

/-- A finite idle of dimension equal to the alphabet of logical inputs
suffices for all measured cuts. -/
theorem central_idle_entropy_bound (u : State (Register (Fin 3))) :
    entropy u ≤ Real.log 3 := by
  have he := entropy_le_log_rank (finiteEntropy u)
  simpa only [Register, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] using he

/-- The admitted body column, attached to one old input basis vector. -/
def centralInputColumn (Q : Plan M A i h d ε C δ) (v : Letters.E) (l : Fin Q.load.old) :
    ℕ → ℂ :=
  inputColumn fun j => Q.load.coeff v l j 0

/-- The old column in its actual measured tape coordinates, with the
specified fresh prefix digits. -/
def centralPrefixGuide (V : Run Q r) (y : ℝ) (π : Path Q.timing) (l : Fin Q.load.old) :
    (Register (CutString (Q.tape.through y))).E :=
  ∑ a : OldString Q.radiation, ⟪ket a, V.inverse.oldInput (ket l)⟫_ℂ •
    ket (cut (Q.tape.through y) (guideString Q.radiation π a))

private theorem central_guideCut_entry_folded (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    (T : Op (Register (CutString (Q.tape.through y)))) (π σ : Path Q.timing)
    (l k : Fin Q.load.old) :
    ⟪V.inverse.offsetGuide 0 π (ket l),
      V.read.d.past y
        (isometry (V.occupiedRead.coords.layout (Q.tape.through y)).symm.toLinearIsometry T)
        (V.inverse.offsetGuide 0 σ (ket k))⟫_ℂ =
      if ∀ u : Q.timing.Port, measuredPrefixLength Q.route y ≤ u.val → π u = σ u then
        ⟪centralPrefixGuide V y π l, T (centralPrefixGuide V y σ k)⟫_ℂ
      else 0 := by
  rw [central_guideCut_entry V hR hy T π σ l k]
  split_ifs
  · unfold centralPrefixGuide
    conv_rhs => rw [sum_inner]
    simp only [map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rfl

/-- The measured portion of an actual guide column depends only on its
prefix. -/
theorem centralPrefixGuide_congr (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    {π σ : Path Q.timing} (he : ∀ u : Q.timing.Port, u.val < measuredPrefixLength Q.route y → π u = σ u)
    (l : Fin Q.load.old) :
    centralPrefixGuide V y π l = centralPrefixGuide V y σ l := by
  unfold centralPrefixGuide
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  funext j
  rcases (measuredCut_mem_iff Q.radiation hR hy j.val).mp j.property with ho | ⟨u, hu, k, hk⟩
  · exact (congrFun (oldPart_guideString Q.radiation π a) ⟨j.val, ho⟩).trans
      (congrFun (oldPart_guideString Q.radiation σ a) ⟨j.val, ho⟩).symm
  · apply Fin.ext
    change (guideString Q.radiation π a j.val).val = (guideString Q.radiation σ a j.val).val
    rw [← hk, guideString_letter Q.radiation π a u k, guideString_letter Q.radiation σ a u k, he u hu]

private def centralCoherentBlock (V : Run Q r) (v : Letters.E) (π : Path Q.timing)
    (l : Fin Q.load.old) : V.inverse.Y.E :=
  ∑ j ∈ Finset.range (D d R (endLevel Q.timing π)),
    Q.load.amplitudes Q.timing r v l π j 0 • V.inverse.divide.pair
      (V.inverse.offsetGuide 0 π (ket l)) (V.inverse.env (endLevel Q.timing π) j)

private theorem central_transfer_blocks (V : Run Q r) (v : Letters.E) :
    V.inverse.transfer 0 v = ∑ π : Path Q.timing, ∑ l : Fin Q.load.old, centralCoherentBlock V v π l := by
  rw [V.inverse.coherent]
  exact Finset.sum_congr rfl fun π _ => Finset.sum_comm

private theorem central_coherentBlock_entry (V : Run Q r) (v w : Letters.E) (π σ : Path Q.timing)
    (l k : Fin Q.load.old) (T : Op Q.tape.H) :
    ⟪centralCoherentBlock V v π l, V.inverse.divide.left.pull T (centralCoherentBlock V w σ k)⟫_ℂ =
      centralLevelPair d R (endLevel Q.timing σ) (endLevel Q.timing π)
        (pathVector Q.timing r σ (Q.timing.slots * Q.timing.rounds) (centralInputColumn Q w k))
        (pathVector Q.timing r π (Q.timing.slots * Q.timing.rounds) (centralInputColumn Q v l)) *
          ⟪V.inverse.offsetGuide 0 π (ket l), T (V.inverse.offsetGuide 0 σ (ket k))⟫_ℂ := by
  let e := endLevel Q.timing π
  let s := endLevel Q.timing σ
  have he : e ≤ Q.start := Nat.sub_le _ _
  have hs : s ≤ Q.start := Nat.sub_le _ _
  unfold centralCoherentBlock
  conv_lhs => rw [sum_inner]
  simp only [map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right,
    V.inverse.divide.first, V.inverse.divide.inner]
  have hleft (j a : ℕ) (hj : j ∈ Finset.range (D d R e)) (ha : a ∈ Finset.range (D d R s)) :
      ⟪V.inverse.env e j, V.inverse.env s a⟫_ℂ = if (e, j) = (s, a) then 1 else 0 :=
    V.inverse.leftOver e he j (Finset.mem_range.mp hj) s hs a (Finset.mem_range.mp ha)
  rw [show (∑ j ∈ Finset.range (D d R e), _) = ∑ j ∈ Finset.range (D d R e),
      ∑ a ∈ Finset.range (D d R s), _ from rfl]
  by_cases hse : s = e
  · rw [centralLevelPair, ite_eq_left hse]
    change _ = (∑ a ∈ Finset.range (D d R s), _) * _
    rw [Finset.sum_mul]
    have hsum : Finset.range (D d R e) = Finset.range (D d R s) := by rw [hse]
    rw [hsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_eq_single j]
    · rw [hleft j j (hsum ▸ hj) hj, ite_eq_left (show (e, j) = (s, j) from Prod.ext hse.symm rfl), mul_one]
      unfold centralInputColumn
      simp only [← amplitudes_eq_pathVector Q.timing Q.load]
      ring
    · intro a ha hne
      rw [hleft j a (hsum ▸ hj) ha, ite_eq_right (fun h => hne (congrArg Prod.snd h).symm),
        mul_zero, mul_zero, mul_zero]
    · intro h
      exact (h hj).elim
  · rw [centralLevelPair, ite_eq_right hse, zero_mul]
    refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun a ha => ?_
    rw [hleft j a hj ha, ite_eq_right (fun h => hse (congrArg Prod.fst h).symm),
      mul_zero, mul_zero, mul_zero]

private theorem central_swapDoubleSum {P I : Type} [Fintype P] [Fintype I]
    (g : P → I → P → I → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, g a b c d := by
  calc
    _ = ∑ a : P × I, ∑ c : P × I, g a.1 a.2 c.1 c.2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ c : P × I, ∑ a : P × I, g a.1 a.2 c.1 c.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The exact zero-offset channel pairing after tracing the final body,
before summing the common future. -/
theorem centralCutChannel_full_pairing (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    (v w : Letters.E) (T : Op (Register (CutString (Q.tape.through y)))) :
    ⟪v, (centralCutChannel V y).pull T w⟫_ℂ =
      let n := Q.timing.slots * Q.timing.rounds
      let m := measuredPrefixLength Q.route y
      ∑ π : Path Q.timing, ∑ l : Fin Q.load.old, ∑ σ : Path Q.timing, ∑ k : Fin Q.load.old,
        centralLevelPair d R (endLevel Q.timing σ) (endLevel Q.timing π)
          (pathVector Q.timing r σ n (centralInputColumn Q w k))
          (pathVector Q.timing r π n (centralInputColumn Q v l)) *
          (if ∀ u : Q.timing.Port, m ≤ u.val → π u = σ u then
            ⟪centralPrefixGuide V y π l, T (centralPrefixGuide V y σ k)⟫_ℂ else 0) := by
  rw [centralCutChannel_pull]
  change ⟪v, sandwich (V.inverse.transfer 0).toContinuousLinearMap
    (V.inverse.divide.left.pull _) w⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪V.inverse.transfer 0 v, V.inverse.divide.left.pull _ (V.inverse.transfer 0 w)⟫_ℂ = _
  rw [central_transfer_blocks, central_transfer_blocks]
  simp only [sum_inner, map_sum, inner_sum]
  simp_rw [central_coherentBlock_entry, central_guideCut_entry_folded V hR hy]
  exact central_swapDoubleSum _

/-- Vector coordinates of a finite idle purification. -/
def centralIdleVector {I : Type} [Fintype I] (v : I → Letters.E) : Idle Letters I :=
  ∑ i, idleAxis Letters i (v i)

theorem centralIdleVector_apply {I : Type} [Fintype I] (v : I → Letters.E) (i : I) :
    centralIdleVector v i = v i := by
  unfold centralIdleVector
  rw [← idleAxisAdjoint (H := Letters)]
  rw [map_sum]
  have h (j : I) : (idleAxis Letters i).adjoint (idleAxis Letters j (v j)) =
      if i = j then v j else 0 := by
    rw [idleAxisAdjoint]
    change (lp.single (E := fun _ : I => Letters.E) 2 j (v j)) i = _
    rw [lp.single_apply, Pi.single_apply]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem centralIdleVector_read {I : Type} [Fintype I] (v : I → Letters.E)
    (T : Op Letters) :
    ev (centralIdleVector v) ((idleSplit (Fin 3) I).left.pull T) = ∑ i, ev (v i) T := by
  rw [idleSplit_left_pull, ev]
  symm
  rw [← (lp.hasSum_inner (𝕜 := ℂ) (centralIdleVector v) (amplify I T (centralIdleVector v))).tsum_eq,
    tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => by
    change ⟪v i, T (v i)⟫_ℂ = ⟪centralIdleVector v i, T (centralIdleVector v i)⟫_ℂ
    rw [centralIdleVector_apply]

/-- Every logical state has one pure finite-idle input, with its coordinates
kept as actual input vectors of the comparison. -/
theorem central_idle_purification (ρ : State Letters) :
    ∃ (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1),
      Reduced (idleSplit (Fin 3) (Fin 3)).left.pull (Density.pure (centralIdleVector v) hv) ρ := by
  have hdim : Module.finrank ℂ Letters.E = 3 := by
    change Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 3
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hspec := finiteSpectral ρ
  rw [hdim] at hspec
  obtain ⟨a, p, hp, _, hr⟩ := hspec
  let v (i : Fin 3) := (Real.sqrt (p i) : ℂ) • a i
  have hread (T : Op Letters) :
      ev (centralIdleVector v) ((idleSplit (Fin 3) (Fin 3)).left.pull T) = ρ.read T := by
    rw [centralIdleVector_read, hr]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ev, show v j = (Real.sqrt (p j) : ℂ) • a j from rfl, map_smul, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp j)]
  have hv : ‖centralIdleVector v‖ = 1 := by
    have h := congrArg Complex.re (hread 1)
    rw [(idleSplit (Fin 3) (Fin 3)).left.total, readOne, Complex.one_re, ev, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow 2).symm)
  exact ⟨v, hv, fun T => ((pureRead _ hv _).trans (hread T)).symm⟩

/-- Matrix blocks of the joint cut and idle state are the channel pairings
of the single purified logical input. -/
theorem centralIdle_read_block (V : Run Q r) (y : ℝ) {I : Type} [Fintype I]
    (v : I → Letters.E) (hv : ‖centralIdleVector v‖ = 1)
    {q : State (joint (Register (CutString (Q.tape.through y))) I)}
    (hq : Applies (centralCutChannel V y) (Density.pure (centralIdleVector v) hv) q)
    (i j : I) (T : Op (Register (CutString (Q.tape.through y)))) :
    q.read (unitBlock i j T) = ⟪v i, (centralCutChannel V y).pull T (v j)⟫_ℂ := by
  rw [(appliesIffRead _ _ _).mp hq, show
      (extendChannel I (centralCutChannel V y)).pull (unitBlock i j T) =
        unitBlock i j ((centralCutChannel V y).pull T) from extendedBlock _ _ _ _,
    pureRead (H := joint Letters I)]
  change ⟪centralIdleVector v, unitBlock i j ((centralCutChannel V y).pull T) (centralIdleVector v)⟫_ℂ = _
  rw [unitBlockEntry, centralIdleVector_apply, centralIdleVector_apply]

private theorem central_sum_path {s₀ : ℕ} (t : Schedule F d R s₀) (m : ℕ) (τ : Path t)
    (g : Path t → ℂ) :
    (∑ π : Path t, g π) =
      ∑ a : ↥(fixedSuffixHistories t m τ), ∑ b : CentralTail t m, g (centralTailPath t m a.val b) := by
  rw [← (centralHistoryCoordinates t m τ).symm.sum_comp g, Fintype.sum_prod_type]
  rfl

/-- The actual central marginal, in the installed tape coordinates, is
the exact Gram pairing of the selected prefix. This includes the complex
orientation of the squared column matrix. -/
theorem centralCutChannel_prefix_pairing (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    (v w : Letters.E) (T : Op (Register (CutString (Q.tape.through y)))) (τ : Path Q.timing) :
    ⟪v, (centralCutChannel V y).pull T w⟫_ℂ =
      let m := measuredPrefixLength Q.route y
      ∑ π : ↥(fixedSuffixHistories Q.timing m τ), ∑ l : Fin Q.load.old,
        ∑ σ : ↥(fixedSuffixHistories Q.timing m τ), ∑ k : Fin Q.load.old,
          centralLevelPair d R (prior Q.timing σ.val m) (prior Q.timing π.val m)
            (pathVector Q.timing r σ.val m (centralInputColumn Q w k))
            (pathVector Q.timing r π.val m (centralInputColumn Q v l)) *
              ⟪centralPrefixGuide V y π.val l, T (centralPrefixGuide V y σ.val k)⟫_ℂ := by
  let m := measuredPrefixLength Q.route y
  let n := Q.timing.slots * Q.timing.rounds
  let P := ↥(fixedSuffixHistories Q.timing m τ)
  let I := Fin Q.load.old
  let U := CentralTail Q.timing m
  let g (π σ : P) (l k : I) :=
    ⟪centralPrefixGuide V y π.val l, T (centralPrefixGuide V y σ.val k)⟫_ℂ
  let K (π σ : P) (l k : I) (a b : U) :=
    centralLevelPair d R (prior Q.timing (centralTailPath Q.timing m σ.val b) n)
      (prior Q.timing (centralTailPath Q.timing m π.val a) n)
      (pathVector Q.timing r (centralTailPath Q.timing m σ.val b) n (centralInputColumn Q w k))
      (pathVector Q.timing r (centralTailPath Q.timing m π.val a) n (centralInputColumn Q v l))
  have hm : m ≤ n := measuredPrefixLength_le_total Q.route y
  have hG (π : P) (a : U) (l : I) :
      centralPrefixGuide V y (centralTailPath Q.timing m π.val a) l = centralPrefixGuide V y π.val l :=
    centralPrefixGuide_congr V hR hy (fun u hu => dite_eq_right (Nat.not_le.mpr hu)) l
  have htail (π σ : P) (a b : U) :
      (∀ u : Q.timing.Port, measuredPrefixLength Q.route y ≤ u.val →
          centralTailPath Q.timing m π.val a u = centralTailPath Q.timing m σ.val b u) ↔ a = b := by
    constructor
    · intro h
      funext u
      simpa only [centralTailPath, dite_eq_left u.property] using h u.val u.property
    · rintro rfl u hu
      simp only [centralTailPath, dite_eq_left (show m ≤ u.val from hu)]
  rw [centralCutChannel_full_pairing V hR hy v w T]
  dsimp only
  simp_rw [central_sum_path Q.timing m τ]
  simp_rw [htail, hG]
  change (∑ π : P, ∑ a : U, ∑ l : I, ∑ σ : P, ∑ b : U, ∑ k : I,
    K π σ l k a b * (if a = b then g π σ l k else 0)) = _
  refine Finset.sum_congr rfl fun π _ => ?_
  have hb (a : U) (l : I) (σ : P) :
      (∑ b : U, ∑ k : I, K π σ l k a b * (if a = b then g π σ l k else 0)) =
        ∑ k : I, K π σ l k a a * g π σ l k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right hb.symm, mul_zero]
    · intro ha
      exact (ha (Finset.mem_univ _)).elim
  simp_rw [hb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul]
  exact congrArg (fun s : ℂ => s * g π σ l k)
    (central_tail_pairing Q.timing hR r hm σ.val π.val (centralInputColumn Q w k) (centralInputColumn Q v l))

/-- The admitted matrix for a finite purification carries both the old
coordinate and the idle index in the column. -/
def centralInputMatrix (Q : Plan M A i h d ε C δ) {I : Type} (v : I → Letters.E) :
    Matrix (Fin (D d R Q.start)) (Fin Q.load.old × I) ℂ :=
  Matrix.of fun a l => Q.load.coeff (v l.2) l.1 a 0

/-- The admitted purification has unit total squared column mass. -/
theorem centralInputMatrix_trace (Q : Plan M A i h d ε C δ) {I : Type} [Fintype I]
    (v : I → Letters.E) (hv : ‖centralIdleVector v‖ = 1) :
    ((centralInputMatrix Q v)ᴴ * centralInputMatrix Q v).trace = 1 := by
  rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, centralInputMatrix, Matrix.of_apply]
  have hsum (i : I) :
      (∑ l : Fin Q.load.old, ∑ a : Fin (D d R Q.start),
        conj (Q.load.coeff (v i) l a 0) * Q.load.coeff (v i) l a 0) = ⟪v i, v i⟫_ℂ := by
    simpa only [mul_comm] using load_coeff_pair Q.load (v i) (v i) 0
  change (∑ i : I, ∑ l : Fin Q.load.old, ∑ a : Fin (D d R Q.start),
    conj (Q.load.coeff (v i) l a 0) * Q.load.coeff (v i) l a 0) = 1
  simp_rw [hsum]
  have hs := centralIdleVector_read v 1
  simp only [(idleSplit (Fin 3) I).left.total, ev, one_apply_eq_self] at hs
  rw [← hs, inner_self_eq_norm_sq_to_K, hv]
  norm_num

/-- An entry of the selected Gram is the residual pairing of the two
loaded columns, with the first argument conjugated. -/
theorem centralSelectedGram_entry (Q : Plan M A i h d ε C δ) (r : Q.Settings) {I : Type} [Fintype I]
    (v : I → Letters.E) {m : ℕ} (hm : m ≤ Q.timing.slots * Q.timing.rounds) (τ : Path Q.timing)
    (a b : ↥(fixedSuffixHistories Q.timing m τ) × (Fin Q.load.old × I)) :
    let U := selectedHistoryColumn Q.timing r (fixedSuffixHistories Q.timing m τ) m (centralInputMatrix Q v)
    (Uᴴ * U) a b =
      centralLevelPair d R (prior Q.timing b.1.val m) (prior Q.timing a.1.val m)
        (pathVector Q.timing r b.1.val m (centralInputColumn Q (v b.2.2) b.2.1))
        (pathVector Q.timing r a.1.val m (centralInputColumn Q (v a.2.2) a.2.1)) := by
  intro U
  let ea : Fin (Q.start + 1) := ⟨prior Q.timing a.1.val m, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  let eb : Fin (Q.start + 1) := ⟨prior Q.timing b.1.val m, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
  have hcol (j : ↥(fixedSuffixHistories Q.timing m τ) × (Fin Q.load.old × I))
      (e : Fin (Q.start + 1)) (a : Fin (D d R e.val)) :
      U ⟨e, a⟩ j = if prior Q.timing j.1.val m = e.val then
        pathVector Q.timing r j.1.val m (centralInputColumn Q (v j.2.2) j.2.1) a.val else 0 := by
    by_cases he : prior Q.timing j.1.val m = e.val
    · simp only [U, selectedHistoryColumn, Matrix.of_apply, dite_eq_left he, ite_eq_left he,
        Matrix.mul_apply, historyPrefixAtLevel, centralInputMatrix, centralInputColumn]
      exact (pathVector_expand Q.timing r j.1.val _ m hm a.val).symm
    · simp [U, selectedHistoryColumn, he]
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases he : eb = ea
  · have he' : prior Q.timing b.1.val m = prior Q.timing a.1.val m := congrArg Fin.val he
    rw [centralLevelPair, ite_eq_left he', levelPair, ← Fin.sum_univ_eq_sum_range]
    rw [Finset.sum_eq_single_of_mem eb (Finset.mem_univ eb)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, hcol, hcol, ite_eq_left he'.symm, ite_eq_left rfl, mul_comm]
      rfl
    · intro f _ hf
      have hn : prior Q.timing b.1.val m ≠ f.val := fun h => hf (Fin.ext h.symm)
      simp [Matrix.conjTranspose_apply, hcol, hn]
  · rw [centralLevelPair, ite_eq_right (fun h => he (Fin.ext h))]
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.conjTranspose_apply, hcol, hcol]
    split_ifs with ha hb
    · exact False.elim (he (Fin.ext (hb.trans ha.symm)))
    · rw [mul_zero]
    · rw [star_zero, zero_mul]
    · rw [star_zero, zero_mul]

/-- Each block of the joint physical cut and idle is the exact contraction
of the selected Gram against the installed old and fresh guide columns.
The Gram indices follow the order of the matrix unit, which accounts for
the transpose between the Gram and the density-operator entries. -/
theorem centralIdle_selectedGram_block (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    {I : Type} [Fintype I] (v : I → Letters.E) (hv : ‖centralIdleVector v‖ = 1)
    {q : State (joint (Register (CutString (Q.tape.through y))) I)}
    (hq : Applies (centralCutChannel V y) (Density.pure (centralIdleVector v) hv) q)
    (τ : Path Q.timing) (i j : I) (T : Op (Register (CutString (Q.tape.through y)))) :
    let m := measuredPrefixLength Q.route y
    let U := selectedHistoryColumn Q.timing r (fixedSuffixHistories Q.timing m τ) m (centralInputMatrix Q v)
    q.read (unitBlock i j T) =
      ∑ π : ↥(fixedSuffixHistories Q.timing m τ), ∑ l : Fin Q.load.old,
        ∑ σ : ↥(fixedSuffixHistories Q.timing m τ), ∑ k : Fin Q.load.old,
          (Uᴴ * U) (π, l, i) (σ, k, j) *
            ⟪centralPrefixGuide V y π.val l, T (centralPrefixGuide V y σ.val k)⟫_ℂ := by
  rw [centralIdle_read_block V y v hv hq, centralCutChannel_prefix_pairing V hR hy _ _ T τ]
  simp only [centralSelectedGram_entry Q r v (measuredPrefixLength_le_total Q.route y)]

private def centralCutLabels (_V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y) (τ : Path Q.timing) :
    (↥(fixedSuffixHistories Q.timing (measuredPrefixLength Q.route y) τ) × OldString Q.radiation) ↪
      CutString (Q.tape.through y) where
  toFun a := cut (Q.tape.through y) (guideString Q.radiation a.1.val a.2)
  inj' := by
    rintro ⟨π, a⟩ ⟨σ, b⟩ he
    apply Prod.ext
    · apply Subtype.ext
      funext u
      by_cases hu : u.val < measuredPrefixLength Q.route y
      · let k : Canonical.GuideOffset.Mode R := 0
        have hk : Q.radiation.fresh u k ∈ Q.tape.through y :=
          (measuredCut_mem_iff Q.radiation hR hy _).mpr (.inr ⟨u, hu, k, rfl⟩)
        have he' := congrArg Fin.val (congrFun he ⟨Q.radiation.fresh u k, hk⟩)
        change (guideString Q.radiation π.val a (Q.radiation.fresh u k)).val =
          (guideString Q.radiation σ.val b (Q.radiation.fresh u k)).val at he'
        rw [guideString_letter Q.radiation π.val a u k, guideString_letter Q.radiation σ.val b u k] at he'
        exact Fin.ext (by simpa [k] using he')
      · exact ((Finset.mem_filter.mp π.property).2 u (Nat.le_of_not_gt hu)).trans
          ((Finset.mem_filter.mp σ.property).2 u (Nat.le_of_not_gt hu)).symm
    · funext j
      have hj : j.val ∈ Q.tape.through y :=
        (measuredCut_mem_iff Q.radiation hR hy _).mpr (.inl j.property)
      exact (congrFun (oldPart_guideString Q.radiation π.val a) j).symm.trans
        ((congrFun he ⟨j.val, hj⟩).trans (congrFun (oldPart_guideString Q.radiation σ.val b) j))

private theorem centralPrefixGuide_orthonormal (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    (τ : Path Q.timing) :
    Orthonormal ℂ (fun a : ↥(fixedSuffixHistories Q.timing (measuredPrefixLength Q.route y) τ) × Fin Q.load.old =>
      centralPrefixGuide V y a.1.val a.2) := by
  let E := centralCutLabels V hR hy τ
  rw [orthonormal_iff_ite]
  rintro ⟨π, l⟩ ⟨σ, k⟩
  change ⟪centralPrefixGuide V y π.val l, centralPrefixGuide V y σ.val k⟫_ℂ = _
  by_cases hp : π = σ
  · subst σ
    let j : OldString Q.radiation ↪ CutString (Q.tape.through y) :=
      ⟨fun a => E (π, a), fun a b h => congrArg Prod.snd (E.injective h)⟩
    have hg (l : Fin Q.load.old) : centralPrefixGuide V y π.val l =
        labelIso j (V.inverse.oldInput (ket l)) := by
      unfold centralPrefixGuide
      conv_rhs => rw [← (EuclideanSpace.basisFun (OldString Q.radiation) ℂ).sum_repr' (V.inverse.oldInput (ket l))]
      simp only [map_sum, map_smul]
      exact Finset.sum_congr rfl fun a _ => by
        change _ • ket (j a) = _ • labelIso j (ket a)
        rw [labelIso_ket]
        rfl
    rw [hg, hg, (labelIso j).inner_map_map, V.inverse.oldInput.inner_map_map, ket_inner]
    simp only [Prod.mk.injEq, true_and]
    by_cases h : l = k <;> simp [h]
  · rw [ite_eq_right (fun he => hp (congrArg Prod.fst he))]
    unfold centralPrefixGuide
    conv_lhs => rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have hne : E (π, a) ≠ E (σ, b) := fun h => hp (congrArg Prod.fst (E.injective h))
    change _ * (_ * ⟪ket (E (π, a)), ket (E (σ, b))⟫_ℂ) = _
    rw [ket_inner, ite_eq_right hne, mul_zero, mul_zero]

/-- The selected history, admitted old index and idle index embed into the
actual joint measured register. -/
def centralPrefixJointIso (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    (τ : Path Q.timing) (I : Type) [Fintype I] :
    Iso (Register (↥(fixedSuffixHistories Q.timing (measuredPrefixLength Q.route y) τ) × (Fin Q.load.old × I)))
      (joint (Register (CutString (Q.tape.through y))) I) := by
  let P := ↥(fixedSuffixHistories Q.timing (measuredPrefixLength Q.route y) τ) × (Fin Q.load.old × I)
  let b := EuclideanSpace.basisFun P ℂ
  let f (a : P) := (idleSplit (CutString (Q.tape.through y)) I).pair
    (centralPrefixGuide V y a.1.val a.2.1) (ket a.2.2)
  let U := b.toBasis.constr ℂ f
  have he : U ∘ (b.toBasis : P → (Register P).E) = f :=
    funext fun a => b.toBasis.constr_basis ℂ _ a
  have ho : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    rintro ⟨π, l, i⟩ ⟨σ, k, j⟩
    have h := (orthonormal_iff_ite.mp (centralPrefixGuide_orthonormal V hR hy τ)) (π, l) (σ, k)
    dsimp only [f]
    rw [(idleSplit (CutString (Q.tape.through y)) I).inner, h, ket_inner]
    change (if (π, l) = (σ, k) then (1 : ℂ) else 0) * (if i = j then 1 else 0) =
      if ((π, l, i) : _ × (_ × _)) = (σ, k, j) then 1 else 0
    simp only [Prod.mk.injEq, ← and_assoc]
    by_cases hπ : π = σ <;> by_cases hl : l = k <;> by_cases hi : i = j <;> simp [hπ, hl, hi]
  exact U.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (he.symm ▸ ho)

theorem centralPrefixJointIso_ket (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    (τ : Path Q.timing) {I : Type} [Fintype I]
    (a : ↥(fixedSuffixHistories Q.timing (measuredPrefixLength Q.route y) τ) × (Fin Q.load.old × I)) :
    centralPrefixJointIso V hR hy τ I (ket a) =
      idleAxis (Register (CutString (Q.tape.through y))) a.2.2
        (centralPrefixGuide V y a.1.val a.2.1) := by
  rw [← idleSplit_pair_ket]
  exact (EuclideanSpace.basisFun _ ℂ).toBasis.constr_basis ℂ _ a

private theorem central_selectedBlock_sum {P L I : Type} [Fintype P] [Fintype L] [Fintype I]
    (g : P → L → I → P → L → I → ℂ) (i j : I) :
    (∑ a : P × (L × I), ∑ b : P × (L × I),
      if a.2.2 = i ∧ b.2.2 = j then g a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 else 0) =
      ∑ a, ∑ l, ∑ b, ∑ k, g a l i b k j := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [true_and]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl]
    · intro d _ hd
      rw [ite_eq_right hd]
    · intro hd
      exact (hd (Finset.mem_univ _)).elim
  · intro c _ hc
    simp [hc]
  · intro hc
    exact (hc (Finset.mem_univ _)).elim

/-- The actual joint marginal and idle have the bare selected Gram entropy. -/
theorem centralIdle_selectedGram_entropy (V : Run Q r) (hR : 0 < R) {y : ℝ} (hy : 120 ≤ y)
    {I : Type} [Fintype I] (v : I → Letters.E) (hv : ‖centralIdleVector v‖ = 1)
    {q : State (joint (Register (CutString (Q.tape.through y))) I)}
    (hq : Applies (centralCutChannel V y) (Density.pure (centralIdleVector v) hv) q)
    (τ : Path Q.timing) :
    let m := measuredPrefixLength Q.route y
    let X := centralInputMatrix Q v
    let hw : 0 < ((selectedHistoryColumn Q.timing r (fixedSuffixHistories Q.timing m τ) m X)ᴴ *
      selectedHistoryColumn Q.timing r (fixedSuffixHistories Q.timing m τ) m X).trace.re :=
        (bareMeasuredEntropy_weight Q.timing hR r (measuredPrefixLength_le_total Q.route y) τ X
          (centralInputMatrix_trace Q v hv)).symm ▸ zero_lt_one
    EntropyRead q (bareMeasuredEntropy Q.timing m τ r X hw) := by
  intro m X hw
  let C := selectedHistoryColumn Q.timing r (fixedSuffixHistories Q.timing m τ) m X
  let G := Cᴴ * C
  let hG := Matrix.posSemidef_conjTranspose_mul_self C
  let a := normalizedPSDState Gᵀ (Matrix.posSemidef_transpose_iff.mpr hG)
    (by simpa only [Matrix.trace_transpose] using hw)
  let E := centralPrefixJointIso V hR hy τ I
  have htrace : G.trace.re = 1 :=
    bareMeasuredEntropy_weight Q.timing hR r (measuredPrefixLength_le_total Q.route y) τ X
      (centralInputMatrix_trace Q v hv)
  obtain ⟨z, hz⟩ := channelState (inclusionChannel E) a
  have hread : ∀ T, q.read T = z.read T := by
    apply (sameReadings).mp
    intro i j T
    rw [← readBlock, ← readBlock]
    change q.read (unitBlock i j T) = z.read (unitBlock i j T)
    rw [centralIdle_selectedGram_block V hR hy v hv hq τ, ← hz, inclusion_pull]
    have hh := centralPSD_read_sum G hG (show 0 < G.trace.re from hw) htrace (isometry E (unitBlock i j T))
    refine Eq.trans ?_ hh.symm
    have hentry (a b : ↥(fixedSuffixHistories Q.timing m τ) × (Fin Q.load.old × I)) :
        ⟪ket a, isometry E (unitBlock i j T) (ket b)⟫_ℂ =
        if a.2.2 = i ∧ b.2.2 = j then
          ⟪centralPrefixGuide V y a.1.val a.2.1, T (centralPrefixGuide V y b.1.val b.2.1)⟫_ℂ else 0 := by
      change ⟪ket a, sandwich E.toContinuousLinearMap (unitBlock i j T) (ket b)⟫_ℂ = _
      rw [sandwichEntry]
      change ⟪E (ket a), unitBlock i j T (E (ket b))⟫_ℂ = _
      rw [centralPrefixJointIso_ket, centralPrefixJointIso_ket, unitBlockEntry]
      have haxis (p k : I) (x : (Register (CutString (Q.tape.through y))).E) :
          idleAxis (Register (CutString (Q.tape.through y))) p x k = if p = k then x else 0 := by
        change (lp.single (E := fun _ : I => (Register (CutString (Q.tape.through y))).E) 2 p x) k = _
        rw [lp.single_apply, Pi.single_apply]
        by_cases he : p = k
        · simp [he]
        · simp [he, Ne.symm he]
      rw [haxis, haxis]
      split_ifs <;> simp_all
    simp_rw [hentry, mul_ite, mul_zero]
    exact (central_selectedBlock_sum (fun π l i σ k j =>
      G (π, l, i) (σ, k, j) * ⟪centralPrefixGuide V y π.val l, T (centralPrefixGuide V y σ.val k)⟫_ℂ) i j).symm
  have hred : Reduced (isometry E) a q := by
    intro T
    rw [hread T, ← hz, inclusion_pull]
  let : FiniteDimensional ℂ (joint (Register (CutString (Q.tape.through y))) I).E :=
    finiteDimensional_split (idleSplit (CutString (Q.tape.through y)) I)
  have hS := congrArg ENNReal.toReal (vonNeumann_isometry E hred)
  change entropy q = entropy a at hS
  have he : entropy a = bareMeasuredEntropy Q.timing m τ r X hw :=
    centralPSD_entropy_transpose G hG hw
  rw [← he, ← hS]
  exact finiteEntropy q

/-- Any single purification chosen before the installed draw supplies the
bare Gram and idle comparison on all its selected physical cuts. -/
theorem run_centralMeasuredBareGram_of_purification (V : Run Q r) (ρ : State Letters) (hR : 0 < R)
    (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1)
    (hρ : Reduced (idleSplit (Fin 3) (Fin 3)).left.pull (Density.pure (centralIdleVector v) hv) ρ)
    (Y : Set ℝ) (hY : ∀ y ∈ Y, 120 ≤ y) (τ : Path Q.timing) :
    MeasuredBareGram V ρ Y τ (centralInputMatrix Q v) hR (centralInputMatrix_trace Q v hv) (Real.log 3) := by
  let ω := Density.pure (centralIdleVector v) hv
  obtain ⟨u, hu⟩ := channelState (idleSplit (Fin 3) (Fin 3)).right ω
  intro β hβ y hy
  obtain ⟨q, a, hq, ha, hl, hr⟩ :=
    centralIdle_witness V ρ ω hρ u (fun T => (hu T).symm) β hβ y
  exact ⟨a, Register (Fin 3), joint (Register (CutString (Q.tape.through y))) (Fin 3),
    centralIdleSplit V y (Fin 3), q, u, inferInstance, ha, hl, hr,
    centralIdle_selectedGram_entropy V hR (hY y hy) v hv hq τ, central_idle_entropy_bound u⟩

/-- The bare-Gram supplier exists for every logical state. Its finite idle
entropy costs at most the logarithm of the three-letter input alphabet. -/
theorem run_centralMeasuredBareGram (V : Run Q r) (ρ : State Letters) (hR : 0 < R)
    (Y : Set ℝ) (hY : ∀ y ∈ Y, 120 ≤ y) (τ : Path Q.timing) :
    ∃ (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1),
      Reduced (idleSplit (Fin 3) (Fin 3)).left.pull (Density.pure (centralIdleVector v) hv) ρ ∧
      MeasuredBareGram V ρ Y τ (centralInputMatrix Q v) hR (centralInputMatrix_trace Q v hv) (Real.log 3) := by
  obtain ⟨v, hv, hρ⟩ := central_idle_purification ρ
  exact ⟨v, hv, hρ, run_centralMeasuredBareGram_of_purification V ρ hR v hv hρ Y hY τ⟩

end Physical

end QG.Scalar.Records
