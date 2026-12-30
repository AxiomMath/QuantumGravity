import QG.Scalar.BlackHoles.Records.Histories.LoadedPaths

/-! Independent emitted phases remove coherences between distinct count
histories in the ensemble mean. The identities hold on every prefix. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private def withoutPhases (z : Draw t) : Draw t :=
  fun u => ((z u).1, 0)

private def pathPhase (z : Draw t) (π : Path t) (m : ℕ) : ℂ :=
  ∏ u : t.Port, if u.val < m then Driven.phase t u z (π u).val else 1

private theorem stepVector_mul_first (z : Draw t) (u : t.Port) (s k : ℕ)
    (v : ℕ → ℂ) (a : ℂ) :
    stepVector t u z s k (fun b => a * v b) = fun b => a * stepVector t u z s k v b := by
  funext b
  unfold stepVector
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem stepVector_withoutPhases (z : Draw t) (u : t.Port) (s k : ℕ) (v : ℕ → ℂ) :
    stepVector t u z s k v =
      fun b => Driven.phase t u z k * stepVector t u (withoutPhases t z) s k v b := by
  funext b
  unfold stepVector
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hphase : Driven.phase t u (withoutPhases t z) k = 1 := by
    simp [Driven.phase, withoutPhases, cis]
  have hmix : mixer t u (withoutPhases t z) s = mixer t u z s := by rfl
  by_cases hb : b < D d R s
  · by_cases hj : j < D d R s
    · simp only [dite_eq_left hb, dite_eq_left hj, hmix, hphase, one_mul]
      ring
    · simp [hj]
  · simp [hb]

private theorem pathPhase_succ (z : Draw t) (π : Path t) (u : t.Port) :
    pathPhase t z π (u.val + 1) =
      Driven.phase t u z (π u).val * pathPhase t z π u.val := by
  let q := fun v : t.Port => Driven.phase t v z (π v).val
  have h (v : t.Port) :
      (if v.val < u.val + 1 then q v else 1) =
        (if v = u then q u else 1) * (if v.val < u.val then q v else 1) := by
    by_cases hv : v = u
    · subst v
      simp
    · have hne : v.val ≠ u.val := fun he => hv (Fin.ext he)
      simp only [ite_eq_right hv, one_mul, show v.val < u.val + 1 ↔ v.val < u.val by omega]
  simp only [pathPhase, h, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true, q]

private theorem pathVector_phase_factor (z : Draw t) (π : Path t) (v : ℕ → ℂ)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    pathVector t z π m v =
      fun b => pathPhase t z π m * pathVector t (withoutPhases t z) π m v b := by
  induction m with
  | zero =>
    simp [pathVector_zero, pathPhase]
  | succ m ih =>
    let u : t.Port := ⟨m, hm⟩
    change pathVector t z π (u.val + 1) v =
      fun b => pathPhase t z π (u.val + 1) * pathVector t (withoutPhases t z) π (u.val + 1) v b
    rw [pathVector_succ, pathVector_succ, pathPhase_succ, ih (Nat.le_of_succ_le hm),
      stepVector_withoutPhases, stepVector_mul_first]
    funext b
    ring

private def phaseUpdate (z : Draw t) (u : t.Port) (k : Fin (s₀ + 1)) : Draw t :=
  Function.update z u ((z u).1, k)

private theorem withoutPhases_update (z : Draw t) (u : t.Port) (k : Fin (s₀ + 1)) :
    withoutPhases t (phaseUpdate t z u k) = withoutPhases t z := by
  funext j
  by_cases h : j = u
  · subst j
    simp [withoutPhases, phaseUpdate]
  · simp [withoutPhases, phaseUpdate, Function.update_of_ne h]

private theorem pathPhase_update (z : Draw t) (π : Path t) {m : ℕ}
    (u : t.Port) (hu : u.val < m) (k : Fin (s₀ + 1)) :
    pathPhase t (phaseUpdate t z u k) π m =
      Driven.phase t u (phaseUpdate t z u k) (π u).val *
      ∏ j ∈ Finset.univ.erase u, if j.val < m then Driven.phase t j z (π j).val else 1 := by
  unfold pathPhase
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u), ite_eq_left hu]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    simp only [Driven.phase, phaseUpdate, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem uniformAverage_resample_second {ι α β : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [Nonempty β] (u : ι) (f : (ι → α × β) → ℂ) :
    uniformAverage f = uniformAverage (fun z : ι → α × β =>
      uniformAverage fun a : β => f (Function.update z u ((z u).1, a))) := by
  let swap : (ι → α × β) × β → (ι → α × β) × β :=
    fun p => (Function.update p.1 u ((p.1 u).1, p.2), (p.1 u).2)
  have hi : Function.Involutive swap := by
    rintro ⟨z, a⟩
    simp [swap]
  have he := Equiv.sum_comp hi.toPerm (fun p : (ι → α × β) × β => f p.1)
  simp only [Fintype.sum_prod_type, Function.Involutive.coe_toPerm, swap] at he
  unfold uniformAverage
  rw [← Finset.mul_sum, he]
  have hc : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    inv_mul_cancel_left₀ hc]

private theorem phaseUpdate_sum_zero (z : Draw t) (u : t.Port)
    {i j : Fin (s₀ + 1)} (hij : i ≠ j) :
    (∑ k : Fin (s₀ + 1), Driven.phase t u (phaseUpdate t z u k) i.val *
      conj (Driven.phase t u (phaseUpdate t z u k) j.val)) = 0 := by
  let e : ℤ := (i.val : ℤ) - (j.val : ℤ)
  let b : ℝ := 2 * Real.pi * e / (s₀ + 1 : ℝ)
  have hnd : ¬ (↑(s₀ + 1) : ℤ) ∣ e := by
    have hi : (i.val : ℤ) < (↑(s₀ + 1) : ℤ) := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < (↑(s₀ + 1) : ℤ) := by exact_mod_cast j.isLt
    intro h
    apply hij
    apply Fin.ext
    have h0 : |e| < (↑(s₀ + 1) : ℤ) := by
      apply abs_lt.2
      dsimp [e]
      omega
    have he := Int.eq_zero_of_abs_lt_dvd h h0
    dsimp [e] at he
    omega
  have hpt (k : Fin (s₀ + 1)) :
      Driven.phase t u (phaseUpdate t z u k) i.val *
        conj (Driven.phase t u (phaseUpdate t z u k) j.val) =
      cis (-b) * cis (2 * Real.pi * (e : ℝ) * ((k.val : ℝ) + 1) / (s₀ + 1 : ℝ)) := by
    simp only [Driven.phase, phaseUpdate, Function.update_self, cis, ← Complex.exp_conj,
      map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1
    dsimp only [b, e]
    push_cast
    ring
  simp only [hpt, ← Finset.mul_sum]
  have hsum := sum_fourier_character (n := s₀ + 1) (Nat.succ_pos s₀) e
  simp only [Nat.cast_add, Nat.cast_one] at hsum hnd
  rw [hsum, ite_eq_right hnd, mul_zero]

/-- The average cross moment of two coherent prefix amplitudes vanishes
as soon as their emitted counts differ at any already executed port. -/
theorem pathVector_cross_average_zero (π τ : Path t) (v w : ℕ → ℂ) (b e : ℕ)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (u : t.Port) (hu : u.val < m)
    (hne : π u ≠ τ u) :
    uniformAverage (fun z => pathVector t z π m v b * conj (pathVector t z τ m w e)) = 0 := by
  rw [uniformAverage_resample_second u]
  change uniformAverage (fun z => uniformAverage fun k : Fin (s₀ + 1) =>
    pathVector t (phaseUpdate t z u k) π m v b *
      conj (pathVector t (phaseUpdate t z u k) τ m w e)) = 0
  have hk (z : Draw t) : (uniformAverage fun k : Fin (s₀ + 1) =>
      pathVector t (phaseUpdate t z u k) π m v b *
        conj (pathVector t (phaseUpdate t z u k) τ m w e)) = 0 := by
    let g (π : Path t) := ∏ j ∈ Finset.univ.erase u,
      if j.val < m then Driven.phase t j z (π j).val else 1
    let c := (g π * pathVector t (withoutPhases t z) π m v b) *
      conj (g τ * pathVector t (withoutPhases t z) τ m w e)
    have h (k : Fin (s₀ + 1)) :
        pathVector t (phaseUpdate t z u k) π m v b *
          conj (pathVector t (phaseUpdate t z u k) τ m w e) =
        c * (Driven.phase t u (phaseUpdate t z u k) (π u).val *
          conj (Driven.phase t u (phaseUpdate t z u k) (τ u).val)) := by
      rw [pathVector_phase_factor t (phaseUpdate t z u k) π v hm,
        pathVector_phase_factor t (phaseUpdate t z u k) τ w hm]
      simp only [pathPhase_update t _ _ u hu, withoutPhases_update, c, g, map_mul]
      ring
    simp only [h, uniformAverage, ← Finset.mul_sum, phaseUpdate_sum_zero t z u hne, mul_zero]
  simp only [hk]
  simp only [uniformAverage, Finset.sum_const_zero, mul_zero]

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}
variable (a : Canonical.BH.Driven.Load A i h d s₀ ε δ)

/-- The loaded old legs retain their coherence within a history but each
off-history amplitude pair has zero average. -/
theorem loaded_cross_average_zero {π τ : Path t} (hne : π ≠ τ) (ρ : ℝ)
    (v w : Letters.E) (l m : Fin a.old) (j k : ℕ) :
    uniformAverage (fun z => a.amplitudes t z v l π j ρ * conj (a.amplitudes t z w m τ k ρ)) = 0 := by
  have hport : ∃ u : t.Port, π u ≠ τ u := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨u, hu⟩ := hport
  simp only [amplitudes_eq_pathVector]
  exact pathVector_cross_average_zero t π τ _ _ j k le_rfl u u.isLt hu

/-- Inside one history the diagonal residual trace leaves the full old
density matrix, with precisely the classical history weight. -/
theorem loaded_history_old_pair (π : Path t) (ρ : ℝ) (v w : Letters.E) (l m : Fin a.old) :
    uniformAverage (fun z => ∑ j ∈ Finset.range (D d R (endLevel t π)),
      a.amplitudes t z v l π j ρ * conj (a.amplitudes t z w m π j ρ)) =
      (Driven.probability t π : ℂ) *
        ∑ j : Fin a.rem, ⟪a.split.pair (ket l) (ket j), a.ψ v⟫_ℂ *
          conj ⟪a.split.pair (ket m) (ket j), a.ψ w⟫_ℂ := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  simp only [amplitudes_eq_pathVector]
  change uniformAverage (fun z => pathPair t z π (t.slots*t.rounds)
    (inputColumn (fun b => a.coeff v l b ρ)) (inputColumn (fun b => a.coeff w m b ρ))) = _
  rw [pathPair_average t hR, inputColumn_pair, load_coeff_old_pair]

end QG.Scalar.Records
