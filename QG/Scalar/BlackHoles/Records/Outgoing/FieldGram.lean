import QG.Scalar.BlackHoles.Records.Outgoing.PaidPulseColumns
import QG.Boson.Vacuum
import QG.Scalar.BlackHoles.Records.Memory.Units

/-! Orthogonality and Gram coefficients of the complete driven columns. -/

noncomputable section

open Set MeasureTheory MeasureTheory.Measure Filter
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.BH.Driven

variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ} {T : Ports E t}
variable {H : HousingTensor G} {P : PortBank T}

private theorem hardRow_zero_vacuum (v : x.H.E) (hv : v ∈ hardRow p x M.first) :
    ⟪v, x.F.o⟫_ℂ = 0 := by
  let K : Submodule ℂ x.H.E := (ℂ ∙ x.F.o)ᗮ
  have hK : IsClosed (K : Set x.H.E) := Submodule.isClosed_orthogonal _
  have hm : v ∈ K := closure_minimal (Submodule.span_le.mpr ?_) hK hv
  · change v ∈ (ℂ ∙ x.F.o)ᗮ at hm
    rw [Submodule.mem_orthogonal'] at hm
    exact hm _ (Submodule.mem_span_singleton_self _)
  · intro u hu
    obtain ⟨m, hm, n, g, hzero, hw⟩ := hu
    have hz := hzero 0 (by omega)
    rw [Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at hz
    change x.F.wave 0 u 0 = 0 at hz
    have huv : ⟪u, x.F.o⟫_ℂ = 0 := by
      rw [Boson.inner_empty x.F _ _ (fun _ => Boson.vacuum_positive x.F)]
      rw [show x.F.wave 0 u 0 default = 0 from congrFun hz default, map_zero, zero_mul]
    change u ∈ (ℂ ∙ x.F.o)ᗮ
    rw [Submodule.mem_orthogonal']
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hq
    simp [inner_smul_right, huv]

private theorem columnSoft_mem (u : H.modes.E) : soft x R d.ζ (H.softIso u) := by
  have h : H.softIso u ∈ Set.range H.softIso := ⟨u, rfl⟩
  rwa [H.softSpace] at h

private theorem housing_body_empty_zero (H : HousingTensor G) (r : LevelIndex d R s₀) :
    x.F.wave 0 (H.bodyIso (H.level r.1 (ket r.2))) 0 default = 0 := by
  have hw := H.tensor (H.level r.1 (ket r.2)) H.softVacuum 0
  rw [H.identified, H.vacuum, show x.o = x.F.o from x.Q.vacuum,
    Measure.volume_pi_eq_dirac (0 : Shell 0), ae_dirac_eq] at hw
  change x.F.wave 0 _ 0 = tensorWave _ x.F.o 0 0 at hw
  have hv := hardRow_zero_vacuum (M := M) _ (H.hard r.1 (ket r.2) H.softVacuum)
  rw [H.vacuum, show x.o = x.F.o from x.Q.vacuum,
    Boson.inner_empty x.F _ _ (fun _ => Boson.vacuum_positive x.F),
    Boson.vacuum_empty, mul_one, map_eq_zero] at hv
  rw [congrFun hw default] at hv
  let vb := H.bodyIso (H.level r.1 (ket r.2))
  have hb (k : Shell 0) (s : Spins 0) : x.F.wave 0 vb k s = x.F.wave 0 vb 0 default := by
    congr 1 <;> apply Subsingleton.elim
  have hVac (k : Shell 0) (s : Spins 0) : x.F.wave 0 x.F.o k s = 1 := by
    have hk : k = 0 := Subsingleton.elim _ _
    have hs : s = default := Subsingleton.elim _ _
    rw [hk, hs, Boson.vacuum_empty]
  change tensorWave vb x.F.o 0 0 default = 0 at hv
  unfold tensorWave at hv
  rw [Finset.sum_eq_single_of_mem (0 : Fin 1) (Finset.mem_univ _)
    (fun j _ hj => (hj (Subsingleton.elim _ _)).elim)] at hv
  dsimp only at hv
  simpa only [Fin.val_zero, Nat.choose_self, Nat.factorial_zero, Nat.cast_one,
    Real.sqrt_one, Complex.ofReal_one, div_one, one_mul, Finset.univ_unique,
    Finset.sum_singleton, mul_one, hVac, hb] using hv

private theorem shell_restrict_quasi {a n : ℕ} (j : Fin a ↪ Fin n) :
    QuasiMeasurePreserving (fun k : Shell n => k ∘ j) volume volume := by
  classical
  let e : Fin a ⊕ {i : Fin n // i ∉ range j} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ range j))
  let g : (Shell a × ({i : Fin n // i ∉ range j} → Space3)) ≃ᵐ Shell n :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => Space3)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Space3) e)
  have hg : MeasurePreserving g (volume.prod volume) volume :=
    (measurePreserving_piCongrLeft (fun _ : Fin n => (volume : Measure Space3)) e).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ => (volume : Measure Space3)))
  have hfst : (fun k : Shell n => k ∘ j) = Prod.fst ∘ g.symm := by
    funext k i
    rfl
  rw [hfst]
  exact Measure.quasiMeasurePreserving_fst.comp (hg.symm g).quasiMeasurePreserving

/-- The complete housed field occupies a high leg, including when its soft
factor is excited. Consequently it is orthogonal to every empty column. -/
theorem housing_soft_inner_eq_zero (H : HousingTensor G) (r : LevelIndex d R s₀)
    (u v : H.modes.E) :
    ⟪G.V r.1.val (ket r.2) (H.softIso u), H.softIso v⟫_ℂ = 0 := by
  apply (x.F.inner _ _).unique
  suffices hz : ∀ n, sectorInner (x.F.wave n (G.V r.1.val (ket r.2) (H.softIso u)))
      (x.F.wave n (H.softIso v)) = 0 by
    simpa only [hz] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)
  intro n
  unfold sectorInner
  apply integral_eq_zero_of_ae
  let vb := H.bodyIso (H.level r.1 (ket r.2))
  have hs := columnSoft_mem v n
  have ht := H.tensor (H.level r.1 (ket r.2)) u n
  rw [H.identified] at ht
  have hheads : ∀ m : Fin (n + 1), ∀ σ : Equiv.Perm (Fin n), ∀ᵐ k : Shell n ∂volume,
      let j := fun i : Fin m.val =>
        σ (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)) (Fin.castAdd (n - m.val) i))
      (∀ i : Fin n, frequency c (k i) ≤ 3 * bandwidth R) →
        x.F.wave m.val vb (k ∘ j) = 0 := by
    intro m σ
    dsimp only
    let j : Fin m.val ↪ Fin n :=
      ⟨fun i => σ (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt))
        (Fin.castAdd (n - m.val) i)), fun i k h =>
          Fin.castAdd_injective _ _ (Fin.cast_injective _ (σ.injective h))⟩
    change ∀ᵐ k : Shell n ∂volume, (∀ i, frequency c (k i) ≤ 3 * bandwidth R) →
      x.F.wave m.val vb (k ∘ j) = 0
    by_cases hm : m.val = 0
    · refine ae_of_all _ fun k _ => ?_
      have hz := housing_body_empty_zero H r
      change x.F.wave 0 vb 0 default = 0 at hz
      have hm' : ∀ (a : ℕ) (ha : a = 0) (w : Shell a), x.F.wave a vb w = 0 := by
        intro a ha w
        subst a
        have hw : w = 0 := Subsingleton.elim _ _
        subst w
        funext s
        exact (congrArg (x.F.wave 0 vb 0) (Subsingleton.elim s default)).trans hz
      exact hm' _ hm _
    · have hh := (shell_restrict_quasi j).ae (H.disjoint (H.level r.1 (ket r.2)) m.val)
      filter_upwards [hh] with k hk hlow
      exact hk ⟨⟨0, Nat.pos_of_ne_zero hm⟩, hlow _⟩
  filter_upwards [hs, ht, ae_all_iff.mpr (fun m => ae_all_iff.mpr (hheads m))] with k hk ht hh
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hσ : x.F.wave n (G.V r.1.val (ket r.2) (H.softIso u)) k σ = 0
  · simp [hσ]
  by_cases hhigh : ∃ i : Fin n, 3 * bandwidth R < frequency c (k i)
  · simp [congrFun (hk (Or.inr hhigh)) σ]
  · exfalso
    apply hσ
    rw [ht, tensorWave]
    refine Finset.sum_eq_zero fun m _ => ?_
    dsimp only
    rw [Finset.sum_eq_zero (fun q _ => ?_), mul_zero]
    rw [mul_eq_zero]
    left
    exact congrFun (hh m q (fun i => le_of_not_gt (fun h => hhigh ⟨i, h⟩))) _

private theorem jointColumn_field_inner (a b : JointColumn H P) :
    ⟪a.field, b.field⟫_ℂ =
      if a.level = b.level then ⟪a.soft, b.soft⟫_ℂ else 0 := by
  cases ha : a.level with
  | none =>
    cases hb : b.level with
    | none =>
      simp only [JointColumn.field, ha, hb, ite_true, x.J.inner_map_map,
        H.softIso.inner_map_map]
    | some s =>
      simp only [JointColumn.field, ha, hb, reduceCtorEq, ite_false, x.J.inner_map_map]
      exact inner_eq_zero_symm.mp (housing_soft_inner_eq_zero H s _ _)
  | some r =>
    cases hb : b.level with
    | none =>
      simp only [JointColumn.field, ha, hb, reduceCtorEq, ite_false, x.J.inner_map_map]
      exact housing_soft_inner_eq_zero H r _ _
    | some s =>
      simp only [JointColumn.field, ha, hb, Option.some.injEq, x.J.inner_map_map]
      have hr₀ := Nat.le_of_lt_succ r.1.isLt
      have hs₀ := Nat.le_of_lt_succ s.1.isLt
      have hsoftA := columnSoft_mem a.soft
      have hsoftB := columnSoft_mem b.soft
      by_cases hj : r.1 = s.1
      · obtain ⟨j, u⟩ := r
        obtain ⟨k, v⟩ := s
        cases hj
        rw [(G.orthogonal _ hr₀ _ hs₀ (ket u) (ket v) _ _ hsoftA hsoftB).2 (ket v),
          H.softIso.inner_map_map, ket_inner]
        by_cases h : u = v
        · subst v
          simp
        · simp [h]
      · rw [(G.orthogonal _ hr₀ _ hs₀ _ _ _ _ hsoftA hsoftB).1
          (fun h => hj (Fin.ext h)), ite_eq_right (fun h => hj (congrArg Sigma.fst h))]

/-- The Gram kernel separates the exact occupation labels from the three
spectator inner products. It applies to arbitrary vectors of the soft,
internal spectator and rotor factors. -/
theorem jointColumn_inner (a b : JointColumn H P) :
    ⟪a.vector, b.vector⟫_ℂ =
      if (a.level, a.armed, a.number) = (b.level, b.armed, b.number) then
        ⟪a.soft, b.soft⟫_ℂ * (⟪a.rest, b.rest⟫_ℂ * ⟪a.rotor, b.rotor⟫_ℂ) else 0 := by
  rw [JointColumn.vector, JointColumn.vector, E.placed.inner_map_map, E.kit.split.inner,
    E.extras.inner, jointColumn_field_inner]
  by_cases hl : a.level = b.level
  · rw [ite_eq_left hl]
    by_cases hc : (a.armed, a.number) = (b.armed, b.number)
    · have ha : a.armed = b.armed := congrArg Prod.fst hc
      have hn : a.number = b.number := congrArg Prod.snd hc
      rw [ite_eq_left (Prod.ext hl hc), ha, hn, hl, (P.sector _ _ _).inner_map_map]
    · rw [ite_eq_right (fun h => hc (congrArg Prod.snd h)),
        P.separated a.armed (loanUp d R a.level) a.number b.armed (loanUp d R b.level)
          b.number a.rest b.rest (fun h => by
          apply hc
          exact congrArg (fun q : Bool × Bool × PortOccupations t => (q.1, q.2.2)) h), zero_mul, mul_zero]
  · rw [ite_eq_right hl, zero_mul, ite_eq_right (fun h => hl (congrArg Prod.fst h))]

end QG.Scalar.Records
