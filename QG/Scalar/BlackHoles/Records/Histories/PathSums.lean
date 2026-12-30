import QG.Scalar.BlackHoles.Records.Histories.PathVector
import QG.Scalar.BlackHoles.Records.Histories.StepIsometry
import QG.Scalar.BlackHoles.Records.Histories.StepMoment

/-! Path amplitudes preserve inner products at each draw and realize the classical
history probabilities after averaging the same draw over its stored settings. -/

noncomputable section
open scoped Classical ComplexConjugate
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

theorem pathPair_sum_step (hR : 0 < R) (z : Draw t) (u : t.Port) (v w : ℕ → ℂ) :
    (s₀+1:ℂ) * (∑ π, pathPair t z π (u.val+1) v w) =
      ∑ π, pathPair t z π u.val v w := by
  let shift (k : Fin (s₀+1)) : Path t ≃ Path t := Equiv.addRight (Pi.single u k)
  have hh (π : Path t) (k : Fin (s₀+1)) (y : ℕ → ℂ) :
      pathVector t z (shift k π) u.val y = pathVector t z π u.val y := by
    refine pathVector_congr t y u.isLt.le (fun _ _ => rfl) (fun j hj => ?_)
    have hne : j ≠ u := ne_of_lt (show j < u from hj)
    change (π + Pi.single u k : Path t) j = π j
    rw [Pi.add_apply,Pi.single_eq_of_ne hne,add_zero]
  calc
    _ = ∑ _ : Fin (s₀+1), ∑ π, pathPair t z π (u.val+1) v w := by simp
    _ = ∑ k, ∑ π, pathPair t z (shift k π) (u.val+1) v w :=
      Finset.sum_congr rfl fun k _ => ((shift k).sum_comp _).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hs : prior t π u.val ≤ s₀ := Nat.sub_le _ _
      have h := stepVector_isometry t u z hR hs (pathVector t z π u.val v) (pathVector t z π u.val w)
      rw [← Equiv.sum_comp (Equiv.addLeft (π u))] at h
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
      rw [pathPair_succ,hh,hh,show shift k π = π + Pi.single u k from rfl,
        prior_single t π u k le_rfl,Pi.add_apply,Pi.single_eq_same]
      rfl

/-- Summing on the full path alphabet counts every surviving prefix with the
same continuation multiplicity. The prefix transport preserves the input
pairing after division by that multiplicity. -/
theorem pathPair_prefix_sum (hR : 0 < R) (z : Draw t) (v w : ℕ → ℂ)
    {m : ℕ} (hm : m ≤ t.slots*t.rounds) :
    (∑ π, pathPair t z π m v w) =
      (s₀+1 : ℂ) ^ (t.slots*t.rounds - m) * levelPair d R s₀ v w := by
  induction m with
  | zero => simp [pathPair_zero, Driven.Path, Driven.Schedule.Port]
  | succ m ih =>
    let u : t.Port := ⟨m, hm⟩
    apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero s₀ : (s₀+1 : ℂ) ≠ 0)
    change (s₀+1 : ℂ) * (∑ π, pathPair t z π (u.val+1) v w) =
      (s₀+1 : ℂ) * ((s₀+1 : ℂ) ^ (t.slots*t.rounds - (m+1)) * levelPair d R s₀ v w)
    rw [pathPair_sum_step t hR z, ih (Nat.le_of_succ_le hm), ← mul_assoc, mul_comm (s₀+1 : ℂ),
      ← pow_succ, show t.slots*t.rounds - (m+1) + 1 = t.slots*t.rounds - m by omega]

theorem pathPair_sum (hR : 0 < R) (z : Draw t) (v w : ℕ → ℂ) :
    (∑ π, pathPair t z π (t.slots*t.rounds) v w) = levelPair d R s₀ v w := by
  simpa only [Nat.sub_self, pow_zero, one_mul] using pathPair_prefix_sum t hR z v w le_rfl

theorem uniformAverage_resample_first {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Fintype β] [Nonempty α] (u : ι) (f : (ι → α × β) → ℂ) :
    uniformAverage f = uniformAverage (fun z : ι → α × β =>
      uniformAverage fun a => f (Function.update z u (a,(z u).2))) := by
  let swap : (ι → α × β) × α → (ι → α × β) × α :=
    fun p => (Function.update p.1 u (p.2,(p.1 u).2), (p.1 u).1)
  have hi : Function.Involutive swap := by
    rintro ⟨z,a⟩
    simp [swap]
  have he := Equiv.sum_comp hi.toPerm (fun p : (ι → α × β) × α => f p.1)
  simp only [Fintype.sum_prod_type,Function.Involutive.coe_toPerm,swap] at he
  unfold uniformAverage
  rw [← Finset.mul_sum,he]
  have hc : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    inv_mul_cancel_left₀ hc]

theorem pathPair_moment_step (hR : 0 < R) (π : Path t) (u : t.Port) (v w : ℕ → ℂ) :
    uniformAverage (fun z => pathPair t z π (u.val+1) v w) =
      (contactLaw t u (prior t π u.val) (π u).val : ℂ) *
        uniformAverage (fun z => pathPair t z π u.val v w) := by
  have hm : 0 < t.modulus := Nat.zero_lt_of_lt t.layers.choose_spec.2.1
  let : Nonempty (Fin t.modulus) := ⟨⟨0,hm⟩⟩
  rw [uniformAverage_resample_first u,← stepAverage_mul_left]
  congr 1
  funext z
  have hs : prior t π u.val ≤ s₀ := Nat.sub_le _ _
  have h := stepVector_moment t u z hR hs (π u).val
    (pathVector t z π u.val v) (pathVector t z π u.val w)
  refine Eq.trans ?_ h
  congr 1
  funext a
  have hsame (x : ℕ → ℂ) :
      pathVector t (Function.update z u (a,(z u).2)) π u.val x = pathVector t z π u.val x := by
    refine pathVector_congr t x u.isLt.le (fun j hj => ?_) (fun _ _ => rfl)
    exact Function.update_of_ne (ne_of_lt (show j < u from hj)) _ _
  rw [pathPair_succ,hsame,hsame]

theorem pathPair_moment (hR : 0 < R) (π : Path t) (v w : ℕ → ℂ)
    {m : ℕ} (hm : m ≤ t.slots*t.rounds) :
    uniformAverage (fun z => pathPair t z π m v w) =
      (∏ u : t.Port, if u.val < m then (contactLaw t u (prior t π u.val) (π u).val : ℂ)
        else 1) * levelPair d R s₀ v w := by
  induction m with
  | zero =>
    have hmod : 0 < t.modulus := Nat.zero_lt_of_lt t.layers.choose_spec.2.1
    let : Nonempty (Fin t.modulus) := ⟨⟨0,hmod⟩⟩
    simp [pathPair_zero,stepAverage_const,Driven.Draw]
  | succ m ih =>
    let k : t.Port := ⟨m,hm⟩
    let a (u : t.Port) : ℂ := contactLaw t u (prior t π u.val) (π u).val
    have he (u : t.Port) : (if u.val < m+1 then a u else 1) =
        (if u = k then a k else 1) * (if u.val < m then a u else 1) := by
      by_cases hk : u = k
      · subst u
        simp [k]
      · have hne : u.val ≠ m := fun h => hk (Fin.ext h)
        simp only [ite_eq_right hk, one_mul, show u.val < m+1 ↔ u.val < m by omega]
    rw [pathPair_moment_step t hR π k]
    change a k * uniformAverage (fun z => pathPair t z π m v w) =
      (∏ u, if u.val < m+1 then a u else 1) * levelPair d R s₀ v w
    simp only [he,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,
      mul_assoc,ih (Nat.le_of_succ_le hm)]
    rfl

theorem pathPair_average (hR : 0 < R) (π : Path t) (v w : ℕ → ℂ) :
    uniformAverage (fun z => pathPair t z π (t.slots*t.rounds) v w) =
      (probability t π : ℂ) * levelPair d R s₀ v w := by
  rw [pathPair_moment t hR π v w le_rfl,Driven.probability,Complex.ofReal_prod]
  simp only [Fin.isLt,ite_true]

end QG.Scalar.Records
