import QG.Scalar.Integration.SlowRows.RegisteredSlowContactLimit
import QG.Scalar.Fields.Occupation.FockBlocks

/-! Bounded realization of the normalized contact on a finite count prefix. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Recognition Scattering ContinuousLinearMap
open private countOuterRow countMiddleTranslate
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem slow_particleCut_count {H : Hilbert} (S : Sectors H) (L n : ℕ) (v : H.E) :
    orderedCount S n (particleCut S L v) = (if n ≤ L then orderedCount S n v else 0) ∧
    particleCut S L (orderedCount S n v) = (if n ≤ L then orderedCount S n v else 0) := by
  let N := ShellObservable.number.spectral S
  have hSet : n ≤ L ↔ (n : ℝ) ∈ Iic (L : ℝ) := by simp
  have hInter : N.P ({(n : ℝ)} ∩ Iic (L : ℝ)) v =
      (if n ≤ L then orderedCount S n v else 0) := by
    by_cases hn : n ≤ L
    · rw [singleton_inter_of_mem (hSet.mp hn), ite_eq_left hn]
      rfl
    · rw [singleton_inter_eq_empty.mpr (mt hSet.mpr hn), ite_eq_right hn]
      exact (lawZero N MeasurableSet.empty v).mp measure_empty
  constructor
  · change N.P {(n : ℝ)} (N.P (Iic (L : ℝ)) v) = _
    rw [← mul_apply_eq_comp, ← N.inter _ _ (measurableSet_singleton _) measurableSet_Iic]
    exact hInter
  · change N.P (Iic (L : ℝ)) (N.P {(n : ℝ)} v) = _
    rw [← mul_apply_eq_comp, ← N.inter _ _ measurableSet_Iic (measurableSet_singleton _), inter_comm]
    exact hInter

private theorem slow_outerRow_count {H : Hilbert} (S : Sectors H) (m n : ℕ)
    {f : Amp} (hf : Amplitude f) (u : H.E) (b : Space3) :
    countOuterRow S m hf (orderedCount S n u) b =
      if 1+m = n then countOuterRow S m hf u b else 0 := by
  unfold countOuterRow
  let A := relativeEntry_countAnnihilation S m (relativeEntry_countProbe_memLp hf b)
  have hInput (w : H.E) : A (orderedCount S (1+m) w) = A w :=
    relativeEntry_countAnnihilation_input S m (relativeEntry_countProbe_memLp hf b) w
  change A (orderedCount S n u) = if 1+m = n then A u else 0
  rw [← hInput (orderedCount S n u), orderedCount_count]
  split_ifs with h
  · rw [← h, hInput]
  · exact map_zero A

private theorem slow_form_count {H : Hilbert} (S : Sectors H) (ħ : ℝ) (T : Op H)
    {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N) (n : ℕ) (u v : H.E) :
    slowContactForm S ħ T C a d (orderedCount S (n+3) u) (orderedCount S n v) =
      slowContactForm S ħ T C a d u (orderedCount S n v) := by
  unfold slowContactForm
  congr 1
  apply tsum_congr
  intro m
  apply integral_congr_ae
  exact ae_of_all _ fun b => by
    by_cases hm : 1+m = n
    · have hm' : 1+(m+3) = n+3 := by omega
      simp only [slow_outerRow_count S (m+3), ite_eq_left hm']
    · simp only [slow_outerRow_count S m, ite_eq_right hm, map_zero, inner_zero_right]

private theorem slow_local_contact_operator {H : Hilbert} (S : Sectors H) {ħ : ℝ} (hħ : ħ ≠ 0)
    (T : Op H) {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N) (R : ℕ) :
    ∃ V : Op H, ∀ u v : H.E, ⟪u, V v⟫_ℂ =
      ∫ b, ⟪fieldRemove S R (C.amplitude a) (fieldLocalInput S ħ b u),
        T (fieldRemove S R (C.amplitude d) (fieldLocalInput S ħ b v))⟫_ℂ := by
  let A (u : H.E) (b : Space3) := fieldRemove S R (C.amplitude a) (fieldLocalInput S ħ b u)
  let B (v : H.E) (b : Space3) := fieldRemove S R (C.amplitude d) (fieldLocalInput S ħ b v)
  let Q (u v : H.E) (b : Space3) := ⟪A u b, T (B v b)⟫_ℂ
  let F (u v : H.E) := ∫ b, Q u v b
  obtain ⟨CA, hCA, hA⟩ := fieldLocalInput_remove_memLp S hħ R (C.amplitude a)
    (fun i => ae_of_all _ fun k => wickVertexDyadic_modeSup C a k i)
  obtain ⟨CB, hCB, hB⟩ := fieldLocalInput_remove_memLp S hħ R (C.amplitude d)
    (fun i => ae_of_all _ fun k => wickVertexDyadic_modeSup C d k i)
  have hInt (u v : H.E) : Integrable (Q u v) := fieldLocalContact_integrable S C a d hħ R T u v
  have hBound (u v : H.E) : ‖F u v‖ ≤ (‖T‖ * CA * CB) * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖T‖ * Real.sqrt (∫ b, ‖A u b‖^2) * Real.sqrt (∫ b, ‖B v b‖^2) :=
        (relativeEntry_countContact_pairing (P := fun _ => T) (norm_nonneg T) (hA u).1 (hB v).1
          (ae_of_all _ fun _ => le_rfl) (T.comp_memLp' (hB v).1).aestronglyMeasurable).2
      _ ≤ ‖T‖ * (CA * ‖u‖) * (CB * ‖v‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hA u).2 (norm_nonneg T)) (hB v).2
          (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg T) (mul_nonneg hCA (norm_nonneg u)))
      _ = _ := by ring
  let G : H.E →ₗ⋆[ℂ] H.E →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) F
      (fun u u' v => by
        change (∫ b, Q (u+u') v b) = (∫ b, Q u v b) + ∫ b, Q u' v b
        rw [← integral_add (hInt u v) (hInt u' v)]
        simp only [Q, A, map_add, inner_add_left])
      (fun t u v => by
        change (∫ b, Q (t • u) v b) = conj t * ∫ b, Q u v b
        simp only [Q, A, map_smul, inner_smul_left, integral_const_mul])
      (fun u v v' => by
        change (∫ b, Q u (v+v') b) = (∫ b, Q u v b) + ∫ b, Q u v' b
        rw [← integral_add (hInt u v) (hInt u v')]
        simp only [Q, B, map_add, inner_add_right])
      (fun t u v => by
        change (∫ b, Q u (t • v) b) = t * ∫ b, Q u v b
        simp only [Q, B, map_smul, inner_smul_right, integral_const_mul])
  let V := (InnerProductSpace.continuousLinearMapOfBilin (G.mkContinuous₂ _ hBound)).adjoint
  refine ⟨V, fun u v => ?_⟩
  unfold V
  rw [adjoint_inner_right]
  exact InnerProductSpace.continuousLinearMapOfBilin_apply _ u v

/-- The projected normalized contact is represented by a bounded operator
on the actual total-count prefix. Its nonzero blocks shift count by three. -/
theorem slow_contact_prefix {H : Hilbert} (S : Sectors H) {ħ : ℝ} (hħ : ħ ≠ 0) (T : Op H)
    (hT : ∀ n u, orderedCount S n u = u → orderedCount S (n+3) (T u) = T u)
    {N : ℕ} (C : WickVertexCubeFamily N) (a d : WickVertexCubeLabel N) (L : ℕ) :
    let P := particleCut S L
    ∃ X : Op H, P * X * P = X ∧
      (∀ u v : H.E, ⟪u, X v⟫_ℂ = slowContactForm S ħ T C a d (P u) (P v)) ∧
      (∀ n v, orderedCount S (n+3) (X (orderedCount S n v)) = X (orderedCount S n v)) ∧
      (∀ n v, L < n+3 → X (orderedCount S n v) = 0) := by
  intro P
  obtain ⟨V, hV⟩ := slow_local_contact_operator S hħ T C a d (L+3)
  let k : ℂ := ((2 * Real.pi)^3 : ℝ)
  let X : Op H := k⁻¹ • (P * V * P)
  have hStar : P.adjoint = P := (particleCut_star S L).star_eq
  have hIdem (v : H.E) : P (P v) = P v :=
    DFunLike.congr_fun (particleCut_mono S L L le_rfl) v
  have hLow (v : H.E) : P v ∈ orderedLow S L := by
    intro n hn
    exact (slow_particleCut_count S L n v).1.trans (ite_eq_right (not_le_of_gt hn))
  have hRead (u v : H.E) : ⟪u, X v⟫_ℂ = slowContactForm S ħ T C a d (P u) (P v) := by
    change ⟪u, k⁻¹ • P (V (P v))⟫_ℂ = _
    rw [inner_smul_right, ← P.adjoint_inner_left, hStar, hV, slowContactForm,
      slow_contact_read S hħ T hT C a d (show L+3 ≤ L+3 from le_rfl) (P u) (P v) (Or.inr (hLow v)),
      div_eq_mul_inv, mul_comm]
  have hShift (n : ℕ) (v : H.E) :
      orderedCount S (n+3) (X (orderedCount S n v)) = X (orderedCount S n v) := by
    apply ext_inner_left ℂ
    intro u
    rw [← (orderedCount S (n+3)).adjoint_inner_left, orderedCount_adjoint, hRead, hRead]
    have hComm : P (orderedCount S (n+3) u) = orderedCount S (n+3) (P u) :=
      (slow_particleCut_count S L (n+3) u).2.trans (slow_particleCut_count S L (n+3) u).1.symm
    rw [hComm, (slow_particleCut_count S L n v).2]
    by_cases hn : n ≤ L
    · rw [ite_eq_left hn]
      exact slow_form_count S ħ T C a d n (P u) v
    · rw [ite_eq_right hn]
      simp only [slowContactForm, countOuterRow, map_zero, inner_zero_right, integral_zero,
        tsum_zero, zero_div]
  refine ⟨X, ?_, hRead, hShift, ?_⟩
  · ext v : 1
    apply ext_inner_left ℂ
    intro u
    change ⟪u, P (X (P v))⟫_ℂ = ⟪u, X v⟫_ℂ
    rw [← P.adjoint_inner_left, hStar, hRead, hRead, hIdem, hIdem]
  · intro n v hn
    have hOut (w : H.E) : P (X w) = X w := by
      change P (k⁻¹ • P (V (P w))) = k⁻¹ • P (V (P w))
      rw [map_smul, hIdem]
    calc
      X (orderedCount S n v) = orderedCount S (n+3) (X (orderedCount S n v)) := (hShift n v).symm
      _ = orderedCount S (n+3) (P (X (orderedCount S n v))) := by rw [hOut]
      _ = 0 := (slow_particleCut_count S L (n+3) (X (orderedCount S n v))).1.trans
        (ite_eq_right (not_le_of_gt hn))

end QG.Scalar.Integration.RegisteredSplitting
