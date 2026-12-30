import QG.Scalar.Geometry.Dirichlet.AuxInput

/-! Recovery and norm comparison for smooth auxiliary representatives. -/

noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical SmallBranch

set_option synthInstance.maxSize 2048

/-- Assemble the scalar fields in the two auxiliary pairs from their physical slots. -/
def assembleAux (u : AuxiliarySlot → ScalarCompletion 2) : Auxiliary 2 :=
  ((u (false, none), assembleVector (fun i => u (false, some i))),
    u (true, none), assembleVector (fun i => u (true, some i)))

@[simp] theorem slot_assembleAux (u : AuxiliarySlot → ScalarCompletion 2) (i : AuxiliarySlot) :
    slot i (assembleAux u) = u i := by
  rcases i with ⟨(_ | _), (_ | j)⟩
  · rfl
  · exact vectorComponent_assembleVector _ j
  · rfl
  · exact vectorComponent_assembleVector _ j

@[simp] theorem assembleAux_slot (p : Auxiliary 2) :
    assembleAux (fun i => slot i p) = p :=
  Prod.ext (Prod.ext rfl (assembleVector_vectorComponent p.1.2))
    (Prod.ext rfl (assembleVector_vectorComponent p.2.2))

private theorem orderedDerivative_surj (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3) :
    ∃ d : Derivative, List.ofFn d.2 = a := by
  let n : Fin 3 := ⟨a.length - 1, by omega⟩
  have hn : n.val + 1 = a.length := by dsimp [n]; omega
  refine ⟨⟨n, fun i => a.get (Fin.cast hn i)⟩, ?_⟩
  apply List.ext_get
  · simp [hn]
  · intro i hi hj
    rw [List.get_ofFn]
    rfl

/-- An auxiliary with smooth L⁶ slots and canonical L² derivatives has a
strong representative, with agreement on each ordered derivative. -/
theorem exists_auxiliary_of_smooth (a : Aux)
    (hs : ∀ f ∈ auxFields a, ∀ m : ℕ, ContDiff ℝ m f)
    (hl : ∀ f ∈ auxFields a, MemLp f 6 volume)
    (hd : ∀ q, MemLp (derivative a q) 2 volume) :
    ∃ p : Auxiliary 2, realizeAux p = a ∧ strongCoordinates p = auxCoordinates a ∧
      ∀ (i : AuxiliarySlot) (l : List Axis) (h₀ : 0 < l.length) (h₃ : l.length ≤ 3),
        ⇑(scalarDerivativeL2 l h₀ h₃ (slot i p)) =ᵐ[volume] spatialDerivative (auxiliarySlot a i) l := by
  have hx (i : AuxiliarySlot) :=
    exists_scalar_of_smooth (auxiliarySlot a i) (hs _ (auxiliarySlot_mem a i))
      (hl _ (auxiliarySlot_mem a i)) (by
        intro l h₀ h₃
        obtain ⟨q, rfl⟩ := coordinateSlot_surjective i
        obtain ⟨d, rfl⟩ := orderedDerivative_surj l h₀ h₃
        simpa only [derivative, ← auxiliarySlot_coordinateSlot] using hd (q, d))
  choose u hu hdu using hx
  let p := assembleAux u
  have hp (i : AuxiliarySlot) : auxiliarySlot (realizeAux p) i = auxiliarySlot a i := by
    rw [auxiliarySlot_realizeAux, slot_assembleAux]
    exact funext (hu i)
  have hlp (i : AuxiliarySlot) (l : List Axis) (h₀ : 0 < l.length) (h₃ : l.length ≤ 3) :
      ⇑(scalarDerivativeL2 l h₀ h₃ (slot i p)) =ᵐ[volume] spatialDerivative (auxiliarySlot a i) l := by
    rw [slot_assembleAux]
    exact hdu i l h₀ h₃
  refine ⟨p, ?_, ?_, hlp⟩
  · exact Prod.ext (Prod.ext (hp (false, none)) (funext fun j => hp (false, some j)))
      (Prod.ext (hp (true, none)) (funext fun j => hp (true, some j)))
  · ext q : 1
    have he := hlp (coordinateSlot q.1) (List.ofFn q.2.2) (by simp) (by simp)
    rw [auxiliarySlot_coordinateSlot] at he
    rw [auxCoordinates, dite_eq_left (hd q)]
    exact Lp.ext (he.trans (hd q).coeFn_toLp.symm)

/-- Each canonical L² coordinate is bounded by the strong auxiliary norm. -/
theorem norm_strongCoordinates_apply_le (p : Auxiliary 2) (q : AuxCoordinate) :
    ‖strongCoordinates p q‖ ≤ ‖p‖ := by
  refine (scalarDerivativeL2_bound (List.ofFn q.2.2) (by simp) (by simp) _).trans ?_
  generalize coordinateSlot q.1 = i
  rcases i with ⟨(_ | _), (_ | j)⟩
  · exact (norm_fst_le p.1).trans (norm_fst_le p)
  · change ‖vectorComponent j p.1.2‖ ≤ ‖p‖
    have hj := (vectorComponent j).le_of_opNorm_le (vectorComponent_opNorm_le j) p.1.2
    rw [one_mul] at hj
    exact hj.trans ((norm_snd_le p.1).trans (norm_fst_le p))
  · exact (norm_fst_le p.2).trans (norm_snd_le p)
  · change ‖vectorComponent j p.2.2‖ ≤ ‖p‖
    have hj := (vectorComponent j).le_of_opNorm_le (vectorComponent_opNorm_le j) p.2.2
    rw [one_mul] at hj
    exact hj.trans ((norm_snd_le p.2).trans (norm_snd_le p))

private theorem piLp_norm_le_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (x : PiLp 2 (fun _ : ι => E)) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  classical
  have hx : ∑ i, PiLp.single 2 i (x i) = x := by
    apply PiLp.ext
    intro j
    change PiLp.projₗ (𝕜 := ℤ) 2 (fun _ : ι => E) j (∑ i, PiLp.single 2 i (x i)) = x j
    rw [map_sum]
    simp [PiLp.projₗ]
  calc
    ‖x‖ = ‖∑ i, PiLp.single 2 i (x i)‖ := congrArg norm hx.symm
    _ ≤ ∑ i, ‖PiLp.single 2 (β := fun _ : ι => E) i (x i)‖ :=
      norm_sum_le Finset.univ (fun i => PiLp.single 2 i (x i))
    _ = _ := by simp only [PiLp.norm_single]

private theorem scalarJet_eq (u : ScalarCompletion 2) (a : Orders 2) (i j : Axis) :
    u.val a (i, j) =
      if j = 0 then scalarDerivativeL2 (i :: List.ofFn a.2) (by simp)
        (by simp only [List.length_cons, List.length_ofFn]; omega) u else 0 := by
  have hc : Continuous (fun v : ScalarCompletion 2 => v.val a (i, j)) :=
    ((PiLp.proj 2 (fun _ : Axis × Axis => RealL2) (𝕜 := ℝ) (i, j)) ∘L
      (PiLp.proj 2 (fun _ : Orders 2 => TensorL2) (𝕜 := ℝ) a) ∘L
      (scalarSpace 2).subtypeL).continuous
  by_cases h : j = 0
  · subst j
    simp only [ite_true]
    have he := (dense_scalar 2).equalizer hc
      (scalarDerivativeL2 (i :: List.ofFn a.2) (by simp)
        (by simp only [List.length_cons, List.length_ofFn]; omega)).continuous
      (funext fun f => by
        change scalarJets 2 f a (i, 0) =
          scalarDerivativeL2 (i :: List.ofFn a.2) (by simp)
            (by simp only [List.length_cons, List.length_ofFn]; omega) (includeScalar 2 f)
        rw [scalarDerivativeL2_test]
        rfl)
    exact congrFun he u
  · simp only [ite_eq_right h]
    have he := (dense_scalar 2).equalizer hc continuous_const (funext fun f => by
      change scalarL2 ((if j = 0 then testD i else 0) (testDerivatives (List.ofFn a.2) f)) = 0
      simp [h])
    exact congrFun he u

private theorem scalar_norm_le_of_derivative_bound (u : ScalarCompletion 2) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ (a : List Axis) (h₀ : 0 < a.length) (h₃ : a.length ≤ 3), ‖scalarDerivativeL2 a h₀ h₃ u‖ ≤ D) :
    ‖u‖ ≤ Fintype.card (Orders 2) * Fintype.card (Axis × Axis) * D := by
  change ‖u.val‖ ≤ _
  calc
    ‖u.val‖ ≤ ∑ a, ‖u.val a‖ := piLp_norm_le_sum _
    _ ≤ ∑ _ : Orders 2, ∑ _ : Axis × Axis, D := by
      refine Finset.sum_le_sum fun a _ => (piLp_norm_le_sum _).trans ?_
      refine Finset.sum_le_sum fun ij _ => ?_
      rw [scalarJet_eq]
      split
      · exact h _ _ _
      · simpa using hD
    _ = _ := by simp [mul_assoc]

private theorem auxiliary_norm_le_of_slot_bound (p : Auxiliary 2) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i, ‖slot i p‖ ≤ D) :
    ‖p‖ ≤ max 1 ‖assembleVector‖ * D := by
  have hC : 0 ≤ max 1 ‖assembleVector‖ := le_trans zero_le_one (le_max_left _ _)
  have hv (u : Axis → ScalarCompletion 2) (hu : ∀ i, ‖u i‖ ≤ D) :
      ‖assembleVector u‖ ≤ max 1 ‖assembleVector‖ * D :=
    ((assembleVector).le_of_opNorm_le (le_max_right _ _) u).trans
      (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hD).mpr hu) hC)
  have hs : D ≤ max 1 ‖assembleVector‖ * D := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 ‖assembleVector‖) hD
  rw [← assembleAux_slot p]
  exact max_le (max_le ((h (false, none)).trans hs) (hv _ (fun i => h (false, some i))))
    (max_le ((h (true, none)).trans hs) (hv _ (fun i => h (true, some i))))

/-- The sum of the canonical L² derivative norms controls the entire strong auxiliary norm. -/
theorem norm_le_sum_strongCoordinates :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Auxiliary 2, ‖p‖ ≤ C * ∑ q, ‖strongCoordinates p q‖ := by
  let N : ℝ := Fintype.card (Orders 2) * Fintype.card (Axis × Axis)
  let K : ℝ := max 1 ‖assembleVector‖
  have hN : 0 < N := by
    unfold N
    have hn : Nonempty (Orders 2) := ⟨⟨0, fun _ => 0⟩⟩
    positivity
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K * N, mul_pos hK hN, fun p => ?_⟩
  let D : ℝ := ∑ q, ‖strongCoordinates p q‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [mul_assoc]
  apply auxiliary_norm_le_of_slot_bound p (mul_nonneg hN.le hD)
  intro i
  obtain ⟨q, rfl⟩ := coordinateSlot_surjective i
  apply scalar_norm_le_of_derivative_bound _ hD
  intro l h₀ h₃
  obtain ⟨d, rfl⟩ := orderedDerivative_surj l h₀ h₃
  change ‖strongCoordinates p (q, d)‖ ≤ D
  exact Finset.single_le_sum (fun j _ => norm_nonneg (strongCoordinates p j)) (Finset.mem_univ (q,d))

theorem auxNorm_le_of_strongCoordinates {a : Aux} {p : Auxiliary 2}
    (h : strongCoordinates p = auxCoordinates a) :
    auxNorm a ≤ Fintype.card AuxCoordinate * ‖p‖ := by
  rw [auxNorm, ← h]
  calc
    _ ≤ ∑ _ : AuxCoordinate, ‖p‖ := Finset.sum_le_sum fun q _ => norm_strongCoordinates_apply_le p q
    _ = _ := by simp

/-- Recover every smooth stationary competitor in its canonical strong
auxiliary class, with a uniform bound in the physical auxiliary norm. -/
theorem exists_auxiliary_of_stationary :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : Constants} {y : Amp} {r : Space3 → Tensor} {a : Aux} {R : ℝ},
      Energy.Stationary c y r a → smallAux R a →
      ∃ p : Auxiliary 2, realizeAux p = a ∧ strongCoordinates p = auxCoordinates a ∧ ‖p‖ ≤ C * auxNorm a := by
  obtain ⟨C, hC, hb⟩ := norm_le_sum_strongCoordinates
  refine ⟨C, hC, fun ha hr => ?_⟩
  obtain ⟨p, hreal, hcoord, _⟩ :=
    exists_auxiliary_of_smooth _ (fun f hf => (ha.regular f hf).1) ha.dirichlet hr.1
  exact ⟨p, hreal, hcoord, by simpa only [auxNorm, ← hcoord] using hb p⟩

end QG.Scalar.Geometry.Dirichlet
