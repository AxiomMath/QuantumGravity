import QG.Canonical.FirstOrder
import QG.Canonical.EnergyBoundary

/-! Compact shift testing and the vanishing integrated on-shell shift. -/

noncomputable section

namespace QG.Canonical.Energy

open QG.ScalarModel QG.Geometry MeasureTheory
open scoped Topology

private theorem shift_add_scaled (c : Constants) (z : Fields) (p : Potentials)
    (i : Axis) {f g : Function3} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (t : ℝ) :
    shift c z p i (f + t • g) = fun x => shift c z p i f x + t * shift c z p i g x := by
  have hd (k : Axis) (x : Space3) :
      partialD (f + t • g) k x = partialD f k x + t * partialD g k x := by
    have ht : Differentiable ℝ (t • g) := hg.const_smul t
    change fderiv ℝ (f + t • g) x (axis k) = _
    rw [fderiv_add (hf x) (ht x), add_apply]
    exact congrArg (partialD f k x + ·) (congrFun (partialD_scale t g k) x)
  funext x
  simp only [shift, hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem shift_mul_test (c : Constants) (z : Fields) (p : Potentials) (i : Axis)
    {g f : Function3} (hg : Differentiable ℝ g) (hf : Differentiable ℝ f) :
    shift c z p i (fun x => g x * f x) = fun x => g x * shift c z p i f x +
      2 * (∑ k, partialD g k x * (f x * momentumVector (z.metric c p) (z.momentum c p) i k x)) := by
  have hd (k : Axis) (x : Space3) :
      partialD (fun y => g y * f y) k x = g x * partialD f k x + partialD g k x * f x := by
    rw [partialD_mul (hg x) (hf x), mul_comm (f x)]
  funext x
  simp only [shift, hd, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable {c : Constants} {y : Amp} {a : Aux}

private theorem shift_mem_aux (a : Aux) (i : Axis) : a.2.2 i ∈ auxFields a := by
  simp only [auxFields, List.mem_append, List.mem_ofFn', Set.mem_range]
  exact Or.inr ⟨i, rfl⟩

private theorem zero_shift_source (b : Aux) : source c y 0 b = 0 :=
  funext fun x => source_off c y 0 b x rfl

private theorem stationary_shift_compact (h : Stationary c y 0 a) (i : Axis)
    {d : Function3} (hd : ∀ n : ℕ, ContDiff ℝ n d) (hs : HasCompactSupport d)
    (hi : Integrable (shift c (data y) (potentials a) i d)) :
    (∫ x, shift c (data y) (potentials a) i d x) = 0 := by
  classical
  let D : Vector3 := fun k => if k = i then d else 0
  let b : Aux := ((0, 0), 0, D)
  have hZero : HasCompactSupport (0 : Function3) ∧ ∀ n : ℕ, ContDiff ℝ n (0 : Function3) :=
    ⟨HasCompactSupport.zero, fun _ => contDiff_const⟩
  have hD (k : Axis) : HasCompactSupport (D k) ∧ ∀ n : ℕ, ContDiff ℝ n (D k) := by
    by_cases hk : k = i
    · simpa only [D, ite_eq_left hk] using And.intro hs hd
    · simpa only [D, ite_eq_right hk] using hZero
  have hb : variation b := by
    intro f hf
    simp only [auxFields, b, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn', Set.mem_range, Pi.zero_apply] at hf
    rcases hf with ((rfl | rfl) | ⟨_, rfl⟩) | ⟨k, rfl⟩
    · exact hZero
    · exact hZero
    · exact hZero
    · exact hD k
  have hP (t : ℝ) : potentials (a + t • b) = potentials a := by
    simp [potentials, b]
  have hU (t : ℝ) : (multipliers (a + t • b)).u = (multipliers a).u := by
    simp [multipliers, b]
  have hY (t : ℝ) (k : Axis) : (multipliers (a + t • b)).Y k = a.2.2 k + t • D k := by
    simp [multipliers, b]
  have hTerm (t : ℝ) (k : Axis) :
      (∫ x, shift c (data y) (potentials a) k ((multipliers (a + t • b)).Y k) x) =
       (∫ x, shift c (data y) (potentials a) k ((multipliers a).Y k) x) +
       t * (if k = i then ∫ x, shift c (data y) (potentials a) i d x else 0) := by
    by_cases hk : k = i
    · subst k
      have hOld : Integrable (shift c (data y) (potentials a) i (a.2.2 i)) :=
        h.defined.2.2.1 i
      have hDiff := ((h.regular (a.2.2 i) (shift_mem_aux a i)).1 1).differentiable one_ne_zero
      rw [hY, ite_eq_left rfl]
      simp only [D, ite_eq_left rfl]
      rw [shift_add_scaled c _ _ _ hDiff ((hd 1).differentiable one_ne_zero),
        integral_add hOld (hi.const_mul t), integral_const_mul]
      rfl
    · rw [hY]
      simp only [D, ite_eq_right hk, smul_zero, add_zero, mul_zero, multipliers]
  have hAct (t : ℝ) :
      action c y 0 (a + t • b) =
        action c y 0 a + t * (∫ x, shift c (data y) (potentials a) i d x) := by
    simp only [action, functional, hP, hU, hTerm, zero_shift_source, Pi.zero_apply, integral_zero, add_zero,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hDeriv : HasDerivAt
      (fun t : ℝ => action c y 0 a + t * (∫ x, shift c (data y) (potentials a) i d x))
      (∫ x, shift c (data y) (potentials a) i d x) 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by simp)
  exact (hDeriv.congr_of_eventuallyEq (.of_forall fun t => hAct t)).unique (h.critical b hb)

theorem shift_pairing_zero (h : Stationary c y 0 a) (i : Axis)
    (hc : Current (momentumVector ((data y).metric c (potentials a))
      ((data y).momentum c (potentials a)) i))
    (hv : ∀ k, MemLp (momentumVector ((data y).metric c (potentials a))
      ((data y).momentum c (potentials a)) i k) 2 volume) :
    (∫ x, shift c (data y) (potentials a) i (a.2.2 i) x) = 0 := by
  let f := a.2.2 i
  let V := momentumVector ((data y).metric c (potentials a)) ((data y).momentum c (potentials a)) i
  let W : Vector3 := fun k x => f x * V k x
  let S := shift c (data y) (potentials a) i f
  have hf := (h.regular f (shift_mem_aux a i)).1
  have hW : Current W := fun k => (hf 1).mul (hc k)
  have hS : Integrable S := h.defined.2.2.1 i
  have hDiv : Continuous (divergence W) := continuous_finsetSum _ fun k _ =>
    partialD_continuous (hW k) k
  have hAE : S =ᵐ[volume] (fun x => 2 * divergence W x) := by
    apply ae_eq_of_integral_contDiff_smul_eq hS.locallyIntegrable
      (continuous_const.mul hDiv).locallyIntegrable
    intro g hg hs
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    let d : Function3 := fun x => g x * f x
    have hd (n : ℕ) : ContDiff ℝ n d := (hg.of_le (by simp)).mul (hf n)
    obtain ⟨hR, hIbp⟩ := divergence_ibp hW hg1 hs
    have hGl : Integrable (fun x => g x * S x) := by
      simpa only [smul_eq_mul] using
        hS.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg.continuous hs
    have hProd : shift c (data y) (potentials a) i d = fun x =>
        g x * S x + 2 * ∑ k, partialD g k x * W k x :=
      shift_mul_test c _ _ i (hg1.differentiable one_ne_zero) ((hf 1).differentiable one_ne_zero)
    have hInt : Integrable (shift c (data y) (potentials a) i d) :=
      hProd.symm ▸ hGl.fun_add (hR.const_mul 2)
    have ht := stationary_shift_compact h i hd hs.mul_right hInt
    rw [hProd, integral_add hGl (hR.const_mul 2), integral_const_mul] at ht
    change (∫ x, g x * S x) = ∫ x, g x * (2 * divergence W x)
    calc
      (∫ x, g x * S x) = 2 * (∫ x, g x * divergence W x) := by
        linarith only [ht, hIbp]
      _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun x => mul_left_comm 2 (g x) (divergence W x))
  have hL1 : Integrable (divergence W) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)) _).mp
      (hS.congr hAE)
  change (∫ x, S x) = 0
  rw [integral_congr_ae hAE, integral_const_mul,
    divergence_zero_mul_memLp (h.dirichlet f (shift_mem_aux a i)) hv hW hL1, mul_zero]

end QG.Canonical.Energy
