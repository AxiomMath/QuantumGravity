import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadControl

/-! Algebra of the operators that preserve joint columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {L : ℕ → ℝ}
    {S T : ℕ → Module.End ℂ (movingEnergyCore E)}

theorem BroadControlled.congr (h : BroadControlled E L T) (he : T =ᶠ[atTop] S) :
    BroadControlled E L S := by
  intro v hv m p hp
  obtain ⟨C,hC,hBound⟩ := h v hv m p hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound, he] with n hn he
  rwa [← he]

theorem BroadControlled.one (E : Spectrum H) (L : ℕ → ℝ) :
    BroadControlled E L (fun _ => 1) := by
  intro v hv
  simpa only [Module.End.one_apply] using hv

theorem BroadControlled.zero (E : Spectrum H) (L : ℕ → ℝ) :
    BroadControlled E L (fun _ => 0) := by
  intro v hv
  simpa only [LinearMap.zero_apply, Submodule.coe_zero, sub_self] using hv.sub hv

theorem BroadControlled.mul (h : BroadControlled E L T) (g : BroadControlled E L S) :
    BroadControlled E L (fun n => T n * S n) :=
  fun v hv => h (fun n => S n (v n)) (g v hv)

theorem BroadControlled.sub (h : BroadControlled E L T) (g : BroadControlled E L S) :
    BroadControlled E L (fun n => T n - S n) := by
  intro v hv
  simpa only [LinearMap.sub_apply, Submodule.coe_sub] using (h v hv).sub (g v hv)

theorem BroadControlled.add (h : BroadControlled E L T) (g : BroadControlled E L S) :
    BroadControlled E L (fun n => T n + S n) := by
  simpa only [zero_sub, sub_neg_eq_add] using h.sub ((BroadControlled.zero E L).sub g)

theorem BroadControlled.pow (h : BroadControlled E L T) (k : ℕ) :
    BroadControlled E L (fun n => T n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using BroadControlled.one E L
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem BroadControlled.sum {ι : Type*} (I : Finset ι)
    {F : ℕ → ι → Module.End ℂ (movingEnergyCore E)}
    (h : ∀ i ∈ I, BroadControlled E L (fun n => F n i)) :
    BroadControlled E L (fun n => ∑ i ∈ I, F n i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using BroadControlled.zero E L
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i I)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- At each output order a single input graph and a subpower price suffice. -/
theorem BroadControlled.of_bounds (hL : Tendsto L atTop atTop)
    (h : ∀ m : ℕ, ∃ (k : ℕ) (B : ℕ → ℝ),
      subpower atTop L B 0 ∧ ∀ᶠ n in atTop, movingCoreBound (T n) m k (B n)) :
    BroadControlled E L T := by
  intro v hv m p hp
  obtain ⟨k,B,hB,hBounds⟩ := h m
  obtain ⟨A,hA,hInput⟩ := hv.price hL k
  have hHalf : 0 < p/2 := half_pos hp
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [hBounds, hInput, hB (p/2) hHalf, hA (p/2) hHalf, hL.eventually_gt_atTop 0]
    with n hBound hInput hBn hAn hLn
  obtain ⟨_,z,hz,hzNorm⟩ := hInput
  have hNorm : ‖movingCorePower E k (v n)‖ ≤ (L n)^(p/2) := by
    rw [graphUnique (movingCorePower_graph E k (v n)) hz]
    exact (hzNorm.trans (le_abs_self _)).trans (by simpa only [zero_add] using hAn)
  refine ⟨_, movingCorePower_graph E m (T n (v n)), ?_⟩
  rw [one_mul]
  calc
    _ ≤ B n * ‖movingCorePower E k (v n)‖ := hBound (v n)
    _ ≤ |B n| * ‖movingCorePower E k (v n)‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    _ ≤ (L n)^(p/2)*(L n)^(p/2) :=
      mul_le_mul (by simpa only [zero_add] using hBn) hNorm
        (norm_nonneg _) (Real.rpow_nonneg hLn.le _)
    _ = (L n)^p := by rw [← Real.rpow_add hLn, add_halves]

theorem BroadControlled.smul (h : BroadControlled E L T) (hL : Tendsto L atTop atTop)
    {q : ℕ → ℂ} (hq : subpower atTop L (fun n => ‖q n‖) 0) :
    BroadControlled E L (fun n => q n • T n) := by
  have hScalar : BroadControlled E L (fun n => q n • 1) := by
    apply BroadControlled.of_bounds hL
    intro m
    refine ⟨m,fun n => ‖q n‖,hq,Eventually.of_forall fun n => ?_⟩
    have hOne : movingCoreBound (1 : Module.End ℂ (movingEnergyCore E)) m m 1 := by
      intro w
      simp only [Module.End.one_apply, one_mul, le_refl]
    simpa only [mul_one] using movingCoreBound_smul (q n) hOne
  simpa only [smul_mul_assoc, one_mul] using hScalar.mul h

end QG.Scalar.Dynamics.Radiation
