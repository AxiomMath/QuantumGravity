import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardInterpolation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Product estimates for the restored recoil comparison, in the physical selected-leg
coordinate with all spectators in their original measure. -/

noncomputable section

open Filter LineDeriv MeasureTheory
open scoped Classical ContDiff ENNReal LineDeriv SchwartzMap Topology
open QG.ScalarModel QG.Scalar.Binding.PressureHardPhase QG.Scalar.Binding.PressureHardInterpolation

namespace QG.Scalar.Binding.PressureHardSmoothProduct

variable {X : Type}

/-- Derivatives of a scalar multiplier along the physical momentum line. -/
def multiplierDerivative (f : Space3 → ℂ) (i : Axis) (n : ℕ) (k : Space3) : ℂ :=
  iteratedDeriv n (fun t : ℝ => f (k + t • axis i)) 0

private theorem contDiff_line (i : Axis) (k : Space3) :
    ContDiff ℝ ∞ (fun t : ℝ => k + t • axis i) := by fun_prop

private theorem axisPower_eq_iteratedDeriv (i : Axis) (n : ℕ) (u : Wave) (k : Space3) :
    ∀ t : ℝ, iteratedDeriv n (fun t : ℝ => u (k + t • axis i)) t =
      axisPower i n u (k + t • axis i) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, axisPower, implies_true]
  | succ n ih =>
    intro t
    rw [iteratedDeriv_succ, funext ih, axisPower, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hLine : HasDerivAt (fun t : ℝ => k + t • axis i) (axis i) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (axis i)).const_add k
    exact (((axisPower i n u).differentiable _).hasFDerivAt.comp_hasDerivAt t hLine).deriv

/-- A smooth cutoff multiplier, applied on each selected-leg Schwartz fibre. -/
def restore (f : X → Space3 → ℂ) (u : X → Wave) (s : X) : Wave :=
  SchwartzMap.smulLeftCLM ℂ (f s) (u s)

theorem restore_apply (f : X → Space3 → ℂ) (u : X → Wave) (s : X)
    (hf : (f s).HasTemperateGrowth) (k : Space3) : restore f u s k = f s k * u s k := by
  rw [restore, SchwartzMap.smulLeftCLM_apply_apply hf, smul_eq_mul]

/-- The coefficient of the selected-leg derivative on the entire product. -/
def jointDerivative (u : X → Wave) (i : Axis) (n : ℕ) (z : X × Space3) : ℂ :=
  axisPower i n (u z.1) z.2

theorem jointDerivative_restore (f : X → Space3 → ℂ) (u : X → Wave) (i : Axis) (n : ℕ)
    (z : X × Space3) (hf : (f z.1).HasTemperateGrowth) :
    jointDerivative (restore f u) i n z = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℂ) * multiplierDerivative (f z.1) i j z.2 * jointDerivative u i (n - j) z := by
  have hg (v : Wave) (j : ℕ) :
      iteratedDeriv j (fun t : ℝ => v (z.2 + t • axis i)) 0 = axisPower i j v z.2 := by
    simpa only [zero_smul, add_zero] using axisPower_eq_iteratedDeriv i j v z.2 0
  unfold jointDerivative multiplierDerivative
  rw [← hg (restore f u z.1) n]
  simp_rw [restore_apply f u z.1 hf]
  have hLeft : ContDiffAt ℝ n (fun t : ℝ => f z.1 (z.2 + t • axis i)) 0 :=
    ((hf.1.comp (contDiff_line i z.2)).of_le (by exact_mod_cast le_top)).contDiffAt
  have hRight : ContDiffAt ℝ n (fun t : ℝ => u z.1 (z.2 + t • axis i)) 0 :=
    (((u z.1).smooth n).comp (contDiff_line i z.2 |>.of_le (by exact_mod_cast le_top))).contDiffAt
  rw [iteratedDeriv_fun_mul hLeft hRight]
  simp_rw [hg]


variable [MeasurableSpace X] {m : Measure X}

set_option maxHeartbeats 1000000 in
/-- A Leibniz bound on the full product measure. The multiplier profile allows
any fixed-order constants. Its power of `R` is at most one half per derivative. -/
theorem jointDerivative_restore_lpNorm {R : ℝ} (hR : 0 < R) (f : X → Space3 → ℂ) (u : X → Wave)
    (i : Axis) (n : ℕ) (K : ℕ → ℝ) (hK : ∀ j, 0 ≤ K j)
    (hf : ∀ s, (f s).HasTemperateGrowth)
    (hfMeas : ∀ j, AEStronglyMeasurable (fun z : X × Space3 => multiplierDerivative (f z.1) i j z.2)
      (m.prod volume))
    (hfBound : ∀ j (z : X × Space3), ‖multiplierDerivative (f z.1) i j z.2‖ ≤ K j * R ^ ((j : ℝ) / 2))
    (hu : ∀ j, MemLp (jointDerivative u i j) 2 (m.prod volume)) :
    MemLp (jointDerivative (restore f u) i n) 2 (m.prod volume) ∧
      lpNorm (jointDerivative (restore f u) i n) 2 (m.prod volume) ≤
        ∑ j ∈ Finset.range (n + 1),
          ((n.choose j : ℝ) * (K j * R ^ ((j : ℝ) / 2))) *
            lpNorm (jointDerivative u i (n - j)) 2 (m.prod volume) := by
  let T (j : ℕ) (z : X × Space3) :=
    (n.choose j : ℂ) * multiplierDerivative (f z.1) i j z.2 * jointDerivative u i (n - j) z
  let w (j : ℕ) := (n.choose j : ℝ) * (K j * R ^ ((j : ℝ) / 2))
  have hw (j : ℕ) : 0 ≤ w j :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hK j) (Real.rpow_nonneg hR.le _))
  have hEnv (j : ℕ) : MemLp (w j • (fun z => ‖jointDerivative u i (n - j) z‖)) 2 (m.prod volume) :=
    (MemLp.norm (hu (n - j))).const_smul _
  have hBound (j : ℕ) (z : X × Space3) :
      ‖T j z‖ ≤ (w j • (fun z => ‖jointDerivative u i (n - j) z‖)) z := by
    simp only [T, w, norm_mul, Complex.norm_natCast, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfBound j z) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hT (j : ℕ) : MemLp (T j) 2 (m.prod volume) :=
    (hEnv j).mono' ((aestronglyMeasurable_const.mul (hfMeas j)).mul (hu (n - j)).aestronglyMeasurable)
      (Eventually.of_forall (hBound j))
  have hEq : jointDerivative (restore f u) i n = ∑ j ∈ Finset.range (n + 1), T j := by
    funext z
    rw [Finset.sum_apply]
    exact jointDerivative_restore f u i n z (hf z.1)
  rw [hEq]
  refine ⟨memLp_finsetSum' _ (fun j _ => hT j), (lpNorm_sum_le (fun j _ => hT j) one_le_two).trans ?_⟩
  refine Finset.sum_le_sum fun j _ => (lpNorm_mono_real (hEnv j) (hBound j)).trans_eq ?_
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (hw j),
    lpNorm_norm (hu (n - j)).aestronglyMeasurable]

private theorem axisPower_sum {A : Type*} (S : Finset A) (u : A → Wave) (i : Axis) (n : ℕ) :
    axisPower i n (∑ a ∈ S, u a) = ∑ a ∈ S, axisPower i n (u a) := by
  induction n with
  | zero => simp only [axisPower]
  | succ n ih =>
    simp only [axisPower, ih]
    change (lineDerivOpCLM ℂ Wave (axis i)) (∑ a ∈ S, axisPower i n (u a)) =
      ∑ a ∈ S, (lineDerivOpCLM ℂ Wave (axis i)) (axisPower i n (u a))
    exact map_sum _ _ _

/-- The retained sum is over shape and spin labels. All digit, body, clock and
idle coordinates stay inside `X` and its measure. -/
def restoredSum {A : Type*} (S : Finset A) (f : A → X → Space3 → ℂ) (u : A → X → Wave) (s : X) : Wave :=
  ∑ a ∈ S, restore (f a) (u a) s

omit [MeasurableSpace X] in
private theorem jointDerivative_restoredSum {A : Type*} (S : Finset A)
    (f : A → X → Space3 → ℂ) (u : A → X → Wave) (i : Axis) (n : ℕ) :
    jointDerivative (restoredSum S f u) i n = ∑ a ∈ S, jointDerivative (restore (f a) (u a)) i n := by
  funext z
  rw [Finset.sum_apply]
  simp [jointDerivative, restoredSum, axisPower_sum]

/-- Cauchy--Schwarz over retained shapes. A cardinality bound of order
`R^(2*shapeCost)` contributes exactly one `R^shapeCost`, independent of the
order of the derivative estimates supplied for the summands. -/
theorem shape_sum_le {A : Type*} (S : Finset A) (a : A → ℝ)
    {R Q H shapeCost α : ℝ} (hR : 0 < R) (hQ : 0 ≤ Q) (hH : 0 ≤ H)
    (ha : ∀ x ∈ S, 0 ≤ a x)
    (hCard : (S.card : ℝ) ≤ Q ^ 2 * R ^ (2 * shapeCost))
    (hSquare : ∑ x ∈ S, a x ^ 2 ≤ (H * R ^ α) ^ 2) :
    ∑ x ∈ S, a x ≤ (Q * H) * R ^ (α + shapeCost) := by
  have hc : (S.card : ℝ) ≤ (Q * R ^ shapeCost) ^ 2 := by
    rw [mul_pow, pow_two (R ^ shapeCost), ← Real.rpow_add hR, ← two_mul]
    exact hCard
  have hCS : (∑ x ∈ S, a x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, a x ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) a
  have hqr := mul_nonneg hQ (Real.rpow_nonneg hR.le shapeCost)
  have hhr := mul_nonneg hH (Real.rpow_nonneg hR.le α)
  have hh : (∑ x ∈ S, a x) ^ 2 ≤ ((Q * R ^ shapeCost) * (H * R ^ α)) ^ 2 := by
    rw [mul_pow]
    exact hCS.trans (mul_le_mul hc hSquare (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _))
  calc
    _ ≤ (Q * R ^ shapeCost) * (H * R ^ α) :=
      (sq_le_sq₀ (Finset.sum_nonneg ha) (mul_nonneg hqr hhr)).1 hh
    _ = _ := by rw [Real.rpow_add hR]; ring

set_option maxHeartbeats 1000000 in
/-- Leibniz and the finite retained sum preserve the half-power derivative
cost. The total excess power is the bare excess plus the retained shape cost. -/
theorem jointDerivative_restoredSum_bound {A : Type*} (S : Finset A) {R : ℝ} (hR : 0 < R)
    (f : A → X → Space3 → ℂ) (u : A → X → Wave) (i : Axis) (n : ℕ)
    (K H : ℕ → ℝ) (Q C shapeCost : ℝ)
    (hK : ∀ j, 0 ≤ K j) (hH : ∀ j, 0 ≤ H j) (hQ : 0 ≤ Q)
    (hf : ∀ a ∈ S, ∀ s, (f a s).HasTemperateGrowth)
    (hfMeas : ∀ a ∈ S, ∀ j, AEStronglyMeasurable
      (fun z : X × Space3 => multiplierDerivative (f a z.1) i j z.2) (m.prod volume))
    (hfBound : ∀ a ∈ S, ∀ j (z : X × Space3),
      ‖multiplierDerivative (f a z.1) i j z.2‖ ≤ K j * R ^ ((j : ℝ) / 2))
    (hu : ∀ a ∈ S, ∀ j, MemLp (jointDerivative (u a) i j) 2 (m.prod volume))
    (hCard : (S.card : ℝ) ≤ Q ^ 2 * R ^ (2 * shapeCost))
    (hSquare : ∀ j, ∑ a ∈ S, lpNorm (jointDerivative (u a) i j) 2 (m.prod volume) ^ 2 ≤
      (H j * R ^ ((j : ℝ) / 2 + C)) ^ 2) :
    MemLp (jointDerivative (restoredSum S f u) i n) 2 (m.prod volume) ∧
      lpNorm (jointDerivative (restoredSum S f u) i n) 2 (m.prod volume) ≤
        (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * K j * (Q * H (n - j))) *
          R ^ ((n : ℝ) / 2 + (C + shapeCost)) := by
  let A₀ (a : A) (j : ℕ) := lpNorm (jointDerivative (u a) i j) 2 (m.prod volume)
  let w (j : ℕ) := (n.choose j : ℝ) * (K j * R ^ ((j : ℝ) / 2))
  have hOne (a : A) (ha : a ∈ S) :=
    jointDerivative_restore_lpNorm hR (f a) (u a) i n K hK (hf a ha) (hfMeas a ha) (hfBound a ha) (hu a ha)
  have hShape (j : ℕ) :
      ∑ a ∈ S, A₀ a j ≤ (Q * H j) * R ^ (((j : ℝ) / 2 + C) + shapeCost) :=
    shape_sum_le S (fun a => A₀ a j) hR hQ (hH j) (fun _ _ => lpNorm_nonneg) hCard (hSquare j)
  rw [jointDerivative_restoredSum]
  refine ⟨memLp_finsetSum' _ (fun a ha => (hOne a ha).1), ?_⟩
  calc
    _ ≤ ∑ a ∈ S, lpNorm (jointDerivative (restore (f a) (u a)) i n) 2 (m.prod volume) :=
      lpNorm_sum_le (fun a ha => (hOne a ha).1) one_le_two
    _ ≤ ∑ a ∈ S, ∑ j ∈ Finset.range (n + 1), w j * A₀ a (n - j) :=
      Finset.sum_le_sum fun a ha => (hOne a ha).2
    _ = ∑ j ∈ Finset.range (n + 1), w j * ∑ a ∈ S, A₀ a (n - j) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (n + 1), w j * ((Q * H (n - j)) *
          R ^ ((((n - j : ℕ) : ℝ) / 2 + C) + shapeCost)) := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hShape (n - j))
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hK j) (Real.rpow_nonneg hR.le _)))
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [w]
      calc
        _ = ((n.choose j : ℝ) * K j * (Q * H (n - j))) *
            (R ^ ((j : ℝ) / 2) * R ^ ((((n - j : ℕ) : ℝ) / 2 + C) + shapeCost)) := by ring
        _ = _ := by rw [← Real.rpow_add hR, Nat.cast_sub hj']; congr 2; ring

/-- Pass the Cartesian scalar coefficient estimate to the exact spectator
norm used by the interpolation theorem. -/
theorem derivativeNorm_of_jointDerivative (u : X → Wave) (i : Axis) (n : ℕ)
    (h : MemLp (jointDerivative u i n) 2 (m.prod volume)) :
    MemLp (derivativeNorm u i n) 2 m ∧
      lpNorm (derivativeNorm u i n) 2 m = lpNorm (jointDerivative u i n) 2 (m.prod volume) := by
  have hF := derivativeNorm_of_product u i n (h.toLp _) h.coeFn_toLp
  rw [Lp.norm_toLp, toReal_eLpNorm] at hF
  exact hF

/-- A smooth Cartesian cutoff with a uniform coefficient for every fixed order.
The shape or radius parameters can change the cutoff while this profile is
kept fixed. -/
structure CutoffProfile (m : Measure X) (R : ℝ) (f : X → Space3 → ℂ) (K : ℕ → ℝ) : Prop where
  temperate : ∀ s, (f s).HasTemperateGrowth
  measurable : ∀ i j, AEStronglyMeasurable (fun z : X × Space3 => multiplierDerivative (f z.1) i j z.2)
    (m.prod volume)
  bound : ∀ i j (z : X × Space3), ‖multiplierDerivative (f z.1) i j z.2‖ ≤ K j * R ^ ((j : ℝ) / 2)

omit [MeasurableSpace X] in
private theorem multiplierDerivative_mul (f g : Space3 → ℂ) (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) (i : Axis) (n : ℕ) (k : Space3) :
    multiplierDerivative (fun x => f x * g x) i n k = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℂ) * multiplierDerivative f i j k * multiplierDerivative g i (n - j) k := by
  have hLeft : ContDiffAt ℝ n (fun t : ℝ => f (k + t • axis i)) 0 :=
    ((hf.1.comp (contDiff_line i k)).of_le (by exact_mod_cast le_top)).contDiffAt
  have hRight : ContDiffAt ℝ n (fun t : ℝ => g (k + t • axis i)) 0 :=
    ((hg.1.comp (contDiff_line i k)).of_le (by exact_mod_cast le_top)).contDiffAt
  exact iteratedDeriv_fun_mul hLeft hRight

/-- Multiplying cutoff profiles convolves their constants with the binomial
coefficients and preserves the half-power per physical derivative. -/
theorem CutoffProfile.mul {R : ℝ} (hR : 0 < R) {f g : X → Space3 → ℂ} {K L : ℕ → ℝ}
    (hf : CutoffProfile m R f K) (hg : CutoffProfile m R g L) (hK : ∀ j, 0 ≤ K j) :
    CutoffProfile m R (fun s k => f s k * g s k)
      (fun n => ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * K j * L (n - j)) := by
  refine ⟨fun s => (hf.temperate s).mul (hg.temperate s), ?_, ?_⟩
  · intro i n
    have he (z : X × Space3) := multiplierDerivative_mul (f z.1) (g z.1)
      (hf.temperate z.1) (hg.temperate z.1) i n z.2
    simp_rw [he]
    exact (Finset.range (n + 1)).aestronglyMeasurable_fun_sum fun j _ =>
      (aestronglyMeasurable_const.mul (hf.measurable i j)).mul (hg.measurable i (n - j))
  · intro i n z
    rw [multiplierDerivative_mul _ _ (hf.temperate z.1) (hg.temperate z.1), Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    simp only [norm_mul, Complex.norm_natCast]
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc
      _ ≤ (n.choose j : ℝ) * (K j * R ^ ((j : ℝ) / 2)) *
          (L (n - j) * R ^ (((n - j : ℕ) : ℝ) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hf.bound i j z) (Nat.cast_nonneg _))
          (hg.bound i (n - j) z) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hK j) (Real.rpow_nonneg hR.le _)))
      _ = ((n.choose j : ℝ) * K j * L (n - j)) *
          (R ^ ((j : ℝ) / 2) * R ^ (((n - j : ℕ) : ℝ) / 2)) := by ring
      _ = _ := by rw [← Real.rpow_add hR, Nat.cast_sub hj']; congr 2; ring

/-- The momentum and rotation bounds may have lower powers than the window;
their multiplier profiles can all be read at the common half-power. -/
theorem CutoffProfile.of_rate {R θ : ℝ} (hR : 1 ≤ R) (hθ : θ ≤ 1 / 2)
    {f : X → Space3 → ℂ} {K : ℕ → ℝ} (hK : ∀ j, 0 ≤ K j)
    (hf : ∀ s, (f s).HasTemperateGrowth)
    (hMeas : ∀ i j, AEStronglyMeasurable (fun z : X × Space3 => multiplierDerivative (f z.1) i j z.2)
      (m.prod volume))
    (hBound : ∀ i j (z : X × Space3), ‖multiplierDerivative (f z.1) i j z.2‖ ≤ K j * R ^ ((j : ℝ) * θ)) :
    CutoffProfile m R f K := by
  refine ⟨hf, hMeas, fun i j z => (hBound i j z).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (hK j)
  exact Real.rpow_le_rpow_of_exponent_le hR (by rw [div_eq_mul_inv]; gcongr; norm_num at hθ ⊢; exact hθ)

/-- The cell label includes the fixed discrete choices. Coupling its cubic
bound with the spin and magnetic counts gives a `21/8` Cauchy--Schwarz cost.
The injection here refers to the actual retained shape list. -/
theorem retainedCard_of_cell_spin {A : Type*} (S : Finset A) (cells J : ℕ)
    (index : S → Fin cells × Fin (J + 1) × Fin (2 * J + 1)) (hi : Function.Injective index)
    {R U V : ℝ} (hR : 0 < R) (hU : 0 ≤ U)
    (hCell : (cells : ℝ) ≤ U * R ^ (3 : ℝ))
    (hSpin : ((J + 1 : ℕ) : ℝ) ≤ V * R ^ (9 / 8 : ℝ)) :
    (S.card : ℝ) ≤ (Real.sqrt (2 * U * V ^ 2)) ^ 2 * R ^ (2 * (21 / 8) : ℝ) := by
  have hFinite : S.card ≤ cells * ((J + 1) * (2 * J + 1)) := by
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective index hi
  have hMagnetic : ((2 * J + 1 : ℕ) : ℝ) ≤ 2 * (V * R ^ (9 / 8 : ℝ)) := by
    have hh : ((2 * J + 1 : ℕ) : ℝ) ≤ 2 * ((J + 1 : ℕ) : ℝ) := by push_cast; linarith only
    exact hh.trans (mul_le_mul_of_nonneg_left hSpin (by norm_num))
  have hSpin₀ : 0 ≤ V * R ^ (9 / 8 : ℝ) := (Nat.cast_nonneg _).trans hSpin
  calc
    _ ≤ (cells : ℝ) * (((J + 1 : ℕ) : ℝ) * ((2 * J + 1 : ℕ) : ℝ)) := by exact_mod_cast hFinite
    _ ≤ (U * R ^ (3 : ℝ)) * ((V * R ^ (9 / 8 : ℝ)) * (2 * (V * R ^ (9 / 8 : ℝ)))) :=
      mul_le_mul hCell (mul_le_mul hSpin hMagnetic (Nat.cast_nonneg _) hSpin₀)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by
      rw [Real.sq_sqrt (by positivity)]
      calc
        _ = (2 * U * V ^ 2) * (R ^ (3 : ℝ) * (R ^ (9 / 8 : ℝ) * R ^ (9 / 8 : ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_add hR, ← Real.rpow_add hR]; norm_num

private theorem axisPower_smul (i : Axis) (n : ℕ) (c : ℂ) (v : Wave) :
    axisPower i n (c • v) = c • axisPower i n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [axisPower, ih, lineDerivOp_smul, axisPower]

omit [MeasurableSpace X] in
private theorem derivativeNorm_spectator_smul (a : X → ℂ) (u : X → Wave) (i : Axis) (n : ℕ)
    (s : X) : derivativeNorm (fun s => a s • u s) i n s = ‖a s‖ * derivativeNorm u i n s := by
  unfold derivativeNorm
  rw [axisPower_smul]
  change ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume (a s • axisPower i n (u s))‖ = _
  rw [map_smul, norm_smul, SchwartzMap.toLpCLM_apply]

/-- A spectator-only amplitude uses its own `L²` norm and incurs no
selected-leg derivative. This applies to the cell factors and to body-only
insertions once their independence of that physical coordinate is supplied. -/
theorem derivativeNorm_spectator_bound (a : X → ℂ) (u : X → Wave) (i : Axis) (n : ℕ)
    (ha : MemLp a 2 m) {B : ℝ} (hB : 0 ≤ B)
    (hu : AEStronglyMeasurable (derivativeNorm u i n) m) (hBound : ∀ s, derivativeNorm u i n s ≤ B) :
    MemLp (derivativeNorm (fun s => a s • u s) i n) 2 m ∧
      lpNorm (derivativeNorm (fun s => a s • u s) i n) 2 m ≤ B * lpNorm a 2 m := by
  have hEq : derivativeNorm (fun s => a s • u s) i n = fun s => ‖a s‖ * derivativeNorm u i n s :=
    funext (derivativeNorm_spectator_smul a u i n)
  have hEnv : MemLp (B • fun s => ‖a s‖) 2 m := (MemLp.norm ha).const_smul B
  have hPoint (s : X) : ‖‖a s‖ * derivativeNorm u i n s‖ ≤ (B • fun s => ‖a s‖) s := by
    have hnn : 0 ≤ derivativeNorm u i n s := norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hnn)]
    exact (mul_le_mul_of_nonneg_left (hBound s) (norm_nonneg _)).trans_eq (mul_comm _ _)
  rw [hEq]
  refine ⟨hEnv.mono' (ha.aestronglyMeasurable.norm.mul hu) (Eventually.of_forall hPoint),
    (lpNorm_mono_real hEnv hPoint).trans_eq ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hB, lpNorm_norm ha.aestronglyMeasurable]

open private eLpNorm_two_pow from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceFubini

private theorem wave_lintegral_enorm (w : Wave) :
    (∫⁻ k : Space3, ‖w k‖ₑ ^ (2 : ℕ) ∂volume) = ‖‖w.toLp 2 volume‖‖ₑ ^ (2 : ℕ) := by
  have hw : ‖w.toLp 2 volume‖ₑ = eLpNorm (⇑w) 2 volume := Lp.enorm_toLp (w.memLp 2 volume)
  rw [enorm_norm, hw]
  exact (eLpNorm_two_pow (w.memLp 2 volume).aestronglyMeasurable).symm

set_option maxHeartbeats 800000 in
/-- Tonelli's converse gives the exact product norm from the integrable
selected-leg norm, for measurable Cartesian derivative coefficients. -/
theorem jointDerivative_of_derivativeNorm (u : X → Wave) (i : Axis) (n : ℕ)
    (hu : AEStronglyMeasurable (jointDerivative u i n) (m.prod volume))
    (h : MemLp (derivativeNorm u i n) 2 m) :
    MemLp (jointDerivative u i n) 2 (m.prod volume) ∧
      lpNorm (jointDerivative u i n) 2 (m.prod volume) = lpNorm (derivativeNorm u i n) 2 m := by
  have hp : eLpNorm (jointDerivative u i n) 2 (m.prod volume) ^ (2 : ℕ) =
      eLpNorm (derivativeNorm u i n) 2 m ^ (2 : ℕ) := by
    rw [eLpNorm_two_pow hu, lintegral_prod _ (hu.aemeasurable.enorm.pow_const _),
      eLpNorm_two_pow h.aestronglyMeasurable]
    exact lintegral_congr (fun s => wave_lintegral_enorm (axisPower i n (u s)))
  have hfin : eLpNorm (jointDerivative u i n) 2 (m.prod volume) ^ (2 : ℕ) < (∞ : ℝ≥0∞) :=
    hp.trans_lt (ENNReal.pow_lt_top h)
  have hsq : lpNorm (jointDerivative u i n) 2 (m.prod volume) ^ 2 = lpNorm (derivativeNorm u i n) 2 m ^ 2 := by
    simpa only [ENNReal.toReal_pow, toReal_eLpNorm] using congrArg ENNReal.toReal hp
  exact ⟨(WithTop.pow_lt_top_iff.mp hfin).resolve_right (by decide),
    (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).1 hsq⟩

/-- The bare shape times its spectator amplitude has the same estimate in the
scalar product coefficient norm. The factor is allowed to depend on every
spectator, with no essential-supremum estimate imposed on its size. -/
theorem jointDerivative_spectator_bound (a : X → ℂ) (u : X → Wave) (i : Axis) (n : ℕ)
    (ha : MemLp a 2 m) {B : ℝ} (hB : 0 ≤ B)
    (hu : AEStronglyMeasurable (derivativeNorm u i n) m)
    (huJoint : AEStronglyMeasurable (jointDerivative u i n) (m.prod volume))
    (hBound : ∀ s, derivativeNorm u i n s ≤ B) :
    MemLp (jointDerivative (fun s => a s • u s) i n) 2 (m.prod volume) ∧
      lpNorm (jointDerivative (fun s => a s • u s) i n) 2 (m.prod volume) ≤ B * lpNorm a 2 m := by
  have hA : AEStronglyMeasurable (fun z : X × Space3 => a z.1) (m.prod volume) :=
    ha.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hCoeff : jointDerivative (fun s => a s • u s) i n = (fun z => a z.1) * jointDerivative u i n := by
    funext z
    change axisPower i n (a z.1 • u z.1) z.2 = a z.1 * axisPower i n (u z.1) z.2
    rw [axisPower_smul]
    rfl
  have hJoint : AEStronglyMeasurable (jointDerivative (fun s => a s • u s) i n) (m.prod volume) := by
    rw [hCoeff]
    exact hA.mul huJoint
  obtain ⟨hm, hNorm⟩ := derivativeNorm_spectator_bound a u i n ha hB hu hBound
  obtain ⟨hJointMem, hEq⟩ := jointDerivative_of_derivativeNorm _ i n hJoint hm
  exact ⟨hJointMem, hEq.le.trans hNorm⟩

/-- A normalized square budget for the input spectator amplitudes gives the
square budget of their differentiated shape columns when each size is bounded
by a common fixed-order profile times its input weight. -/
theorem shape_square_of_weighted {A : Type*} (S : Finset A) (a w : A → ℝ) {B : ℝ}
    (ha : ∀ x ∈ S, 0 ≤ a x) (hPoint : ∀ x ∈ S, a x ≤ B * w x)
    (hWeights : ∑ x ∈ S, w x ^ 2 ≤ 1) : ∑ x ∈ S, a x ^ 2 ≤ B ^ 2 := by
  calc
    _ ≤ ∑ x ∈ S, (B * w x) ^ 2 := Finset.sum_le_sum fun x hx =>
      pow_le_pow_left₀ (ha x hx) (hPoint x hx) _
    _ = B ^ 2 * ∑ x ∈ S, w x ^ 2 := by simp only [mul_pow, Finset.mul_sum]
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) hWeights

/-- Supply the bare square budget by normalized spectator amplitudes and
uniform fibre derivative bounds on the respective shapes. -/
theorem jointDerivative_weighted_shape_budget {A : Type*} (S : Finset A)
    (a : A → X → ℂ) (u : A → X → Wave) (i : Axis) (n : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ x ∈ S, MemLp (a x) 2 m)
    (hu : ∀ x ∈ S, AEStronglyMeasurable (derivativeNorm (u x) i n) m)
    (huJoint : ∀ x ∈ S, AEStronglyMeasurable (jointDerivative (u x) i n) (m.prod volume))
    (hBound : ∀ x ∈ S, ∀ s, derivativeNorm (u x) i n s ≤ B)
    (hWeights : ∑ x ∈ S, lpNorm (a x) 2 m ^ 2 ≤ 1) :
    (∀ x ∈ S, MemLp (jointDerivative (fun s => a x s • u x s) i n) 2 (m.prod volume)) ∧
      ∑ x ∈ S, lpNorm (jointDerivative (fun s => a x s • u x s) i n) 2 (m.prod volume) ^ 2 ≤ B ^ 2 := by
  have hOne (x : A) (hx : x ∈ S) :=
    jointDerivative_spectator_bound (a x) (u x) i n (ha x hx) hB (hu x hx) (huJoint x hx) (hBound x hx)
  exact ⟨fun x hx => (hOne x hx).1, shape_square_of_weighted S _ _ (fun _ _ => lpNorm_nonneg)
    (fun x hx => (hOne x hx).2) hWeights⟩

/-- Inputs on a family of actual unphased, restored coefficients. Cutoff
profiles and bare square budgets are supplied in the physical Cartesian
coordinate. Only the retained shape list is counted explicitly. -/
structure RecoilProduct {I A : Type} (m : Measure X) (R : I → ℝ) (wave : I → X → Wave) where
  retained : I → Finset A
  cutoff : I → A → X → Space3 → ℂ
  bare : I → A → X → Wave
  cutoffConstant : ℕ → ℝ
  bareConstant : ℕ → ℝ
  countConstant : ℝ
  bareCost : ℝ
  shapeCost : ℝ
  cutoffConstant_nonneg : ∀ n, 0 ≤ cutoffConstant n
  bareConstant_nonneg : ∀ n, 0 ≤ bareConstant n
  countConstant_nonneg : 0 ≤ countConstant
  coefficient : ∀ t, wave t = restoredSum (retained t) (cutoff t) (bare t)
  cutoff_profile : ∀ t a, a ∈ retained t → CutoffProfile m (R t) (cutoff t a) cutoffConstant
  bare_mem : ∀ t a, a ∈ retained t → ∀ i n, MemLp (jointDerivative (bare t a) i n) 2 (m.prod volume)
  retained_card : ∀ t, ((retained t).card : ℝ) ≤ countConstant ^ 2 * (R t) ^ (2 * shapeCost)
  bare_square : ∀ t i n, ∑ a ∈ retained t, lpNorm (jointDerivative (bare t a) i n) 2 (m.prod volume) ^ 2 ≤
    (bareConstant n * (R t) ^ ((n : ℝ) / 2 + bareCost)) ^ 2

/-- The bound has one exponent `bareCost + shapeCost` at every fixed
order, uniformly in the axes and family parameter. -/
theorem RecoilProduct.derivativeNorm_bound {I A : Type} {R : I → ℝ} {wave : I → X → Wave}
    (P : RecoilProduct (A := A) m R wave) (hR : ∀ t, 0 < R t) (n : ℕ) :
    ∃ K > 0, ∀ t i, MemLp (derivativeNorm (wave t) i n) 2 m ∧
      lpNorm (derivativeNorm (wave t) i n) 2 m ≤ K * (R t) ^ ((n : ℝ) / 2 + (P.bareCost + P.shapeCost)) := by
  let B := ∑ j ∈ Finset.range (n + 1),
    (n.choose j : ℝ) * P.cutoffConstant j * (P.countConstant * P.bareConstant (n - j))
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (P.cutoffConstant_nonneg j))
      (mul_nonneg P.countConstant_nonneg (P.bareConstant_nonneg (n - j)))
  refine ⟨1 + B, by linarith only [hB], fun t i => ?_⟩
  rw [P.coefficient t]
  have hJoint := jointDerivative_restoredSum_bound (P.retained t) (hR t) (P.cutoff t) (P.bare t)
    i n P.cutoffConstant P.bareConstant P.countConstant P.bareCost P.shapeCost
    P.cutoffConstant_nonneg P.bareConstant_nonneg P.countConstant_nonneg
    (fun a ha => (P.cutoff_profile t a ha).temperate)
    (fun a ha => (P.cutoff_profile t a ha).measurable i)
    (fun a ha => (P.cutoff_profile t a ha).bound i)
    (fun a ha => P.bare_mem t a ha i) (P.retained_card t) (P.bare_square t i)
  obtain ⟨hm, he⟩ := derivativeNorm_of_jointDerivative _ i n hJoint.1
  refine ⟨hm, he.le.trans (hJoint.2.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg (hR t).le _)

/-- Apply the checked interpolation on the entire spectator measure. The
uniform zeroth norm is the norm control of the smooth comparison column. -/
theorem RecoilProduct.first_second_tendsto {I A : Type} {l : Filter I} {R : I → ℝ} {wave : I → X → Wave}
    (P : RecoilProduct (A := A) m R wave) (hR : ∀ t, 0 < R t) (hRt : Tendsto R l atTop)
    (hBase : ∃ B > 0, ∀ᶠ t in l, ∀ i, lpNorm (derivativeNorm (wave t) i 0) 2 m ≤ B) :
    ∀ i, Tendsto (fun t => scaledDerivativeNorm (m := m) (R t) (wave t) i 1) l (𝓝 0) ∧
      Tendsto (fun t => scaledDerivativeNorm (m := m) (R t) (wave t) i 2) l (𝓝 0) := by
  apply first_second_scaledDerivative_tendsto hR hRt (P.bareCost + P.shapeCost) wave _ hBase _
  · intro t i n
    obtain ⟨_, _, h⟩ := P.derivativeNorm_bound hR n
    exact (h t i).1
  · intro n
    obtain ⟨K, hK, h⟩ := P.derivativeNorm_bound hR n
    exact ⟨K, hK, Eventually.of_forall fun t i => (h t i).2⟩

end QG.Scalar.Binding.PressureHardSmoothProduct
