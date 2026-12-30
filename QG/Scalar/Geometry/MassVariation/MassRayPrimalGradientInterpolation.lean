import QG.Scalar.Geometry.MassVariation.MassRaySelectedGradientLocal
import QG.Scalar.Geometry.MassVariation.MassRayJetIntegrability

/-! Uniform values imply strong spatial L³ convergence of first rates
on the selected ray, using the branch's common order-six envelope. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 750000

open private spatial_line_hasDerivAt from QG.Scalar.Geometry.MassVariation.MassRayJetIntegrability
open private onBranch_full_spatial_jet_bound from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery
open private scalarValue_lipschitz_uniform from QG.Scalar.Geometry.MassVariation.MassRayJointContinuity
open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift

private theorem norm_partialD_le_of_uniform_of_lipschitz
    {f : Function3} (hf : Differentiable ℝ f) (i : Axis) {L : ℝ≥0}
    (hL : LipschitzWith L (partialD f i)) {M r : ℝ} (hr : 0 < r) (hM : ∀ x, ‖f x‖ ≤ M)
    (x : Space3) : ‖partialD f i x‖ ≤ (L : ℝ) * r + (M+M)/r := by
  let R (s : ℝ) := f (x+s • axis i) - s * partialD f i x
  let D (s : ℝ) := partialD f i (x+s • axis i) - partialD f i x
  have hD (s : ℝ) (hs : s ∈ Icc 0 r) : HasDerivWithinAt R (D s) (Icc 0 r) s := by
    change HasDerivWithinAt ((fun t => f (x+t • axis i)) - (fun t => t * partialD f i x))
      (D s) (Icc 0 r) s
    simpa only [D,one_mul] using ((spatial_line_hasDerivAt hf i x s).sub
      ((hasDerivAt_id' s).mul_const (partialD f i x))).hasDerivWithinAt
  have hB (s : ℝ) (hs : s ∈ Icc 0 r) : ‖D s‖ ≤ (L : ℝ) * r := by
    have h := hL.dist_le_mul (x+s • axis i) x
    have he : dist (x+s • axis i) x = s := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        show ‖axis i‖ = 1 by simp [axis,EuclideanSpace.single,PiLp.norm_single],
        mul_one, Real.norm_of_nonneg hs.1]
    rw [dist_eq_norm,he] at h
    exact h.trans (mul_le_mul_of_nonneg_left hs.2 L.coe_nonneg)
  have h := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hB (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le)
  simp only [R,zero_smul,add_zero,zero_mul,sub_zero,Real.norm_of_nonneg hr.le] at h
  have he : r * partialD f i x = (f (x+r • axis i)-f x) -
      (f (x+r • axis i) - r * partialD f i x - f x) := by ring
  have hq : ‖r * partialD f i x‖ ≤ (M+M) + (L : ℝ) * r * r := by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) h)
  rw [norm_mul,Real.norm_of_nonneg hr.le,mul_comm r] at hq
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul,div_mul_cancel₀ _ hr.ne']
  exact hq.trans (le_of_eq (add_comm _ _))

private theorem lpNorm_three_cube_le_of_sup {g : Function3} (h₂ : MemLp g 2 volume)
    (h₃ : MemLp g 3 volume) {M C : ℝ} (hM : 0 ≤ M)
    (hg : ∀ x, ‖g x‖ ≤ M) (hB : lpNorm g 2 volume ≤ C) :
    lpNorm g 3 volume ^ (3 : ℕ) ≤ M * C^2 := by
  have hpow (n : ℕ) (hn : n ≠ 0) :
      lpNorm g (n : ℝ≥0∞) volume ^ n = ∫ x, ‖g x‖ ^ n := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hn) (by simp) h₂.aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
    let T := ∫ x, ‖g x‖ ^ n
    have hT : 0 ≤ T := integral_nonneg fun x => pow_nonneg (norm_nonneg _) _
    change (T ^ (↑n : ℝ)⁻¹) ^ n = T
    rw [← Real.rpow_mul_natCast hT, inv_mul_cancel₀ (by exact_mod_cast hn), Real.rpow_one]
  have hi₂ := h₂.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hi₃ := h₃.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
  have he₂ : lpNorm g 2 volume ^ (2 : ℕ) = ∫ x, ‖g x‖ ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using hpow 2 (by decide)
  have he₃ : lpNorm g 3 volume ^ (3 : ℕ) = ∫ x, ‖g x‖ ^ (3 : ℕ) := by
    simpa only [Nat.cast_ofNat] using hpow 3 (by decide)
  rw [he₃]
  calc
    (∫ x, ‖g x‖ ^ (3 : ℕ)) ≤ ∫ x, M * ‖g x‖ ^ (2 : ℕ) := by
      refine integral_mono hi₃ (hi₂.const_mul M) (fun x => ?_)
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg x) (sq_nonneg _)
    _ = M * lpNorm g 2 volume ^ (2 : ℕ) := by
      rw [integral_const_mul, he₂]
    _ ≤ M * C^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hB _) hM

/-- For a normalized selected ray, the physical spatial L³ gradient
differences tend to zero if the physical values converge uniformly.
The constants use only the order-six branch envelope and the spatial
Lebesgue Dirichlet representatives. -/
theorem onBranch_gradient_three_tendsto_of_uniform_values
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    (q : AuxiliarySlot)
    (hvalue : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (solve (y+s • w)) q x - auxiliarySlot a q x‖ < ε)
    (i : Axis) :
    Tendsto (fun s : ℝ => lpNorm
      (partialD (auxiliarySlot (solve (y+s • w)) q) i - partialD (auxiliarySlot a q) i) 3 volume)
      (𝓝 0) (𝓝 0) := by
  let F (s : ℝ) := auxiliarySlot (solve (y+s • w)) q
  let I := Metric.ball (0 : ℝ) d
  have h₀ : (0 : ℝ) ∈ I := Metric.mem_ball_self hd
  have hF₀ : F 0 = auxiliarySlot a q := by simp [F,hbranch.1]
  have hnear (s : ℝ) (hs : s ∈ I) : xNorm 6 (y+s • w-y) < d := by
    rw [add_comm y,add_sub_cancel_right,xNorm_smul s (hw 6)]
    have hs' : |s| < d := by simpa only [I,Metric.mem_ball,Real.dist_eq,sub_zero] using hs
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt (by simpa only [mul_one] using hs')
  have hY (s : ℝ) : SmoothEnergy (y+s • w) := fun n => x_add (hy n) (x_smul s (hw n))
  have hstat (s : ℝ) (hs : s ∈ I) := (hbranch.2 _ (hY s) (hnear s hs)).1
  have hsm (s : ℝ) (hs : s ∈ I) (m : ℕ) : ContDiff ℝ m (F s) :=
    ((hstat s hs).regular _ (auxiliarySlot_mem _ q)).1 m
  let C := max (B 0) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hW (s : ℝ) (hs : s ∈ I) (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ 7) :
      MemLp (spatialDerivative (F s) l) 2 volume ∧ lpNorm (spatialDerivative (F s) l) 2 volume ≤ C := by
    have he : auxiliarySlot (parameterJetAux (fun t => solve (y+t • w)) 0 s) q = F s :=
      funext fun x => by simp only [parameterJetAux_apply,iteratedDeriv_zero,F]
    exact he ▸ onBranch_full_spatial_jet_bound hbranch hy hw hn (hnear s hs) 0 q h₀ hl
  let M := (Fintype.card (Orders 6) : ℝ) * (Fintype.card (Axis × Axis) : ℝ) * C
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hrep (s : ℝ) (hs : s ∈ I) : ∃ u : ScalarCompletion 6, ‖u‖ ≤ M ∧
      ∀ x, dirichletValue 4 u x = F s x :=
    exists_dirichletValue_of_spatial_jets 4 (F s) (hsm s hs)
      ((hstat s hs).dirichlet _ (auxiliarySlot_mem _ q)) hC (hW s hs)
  let R := dirichletForget (by decide : 2 ≤ 5) ∘L dirichletDeriv 5 i
  obtain ⟨L,hL⟩ := scalarValue_lipschitz_uniform (mul_nonneg (norm_nonneg R) hM)
  have hLip (s : ℝ) (hs : s ∈ I) : LipschitzWith L (partialD (F s) i) := by
    obtain ⟨u,hu,he⟩ := hrep s hs
    rw [← funext he,dirichletValue_partialD]
    exact hL (R u) ((R.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg R)))
  let G (s : ℝ) := partialD (F s) i - partialD (F 0) i
  have hG (s : ℝ) (hs : s ∈ I) : G s = partialD (F s-F 0) i :=
    (spatialDerivative_sub_smooth (hsm s hs) (hsm 0 h₀) [i]).symm
  have hLipG (s : ℝ) (hs : s ∈ I) : LipschitzWith (L+L) (G s) :=
    (hLip s hs).sub (hLip 0 h₀)
  have hTwo (s : ℝ) (hs : s ∈ I) : MemLp (G s) 2 volume ∧ lpNorm (G s) 2 volume ≤ C+C := by
    have H := hW s hs [i] (by simp) (by simp)
    have H₀ := hW 0 h₀ [i] (by simp) (by simp)
    exact ⟨H.1.sub H₀.1,(lpNorm_sub_le (g := partialD (F 0) i) H.1
      (by norm_num)).trans (add_le_add H.2 H₀.2)⟩
  have hThree (s : ℝ) (hs : s ∈ I) : MemLp (G s) 3 volume := by
    obtain ⟨_,_,hL3⟩ := auxField_pointwise_l3_auxNorm
    have hb (r : ℝ) (hr : r ∈ I) : SmallBranch.smallAux (SmallBranch.auxNorm (solve (y+r • w))+1)
        (solve (y+r • w)) :=
      ⟨onBranch_memLp_derivative hbranch (hY r) (hnear r hr),lt_add_one _⟩
    exact ((hL3 (hstat s hs) (hb s hs) _ (auxiliarySlot_mem _ q)).2 i).1.sub
      ((hL3 (hstat 0 h₀) (hb 0 h₀) _ (auxiliarySlot_mem _ q)).2 i).1
  rw [← hF₀]
  change Tendsto (fun s => lpNorm (G s) 3 volume) (𝓝 0) (𝓝 0)
  refine tendsto_order.mpr ⟨fun e he => .of_forall (fun _ => he.trans_le lpNorm_nonneg),fun ε hε => ?_⟩
  let e := ε^3 / ((C+C)^2+1)
  have he : 0 < e := div_pos (by positivity) (by positivity)
  let L' : ℝ := ↑(L+L)
  have hL' : 0 ≤ L' := (L+L).coe_nonneg
  let r := e/(4*(L'+1))
  have hr : 0 < r := div_pos he (by positivity)
  let η := e*r/8
  have hη : 0 < η := by dsimp only [η]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd,hvalue η hη] with s hs hv
  have hsupp (x : Space3) : ‖G s x‖ ≤ e/2 := by
    have htest := norm_partialD_le_of_uniform_of_lipschitz
      (((hsm s hs 1).sub (hsm 0 h₀ 1)).differentiable one_ne_zero) i
      (hG s hs ▸ hLipG s hs) hr (fun x => by simpa only [Pi.sub_apply,hF₀] using (hv x).le) x
    change ‖partialD (F s-F 0) i x‖ ≤ L' * r + (η+η)/r at htest
    rw [← hG s hs] at htest
    have hR : L' * r ≤ e/4 := by
      dsimp only [r]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 4*(L'+1))).mpr
      nlinarith only [he]
    have hηr : (η + η)/r = e/4 := by dsimp only [η]; field_simp; ring
    linarith only [htest,hR,hηr]
  have hcube := lpNorm_three_cube_le_of_sup (hTwo s hs).1 (hThree s hs) (half_pos he).le
    hsupp (hTwo s hs).2
  have hbound : e/2 * (C+C)^2 < ε^3 := by
    have heq : e * ((C+C)^2+1) = ε^3 := div_mul_cancel₀ _ (by positivity)
    nlinarith only [he,heq,mul_nonneg he.le (sq_nonneg (C+C))]
  by_contra! hnε
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hnε 3)) (hcube.trans_lt hbound)

end QG.Scalar.Geometry.Dirichlet
