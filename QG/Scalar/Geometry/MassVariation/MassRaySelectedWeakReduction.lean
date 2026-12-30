import QG.Scalar.Geometry.MassVariation.MassRayJointContinuity
import QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Reduce uniform selected-ray value convergence and L³ rate convergence
to strong convergence of the actual weak gradients. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 2048

open private scalarValue_lipschitz_uniform from QG.Scalar.Geometry.MassVariation.MassRayJointContinuity
open private onBranch_full_spatial_jet_bound from QG.Scalar.Geometry.MassVariation.MassRaySpatialJetRecovery
open private lpNorm_six_bound_of_directions from QG.Scalar.Geometry.Dirichlet.AuxSobolev
open private spatialDerivative_sub_smooth from QG.Geometry.Constraints.SmoothLift

private theorem eventually_uniform_of_lipschitz_of_lpNormSix
    {ι : Type*} {l : Filter ι} (F : ι → Function3) (L : ℝ≥0)
    (hlip : ∀ᶠ t in l, LipschitzWith L (F t) ∧ MemLp (F t) 6 volume)
    (hzero : Tendsto (fun t => lpNorm (F t) 6 volume) l (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in l, ∀ x, ‖F t x‖ < ε := by
  intro ε hε
  let r := ε / (2 * ((L : ℝ)+1))
  have hr : 0 < r := div_pos hε (by positivity)
  let m : ℝ≥0∞ := ENNReal.ofReal (ε/2) * volume (Metric.ball (0 : Space3) r) ^ (1/6 : ℝ)
  have hm : 0 < m := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    (ENNReal.rpow_pos (Metric.measure_ball_pos volume (0 : Space3) hr) measure_ball_lt_top.ne).ne'
  have hm' : m ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne).ne
  filter_upwards [hlip, (tendsto_order.mp hzero).2 _ (ENNReal.toReal_pos hm.ne' hm')] with t ht hs x
  by_contra! hx
  have hind (y : Space3) : ‖(Metric.ball x r).indicator (fun _ => ε/2) y‖ ≤ ‖F t y‖ := by
    by_cases hy : y ∈ Metric.ball x r
    · rw [indicator_of_mem hy, Real.norm_of_nonneg (half_pos hε).le]
      have hdist : dist (F t x) (F t y) ≤ ε/2 := by
        refine (ht.1.dist_le_mul x y).trans ?_
        have hy' : dist x y < r := by simpa only [Metric.mem_ball, dist_comm] using hy
        calc
          (L : ℝ) * dist x y ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_left hy'.le L.coe_nonneg
          _ ≤ ((L : ℝ)+1) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
          _ = ε/2 := by dsimp [r]; field_simp
      have hle := norm_le_insert' (F t x) (F t y)
      rw [← dist_eq_norm] at hle
      linarith
    · rw [indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  have hle := eLpNorm_mono (p := 6) (μ := (volume : Measure Space3))
    ((measurable_const.indicator measurableSet_ball).aestronglyMeasurable) hind
  rw [eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet (by norm_num) (by norm_num),
    Measure.addHaar_ball_center, ← ofReal_norm, Real.norm_of_nonneg (half_pos hε).le] at hle
  have hmle : m ≤ eLpNorm (F t) 6 volume := by simpa only [m, ENNReal.toReal_ofNat] using hle
  exact (not_lt_of_ge (by simpa only [toReal_eLpNorm] using ENNReal.toReal_mono ht.2.eLpNorm_ne_top hmle)) hs

private theorem lpNorm_three_sq_le {f : Function3} (h₂ : MemLp f 2 volume) (h₆ : MemLp f 6 volume) :
    lpNorm f 3 volume ^ 2 ≤ lpNorm f 2 volume * lpNorm f 6 volume := by
  let : ENNReal.HolderTriple 2 6 (3/2) := by
    have h : Real.HolderTriple 2 6 (3/2) := by rw [Real.holderTriple_iff]; norm_num
    simpa [ENNReal.ofReal_div_of_pos] using h.ennrealOfReal
  have hr : ((3 / 2 : ℝ≥0∞) * ENNReal.ofReal (↑(2 : ℕ) : ℝ)) = 3 := by
    rw [ENNReal.ofReal_natCast, Nat.cast_ofNat, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  have hs := eLpNorm_norm_rpow (μ := volume) (p := (3/2)) (q := (↑(2 : ℕ) : ℝ))
    f h₂.aestronglyMeasurable (by norm_num)
  rw [hr, ENNReal.rpow_natCast] at hs
  have he : eLpNorm (f*f) (3/2) volume = eLpNorm f 3 volume ^ (2 : ℕ) := by
    have heq : (fun x => ‖f x‖ ^ (↑(2 : ℕ) : ℝ)) = f*f := by
      funext x
      rw [Real.rpow_natCast, Real.norm_eq_abs, sq_abs, Pi.mul_apply, _root_.sq]
    rwa [heq] at hs
  have hprod := spatial_lpNorm_mul (r := 3/2) h₂ h₆
  rwa [← toReal_eLpNorm, he, ENNReal.toReal_pow, toReal_eLpNorm] at hprod

/-- Homogeneous Sobolev and uniform spatial Lipschitz control promote
strong L² convergence of the physical gradients to uniform convergence
of the physical values and strong L³ convergence of the gradients. -/
theorem weakGradient_tendsto_uniform_and_three
    {ι : Type*} {l : Filter ι} (F : ι → Function3) (L : ℝ≥0) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ᶠ t in l, ContDiff ℝ 1 (F t) ∧ LipschitzWith L (F t) ∧ MemLp (F t) 6 volume ∧
      ∀ i : Axis, MemLp (partialD (F t) i) 2 volume ∧ MemLp (partialD (F t) i) 6 volume ∧
        lpNorm (partialD (F t) i) 6 volume ≤ M)
    (hgrad : ∀ i : Axis, Tendsto (fun t => lpNorm (partialD (F t) i) 2 volume) l (𝓝 0)) :
    (∀ ε > (0 : ℝ), ∀ᶠ t in l, ∀ x, ‖F t x‖ < ε) ∧
      ∀ i : Axis, Tendsto (fun t => lpNorm (partialD (F t) i) 3 volume) l (𝓝 0) := by
  constructor
  · apply eventually_uniform_of_lipschitz_of_lpNormSix F L (hF.mono fun _ h => ⟨h.2.1,h.2.2.1⟩)
    have hs : Tendsto (fun t => compactSobolevConstant * ∑ i : Axis, lpNorm (partialD (F t) i) 2 volume)
        l (𝓝 0) := by
      simpa only [Finset.sum_const_zero, mul_zero] using
        (tendsto_finsetSum Finset.univ (fun i _ => hgrad i)).const_mul compactSobolevConstant
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (.of_forall fun _ => lpNorm_nonneg) (hF.mono fun t h =>
        (sobolev_l6_of_memLp h.1 (fun i => (h.2.2.2 i).1) (Or.inr h.2.2.1)).2)
  · intro i
    apply tendsto_order.mpr
    constructor
    · exact fun x hx => .of_forall fun _ => hx.trans_le lpNorm_nonneg
    · intro ε hε
      have hδ : 0 < ε^2/(M+1) := div_pos (sq_pos_of_pos hε) (by linarith)
      filter_upwards [hF, (tendsto_order.mp (hgrad i)).2 _ hδ] with t ht hsmall
      have h := ht.2.2.2 i
      have hh := lpNorm_three_sq_le h.1 h.2.1
      have hsq : lpNorm (partialD (F t) i) 3 volume ^ 2 < ε^2 := by
        refine hh.trans_lt ?_
        calc
          _ ≤ lpNorm (partialD (F t) i) 2 volume * (M+1) :=
            mul_le_mul_of_nonneg_left (h.2.2.trans (by linarith)) lpNorm_nonneg
          _ < ε^2 := (lt_div_iff₀ (by linarith : 0 < M+1)).mp hsmall
      exact (sq_lt_sq₀ lpNorm_nonneg hε.le).mp hsq

/-- At the selected order-six branch, the existing chart envelopes supply
every uniform norm in the convergence argument except strong convergence
of the actual weak gradients. -/
theorem onBranch_value_and_rate_convergence_of_weakGradient
    {y w : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hw : SmoothEnergy w) (hn : xNorm 6 w ≤ 1)
    (q : AuxiliarySlot)
    (hgrad : ∀ i : Axis, Tendsto (fun s : ℝ => lpNorm (partialD
      (auxiliarySlot (solve (y+s • w)) q - auxiliarySlot a q) i) 2 volume) (𝓝 0) (𝓝 0)) :
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x,
      ‖auxiliarySlot (solve (y+s • w)) q x - auxiliarySlot a q x‖ < ε) ∧
      ∀ i : Axis, Tendsto (fun s : ℝ => lpNorm (partialD (auxiliarySlot (solve (y+s • w)) q) i -
        partialD (auxiliarySlot a q) i) 3 volume) (𝓝 0) (𝓝 0) := by
  let H (s : ℝ) := auxiliarySlot (solve (y+s • w)) q
  let I := Metric.ball (0 : ℝ) d
  have hs₀ : (0 : ℝ) ∈ I := Metric.mem_ball_self hd
  have hbase : H 0 = auxiliarySlot a q := by simp [H, hbranch.1]
  have hnear (s) (hs : s ∈ I) : xNorm 6 (y + s • w - y) < d := by
    rw [add_comm y, add_sub_cancel_right, xNorm_smul s (hw 6)]
    have hs' : |s| < d := by simpa only [I, Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg s)).trans_lt (by simpa only [mul_one] using hs')
  have hys (s : ℝ) : SmoothEnergy (y+s • w) := fun m => x_add (hy m) (x_smul s (hw m))
  have hstat (s : ℝ) (hs : s ∈ I) := (hbranch.2 _ (hys s) (hnear s hs)).1
  have hsmooth (s : ℝ) (hs : s ∈ I) (m : ℕ) : ContDiff ℝ m (H s) :=
    ((hstat s hs).regular _ (auxiliarySlot_mem _ q)).1 m
  have hL6 (s : ℝ) (hs : s ∈ I) : MemLp (H s) 6 volume :=
    (hstat s hs).dirichlet _ (auxiliarySlot_mem _ q)
  let C := max (B 0) 0
  obtain ⟨R,hR,hrep⟩ := exists_auxiliary_of_stationary
  let Q := (Fintype.card SmallBranch.AuxCoordinate : ℝ) * C
  have hQ : 0 ≤ Q := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  let S := ‖slot q‖ * (R * Q)
  have hS : 0 ≤ S := mul_nonneg (norm_nonneg (slot q)) (mul_nonneg hR.le hQ)
  obtain ⟨L,hL⟩ := scalarValue_lipschitz_uniform hS
  have hlip (s : ℝ) (hs : s ∈ I) : LipschitzWith L (H s) := by
    have hnorm : SmallBranch.auxNorm (solve (y+s • w)) ≤ Q :=
      (onBranch_auxNorm_le_zeroth_bound hbranch (hys s) (hnear s hs)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
    obtain ⟨p,hp,_,hpn⟩ := hrep (hstat s hs) (R := Q+1)
      ⟨onBranch_memLp_derivative hbranch (hys s) (hnear s hs), by linarith⟩
    have hslot : ‖slot q p‖ ≤ S := ((slot q).le_opNorm p).trans
      (mul_le_mul_of_nonneg_left (hpn.trans (mul_le_mul_of_nonneg_left hnorm hR.le))
        (norm_nonneg (slot q)))
    change LipschitzWith L (auxiliarySlot (solve (y+s • w)) q)
    rw [← hp, auxiliarySlot_realizeAux]
    exact hL (slot q p) hslot
  let F (s : ℝ) := H s - H 0
  have hLipschitz (s : ℝ) (hs : s ∈ I) : LipschitzWith (L+L) (F s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    simp only [F, Pi.sub_apply, dist_eq_norm, NNReal.coe_add, add_mul]
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [dist_eq_norm] using (hlip s hs).dist_le_mul x z
    · simpa only [dist_eq_norm] using (hlip 0 hs₀).dist_le_mul x z
  have hword (s : ℝ) (hs : s ∈ I) (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ 7) :
      MemLp (spatialDerivative (H s) l) 2 volume ∧ lpNorm (spatialDerivative (H s) l) 2 volume ≤ C := by
    have h := onBranch_full_spatial_jet_bound hbranch hy hw hn (hnear s hs) 0 q h₀ hl
    have he : auxiliarySlot (parameterJetAux (fun t => solve (y+t • w)) 0 s) q = H s := by
      funext x
      simp only [parameterJetAux_apply, iteratedDeriv_zero, H]
    rw [he] at h
    exact h
  have hdiff (s : ℝ) (hs : s ∈ I) (l : List Axis) (h₀ : 0 < l.length) (hl : l.length ≤ 7) :
      MemLp (spatialDerivative (F s) l) 2 volume ∧ lpNorm (spatialDerivative (F s) l) 2 volume ≤ C+C := by
    rw [show spatialDerivative (F s) l = spatialDerivative (H s) l - spatialDerivative (H 0) l from
      spatialDerivative_sub_smooth (hsmooth s hs) (hsmooth 0 hs₀) l]
    have ha := hword s hs l h₀ hl
    have hb := hword 0 hs₀ l h₀ hl
    exact ⟨ha.1.sub hb.1, (lpNorm_sub_le (g := spatialDerivative (H 0) l)
      ha.1 (by norm_num)).trans (add_le_add ha.2 hb.2)⟩
  let M := (3 * compactSobolevConstant) * (C+C)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) compactSobolevConstant_nonneg)
    (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have hF : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiff ℝ 1 (F s) ∧ LipschitzWith (L+L) (F s) ∧
      MemLp (F s) 6 volume ∧ ∀ i : Axis, MemLp (partialD (F s) i) 2 volume ∧
        MemLp (partialD (F s) i) 6 volume ∧ lpNorm (partialD (F s) i) 6 volume ≤ M := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with s hs
    have hsm (m : ℕ) : ContDiff ℝ m (F s) := (hsmooth s hs m).sub (hsmooth 0 hs₀ m)
    refine ⟨hsm 1, hLipschitz s hs, (hL6 s hs).sub (hL6 0 hs₀), fun i => ?_⟩
    have h₁ : MemLp (partialD (F s) i) 2 volume := (hdiff s hs [i] (by simp) (by simp)).1
    have h₂ (j : Axis) : MemLp (partialD (partialD (F s) i) j) 2 volume ∧
        lpNorm (partialD (partialD (F s) i) j) 2 volume ≤ C+C :=
      hdiff s hs [j,i] (by simp) (by simp)
    exact ⟨h₁,lpNorm_six_bound_of_directions (partialD_smooth (hsm 2) i) (Or.inl h₁) h₂⟩
  obtain ⟨hu,hG⟩ := weakGradient_tendsto_uniform_and_three F (L+L) hM hF
    (fun i => by simpa only [F, H, hbase] using hgrad i)
  refine ⟨fun ε hε => (hu ε hε).mono fun s hs x => ?_, fun i => ?_⟩
  · simpa only [F, hbase, H, Pi.sub_apply] using hs x
  · apply (hG i).congr'
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with s hs
    have he := spatialDerivative_sub_smooth (hsmooth s hs) (hsmooth 0 hs₀) [i]
    change partialD (F s) i = partialD (H s) i - partialD (H 0) i at he
    simp only [hbase, H, he]

end QG.Scalar.Geometry.Dirichlet
