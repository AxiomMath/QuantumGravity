import QG.Scalar.Fields.Flight.Ward.FlightFrameWardPole
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The radial Taylor coefficients still vanish after taking a time jet. -/

noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff

namespace QG.Scalar.Fields

set_option autoImplicit false

private def wardDirection (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p v

private theorem wardDirection_smooth {m : WithTop ℕ∞} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ (m + 1) f p) (v : ℝ × ℝ) :
    ContDiffAt ℝ m (wardDirection v f) p :=
  (hf.fderiv_right_succ).clm_apply contDiffAt_const

private theorem wardDirection_congr {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : f =ᶠ[𝓝 p] g) (v : ℝ × ℝ) :
    wardDirection v f p = wardDirection v g p := by
  rw [wardDirection, wardDirection, h.fderiv_eq]

private theorem wardDirection_iterate_smooth {m : ℕ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (j : ℕ) (hf : ContDiffAt ℝ ((m + j : ℕ) : WithTop ℕ∞) f p) (v : ℝ × ℝ) :
    ContDiffAt ℝ m ((wardDirection v)^[j] f) p := by
  induction j generalizing m with
  | zero => simpa only [Nat.add_zero, Function.iterate_zero_apply] using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    apply wardDirection_smooth
    simpa only [Nat.cast_succ] using ih (m := m + 1) (by
      simpa only [Nat.succ_add, Nat.add_succ] using hf)

private theorem wardDirection_comm {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (v w : ℝ × ℝ) :
    wardDirection v (wardDirection w f) p = wardDirection w (wardDirection v f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hEval (a b : ℝ × ℝ) :
      wardDirection a (wardDirection b f) p = fderiv ℝ (fderiv ℝ f) p a b := by
    have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const b p)
    simp only [ContinuousLinearMap.comp_zero, zero_add] at h
    change fderiv ℝ (fun q => fderiv ℝ f q b) p a = _
    rw [h.fderiv]
    rfl
  rw [hEval, hEval]
  exact hf.isSymmSndFDerivAt (by simp) v w

private theorem wardDirection_iterate_comm {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (k : ℕ) (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f p) (v w : ℝ × ℝ) :
    wardDirection v ((wardDirection w)^[k] f) p =
      (wardDirection w)^[k] (wardDirection v f) p := by
  induction k generalizing p with
  | zero => simp only [Function.iterate_zero_apply]
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have hJet : ContDiffAt ℝ 2 ((wardDirection w)^[k] f) p :=
      wardDirection_iterate_smooth k (m := 2) (by
        simpa only [Nat.succ_add, Nat.zero_add, Nat.add_succ] using hf) w
    rw [wardDirection_comm hJet]
    apply wardDirection_congr
    have hLower : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f p :=
      hf.of_le (by exact_mod_cast Nat.le_succ (k + 1))
    filter_upwards [hLower.eventually (fun h => ENat.natCast_ne_top _ (WithTop.coe_eq_coe.mp h))] with q hq
    exact ih hq

private theorem wardDirection_iterates_comm {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (j k : ℕ) (hf : ContDiffAt ℝ ((j + k : ℕ) : WithTop ℕ∞) f p) (v w : ℝ × ℝ) :
    (wardDirection v)^[j] ((wardDirection w)^[k] f) p =
      (wardDirection w)^[k] ((wardDirection v)^[j] f) p := by
  induction j generalizing p with
  | zero => simp only [Function.iterate_zero_apply]
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    calc
      wardDirection v ((wardDirection v)^[j] ((wardDirection w)^[k] f)) p =
          wardDirection v ((wardDirection w)^[k] ((wardDirection v)^[j] f)) p := by
        apply wardDirection_congr
        have hLower : ContDiffAt ℝ ((j + k : ℕ) : WithTop ℕ∞) f p :=
          hf.of_le (by exact_mod_cast Nat.add_le_add_right (Nat.le_succ j) k)
        filter_upwards [hLower.eventually (fun h => ENat.natCast_ne_top _ (WithTop.coe_eq_coe.mp h))] with q hq
        exact ih hq
      _ = _ :=
        wardDirection_iterate_comm k
          (wardDirection_iterate_smooth j (m := k + 1) (by
            simpa only [Nat.succ_add, Nat.add_succ, Nat.add_comm j k] using hf) v) v w

private theorem ward_iteratedDeriv_line {f : ℝ × ℝ → ℝ} {a v : ℝ × ℝ} {s : ℝ}
    (j : ℕ) (hf : ContDiffAt ℝ j f (a + s • v)) :
    iteratedDeriv j (fun r : ℝ => f (a + r • v)) s =
      (wardDirection v)^[j] f (a + s • v) := by
  induction j generalizing f with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero_apply]
  | succ j ih =>
    have hOne : ContDiffAt ℝ 1 f (a + s • v) :=
      hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
    have hLine : ContinuousAt (fun r : ℝ => a + r • v) s :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hEq : deriv (fun r : ℝ => f (a + r • v)) =ᶠ[𝓝 s]
        fun r : ℝ => wardDirection v f (a + r • v) := by
      filter_upwards [hLine.tendsto.eventually (hOne.eventually (by simp))] with r hr
      have hParam : HasDerivAt (fun q : ℝ => a + q • v) v r := by
        simpa using ((hasDerivAt_id r).smul_const v).const_add a
      exact ((hr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hParam).deriv
    have hDerivEq :
        iteratedDeriv j (deriv (fun r : ℝ => f (a + r • v))) s =
          iteratedDeriv j (fun r : ℝ => wardDirection v f (a + r • v)) s := by
      simp only [iteratedDeriv_eq_iteratedFDeriv, (hEq.iteratedFDeriv ℝ j).eq_of_nhds]
    rw [iteratedDeriv_succ', hDerivEq, Function.iterate_succ_apply]
    exact ih (wardDirection_smooth (by simpa only [Nat.cast_succ] using hf) v)

private theorem ward_iteratedDeriv_time {f : ℝ × ℝ → ℝ} {u r : ℝ}
    (j : ℕ) (hf : ContDiffAt ℝ j f (u,r)) :
    iteratedDeriv j (fun q => f (q,r)) u =
      (wardDirection (1,0))^[j] f (u,r) := by
  simpa using ward_iteratedDeriv_line (a := (0,r)) (v := (1,0)) j (by simpa using hf)

private theorem ward_iteratedDeriv_radius {f : ℝ × ℝ → ℝ} {u r : ℝ}
    (j : ℕ) (hf : ContDiffAt ℝ j f (u,r)) :
    iteratedDeriv j (fun q => f (u,q)) r =
      (wardDirection (0,1))^[j] f (u,r) := by
  simpa using ward_iteratedDeriv_line (a := (u,0)) (v := (0,1)) j (by simpa using hf)

-- Extract each Taylor coefficient from the right-sided bound at zero.
private theorem ward_lower_jet_zero {n : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ n g 0)
    (haxis : ∃ M : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), |g r| ≤ M*r^n) :
    ∀ j < n, iteratedDeriv j g 0 = 0 := by
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hg.eventually (by simp))
  let S := Metric.ball (0 : ℝ) δ
  have h0 : 0 ∈ S := Metric.mem_ball_self hδ
  have hOn : ContDiffOn ℝ n g S := fun r hr => (show ContDiffAt ℝ n g r from hBall hr).contDiffWithinAt
  have hFilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[S] (0 : ℝ) := by
    rw [Metric.isOpen_ball.nhdsWithin_eq h0]
    exact nhdsWithin_le_nhds
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  have hBig : g =O[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ n := by
    obtain ⟨M, hM⟩ := haxis
    apply IsBigO.of_bound M
    filter_upwards [hM, hPos] with r hr hr0
    simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hr0 n)] using hr
  have hZero : ∀ j < n, iteratedDerivWithin j g S 0 = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      let d := (j.factorial : ℝ)⁻¹ • iteratedDerivWithin j g S 0
      have hPoly (r : ℝ) : taylorWithinEval g j S 0 r = r ^ j • d := by
        rw [taylor_within_apply, Finset.sum_range_succ]
        rw [Finset.sum_eq_zero (fun i hi =>
          by rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).trans hj), smul_zero])]
        simp only [zero_add, sub_zero, d, smul_smul, mul_comm]
      have hTaylor := (taylor_isLittleO (n := j) (convex_ball 0 δ) h0
        (hOn.of_le (by exact_mod_cast hj.le))).mono hFilter
      have hSmall : g =o[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ j :=
        hBig.trans_isLittleO ((isLittleO_pow_pow (𝕜 := ℝ) hj).mono nhdsWithin_le_nhds)
      have hPolySmall : taylorWithinEval g j S 0 =o[𝓝[>] (0 : ℝ)] fun r : ℝ => r ^ j :=
        (hTaylor.congr_right fun r => by rw [sub_zero]).congr_of_sub.mp hSmall
      have hScale : (fun r : ℝ => (r ^ j)⁻¹ • taylorWithinEval g j S 0 r)
          =ᶠ[𝓝[>] (0 : ℝ)] fun _ => d := by
        filter_upwards [hPos] with r hr
        rw [hPoly, smul_smul, inv_mul_cancel₀ (pow_ne_zero j hr.ne'), one_smul]
      have hd : d = 0 :=
        tendsto_nhds_unique tendsto_const_nhds (hPolySmall.tendsto_inv_smul_nhds_zero.congr' hScale)
      exact (smul_eq_zero.mp hd).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
  intro j hj
  exact (iteratedDerivWithin_of_isOpen (n := j) Metric.isOpen_ball h0).symm.trans (hZero j hj)

theorem flight_frame_ward_taylor {n : ℕ} {f : ℝ × ℝ → ℝ} {t x C : ℝ} (k : ℕ)
    (hx : 0 < x) (hC : 0 ≤ C)
    (hf : ∀ s ∈ Icc 0 x, ContDiffAt ℝ ∞ f (t,s))
    (hbound : ∀ s ∈ Icc 0 x,
      |iteratedDeriv n (fun r => iteratedDeriv k (fun u => f (u,r)) t) s| ≤ C)
    (haxis : ∀ᶠ u in 𝓝 t, ∃ M : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), |f (u,r)| ≤ M*r^n) :
    |iteratedDeriv k (fun u => f (u,x)) t| ≤ C*x^n := by
  let g (s : ℝ) := iteratedDeriv k (fun u => f (u,s)) t
  let G := (wardDirection (1,0))^[k] f
  have h0 : 0 ∈ Icc 0 x := ⟨le_rfl, hx.le⟩
  have hgEq (s : ℝ) (hs : s ∈ Icc 0 x) :
      g =ᶠ[𝓝 s] fun r => G (t,r) := by
    have hLine : ContinuousAt (fun r : ℝ => (t,r)) s := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hLine.tendsto.eventually (((contDiffAt_infty.mp (hf s hs)) k).eventually
      (by simp))] with r hr
    exact ward_iteratedDeriv_time k hr
  have hg (s : ℝ) (hs : s ∈ Icc 0 x) : ContDiffAt ℝ n g s := by
    have hG : ContDiffAt ℝ n G (t,s) :=
      wardDirection_iterate_smooth k ((contDiffAt_infty.mp (hf s hs)) (n+k)) (1,0)
    exact (hG.comp s (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq (hgEq s hs)
  have hgZero (j : ℕ) (hj : j < n) : iteratedDeriv j g 0 = 0 := by
    let H := (wardDirection (0,1))^[j] f
    have hAxisLine : ContinuousAt (fun u : ℝ => (u,(0:ℝ))) t :=
      continuousAt_id.prodMk continuousAt_const
    have hAxisJet : (fun u => H (u,0)) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      have hFinite := (contDiffAt_infty.mp (hf 0 h0)) n
      filter_upwards [haxis, hAxisLine.tendsto.eventually (hFinite.eventually (by simp))]
        with u hu huDiff
      have hSlice : ContDiffAt ℝ n (fun r : ℝ => f (u,r)) 0 :=
        huDiff.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
      change (wardDirection (0,1))^[j] f (u,0) = 0
      rw [← ward_iteratedDeriv_radius j (huDiff.of_le (by exact_mod_cast hj.le))]
      exact ward_lower_jet_zero hSlice hu j hj
    have hTimeZero : iteratedDeriv k (fun u => H (u,0)) t = 0 := by
      have hEq := (hAxisJet.iteratedFDeriv ℝ k).eq_of_nhds
      rw [iteratedDeriv_eq_iteratedFDeriv, hEq, ← iteratedDeriv_eq_iteratedFDeriv]
      simp
    have hFinite := (contDiffAt_infty.mp (hf 0 h0)) (j+k)
    have hG : ContDiffAt ℝ j G (t,0) := wardDirection_iterate_smooth k hFinite (1,0)
    have hH : ContDiffAt ℝ k H (t,0) :=
      wardDirection_iterate_smooth j (by simpa only [Nat.add_comm k j] using hFinite) (0,1)
    have hEq : iteratedDeriv j g 0 = iteratedDeriv j (fun r => G (t,r)) 0 := by
      simp only [iteratedDeriv_eq_iteratedFDeriv, ((hgEq 0 h0).iteratedFDeriv ℝ j).eq_of_nhds]
    rw [hEq, ward_iteratedDeriv_radius j hG]
    change (wardDirection (0,1))^[j] ((wardDirection (1,0))^[k] f) (t,0) = 0
    rw [wardDirection_iterates_comm j k hFinite, ← ward_iteratedDeriv_time k hH]
    exact hTimeZero
  have hxI : x ∈ Icc 0 x := ⟨hx.le, le_rfl⟩
  change |g x| ≤ C * x ^ n
  cases n with
  | zero => simpa only [g, iteratedDeriv_zero, pow_zero, mul_one] using hbound x hxI
  | succ N =>
    have hOn : ContDiffOn ℝ (N + 1 : ℕ) g (Icc 0 x) :=
      fun s hs => (hg s hs).contDiffWithinAt
    have hPoly : taylorWithinEval g N (Icc 0 x) 0 x = 0 := by
      rw [taylor_within_apply]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx)
        ((hg 0 h0).of_le (by exact_mod_cast hj'.le)) h0, hgZero j hj', smul_zero]
    have hRem := taylor_mean_remainder_bound hx.le hOn hxI fun s hs => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx) (hg s hs) hs]
      simpa only [Real.norm_eq_abs, g] using hbound s hs
    rw [hPoly, sub_zero, sub_zero] at hRem
    refine hRem.trans (div_le_self (mul_nonneg hC (pow_nonneg hx.le _)) ?_)
    exact_mod_cast (Nat.factorial_pos N : 1 ≤ N.factorial)

end QG.Scalar.Fields
