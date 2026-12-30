import QG.Scalar.Scattering.LateTime.Groups.LateGroupBuffer
import QG.Scalar.Scattering.LateTime.Groups.LateGroupDerivative

/-! Uniform quadratic linearization of a nonconstant grouped frequency. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private lateGroupActive_left lateGroupLine_active_total
  from QG.Scalar.Scattering.LateTime.Groups.LateGroupDerivative
open private late_shell_energy_sq from QG.Scalar.Scattering.LateTime.Groups.LateShellJet

private theorem late_group_active_energy_le {m n : ℕ} {k : Shell (m+n)} (hk : ‖k‖ ≤ 1) :
    lateGroupEnergy (lateGroupActive m n) k ≤ (m : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ lateGroupActive m n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => (norm_le_pi_norm k i).trans hk
    _ = _ := by simp [lateGroupActive]

private theorem late_group_energy_growth (ϑ : Cutoff) (v : Space3) {y s : ℝ} (hs : s ≤ y+1) :
    (momentumAt ϑ v s).1 ≤ Real.exp 1 * (momentumAt ϑ v y).1 := by
  let E := fun z => (momentumAt ϑ v z).1
  let M := massAt ϑ
  let A := Real.exp 1
  have hA : 1 ≤ A := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
  have hM : M s ≤ A * M y := by
    calc
      M s = Real.exp (s-y) * M y := by
        dsimp only [M, massAt]
        have hs' : Real.exp s = Real.exp (s-y) * Real.exp y := by
          rw [← Real.exp_add, sub_add_cancel]
        rw [hs']
        ring
      _ ≤ A * M y :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (massAt_pos ϑ y).le
  have hE (r : ℝ) : 0 < E r := (norm_nonneg v).trans_lt (momentumAt_future ϑ v r)
  change E s ≤ A * E y
  apply (sq_le_sq₀ (hE s).le (mul_nonneg (zero_le_one.trans hA) (hE y).le)).1
  have hA₂ : 1 ≤ A^2 := by simpa using (sq_le_sq₀ zero_le_one (zero_le_one.trans hA)).2 hA
  rw [late_shell_energy_sq ϑ v s, mul_pow, late_shell_energy_sq ϑ v y, mul_add]
  refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) hA₂) ?_
  simpa only [mul_pow] using ((sq_le_sq₀ (massAt_pos ϑ s).le
    (mul_nonneg (zero_le_one.trans hA) (massAt_pos ϑ y).le)).2 hM)

theorem late_group_line_motion (c : Constants) (ϑ : Cutoff) {m n : ℕ}
    (z : Shell n) (v : Space3) {q : Shell m} (hq : total q = (1,0)) {y u : ℝ}
    (hu : |u| ≤ 1) (hy : ‖lateGroupLine c ϑ z v q y‖ ≤ 1) :
    ‖lateGroupLine c ϑ z v q (y+u) - lateGroupLine c ϑ z v q y‖ ≤
      2 * Real.exp 1 * (m : ℝ) * |u| := by
  let C := 2 * Real.exp 1 * (m : ℝ)
  let p := fun s => shellAt q (massAt ϑ s) (momentumAt ϑ v s)
  let E := fun s => (momentumAt ϑ v s).1
  have hc : 0 ≤ c.hbar⁻¹ := inv_nonneg.mpr c.quantum.le
  have hBase : c.hbar⁻¹ * E y ≤ (m : ℝ) := by
    rw [← (lateGroupLine_active_total c ϑ z v hq y).2]
    exact late_group_active_energy_le hy
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · let f := fun s => c.hbar⁻¹ • p s i
    have hd (s : ℝ) : HasDerivAt f (c.hbar⁻¹ • deriv (fun r => p r i) s) s := by
      have hs : DifferentiableAt ℝ (fun r => p r i) s := (late_group_leg ϑ v q i s).differentiableAt
      change HasDerivAt (c.hbar⁻¹ • (fun r => p r i)) _ s
      exact hs.hasDerivAt.const_smul c.hbar⁻¹
    have hbound (s : ℝ) (hs : s ∈ Icc (y-1) (y+1)) : ‖deriv f s‖ ≤ C := by
      have htotal : (∑ j, ‖p s j‖) = E s := by
        simpa only [total, Prod.fst_sum, nullVec] using
          congrArg Prod.fst (total_shellAt_momentumAt ϑ q hq v s)
      have hleg : ‖p s i‖ ≤ E s := by
        rw [← htotal]
        exact Finset.single_le_sum (fun j _ => norm_nonneg (p s j)) (Finset.mem_univ i)
      rw [(hd s).deriv, norm_smul, Real.norm_of_nonneg hc]
      calc
        _ ≤ c.hbar⁻¹ * (2 * ‖p s i‖) :=
          mul_le_mul_of_nonneg_left (late_group_speed ϑ v q i s) hc
        _ ≤ c.hbar⁻¹ * (2 * (Real.exp 1 * E y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hleg.trans (late_group_energy_growth ϑ v hs.2)) two_pos.le) hc
        _ = (2 * Real.exp 1) * (c.hbar⁻¹ * E y) := by ring
        _ ≤ C := mul_le_mul_of_nonneg_left hBase (by positivity)
    have hyI : y ∈ Icc (y-1) (y+1) := ⟨by linarith, by linarith⟩
    have huI : y+u ∈ Icc (y-1) (y+1) := ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
    have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hd s).differentiableAt) hbound (convex_Icc _ _) hyI huI
    simpa only [Pi.sub_apply, lateGroupLine, Fin.append_left, Pi.smul_apply, f, p, C,
      Real.norm_eq_abs, add_sub_cancel_left] using hmean
  · simp only [Pi.sub_apply, lateGroupLine, Fin.append_right, sub_self, norm_zero]
    positivity

private theorem late_group_small_power {ε C : ℝ} (he : 0 ≤ ε) (he₁ : ε ≤ 1)
    (hC : 0 ≤ C) (hCe : C*ε ≤ 1) {a r : ℕ} (har : a+1 ≤ r) :
    C*ε^r ≤ ε^a := calc
  _ ≤ C*ε^(a+1) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he he₁ har) hC
  _ = (C*ε)*ε^a := by rw [pow_succ]; ring
  _ ≤ ε^a := mul_le_of_le_one_left (pow_nonneg he _) hCe

theorem late_group_taylor (m n : ℕ) :
    ∃ r : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (c : Constants) (ϑ : Cutoff) (z : Shell n)
      (v : Space3) (q : Shell m), total q = (1,0) →
      ∀ π : SignedPhasePartition (m+n), FieldMany π →
      (∀ a ∈ π, ¬ lateGroupActive m n ⊆ a.1) → ∀ y : ℝ,
      let L := lateGroupLine c ϑ z v q
      ‖L y‖ ≤ 1 → LateGroupGood (lateGroupActive m n) π ε (L y) →
      ∃ b : ℝ, ε^r ≤ |b| ∧ ∀ u : ℝ, |u| ≤ ε^r →
        |lateGroupFrequency π (L (y+u)) - lateGroupFrequency π (L y) - b*u| ≤ |u|^2/ε^r := by
  classical
  let I := lateGroupActive m n
  let S (ε : ℝ) : Set (Shell (m+n)) :=
    {k | ‖k‖ ≤ 1 ∧ LateGroupRegular ε k ∧ ε ≤ lateGroupEnergy I k}
  let F (π : {π : SignedPhasePartition (m+n) // IsSignedPhasePartition π}) (_ : ℝ) :=
    lateGroupSlope I π.1
  have hLocal : LateLocal S (fun _ k => k) :=
    LateLocal.input (M := 1) fun _ _ hk => hk.1
  have hSlope (π : {π : SignedPhasePartition (m+n) // IsSignedPhasePartition π}) :
      LateLocal S (F π) :=
    hLocal.group_slope I π.1
      (fun a ha => LateFloor.parameter.mono fun _ _ hk => hk.2.1.1 a.1 (π.2.1 a ha))
      (LateFloor.parameter.mono fun _ _ hk => hk.2.2)
  obtain ⟨d, hd⟩ := late_local_uniform hSlope
  obtain ⟨a, ha⟩ := late_group_buffer (m+n)
  let C := 2 * Real.exp 1 * (m : ℝ)
  let D := C + 4 * (m : ℝ) + 1
  let r := max a d + 5
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨r, ?_⟩
  filter_upwards [hd d le_rfl, ha, Ioc_mem_nhdsGT one_pos,
    Ioc_mem_nhdsGT (inv_pos.mpr hD)] with ε hsec hbuffer he heD
  intro c ϑ z v q hq π hπ hsep y L hy hg
  have he₀ : 0 < ε := he.1
  have hDε : D*ε ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left heD.2 hD.le
    simpa only [mul_inv_cancel₀ hD.ne'] using hh
  have hCD : C ≤ D := by dsimp only [D]; linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hCe : C*ε ≤ 1 := (mul_le_mul_of_nonneg_right hCD he₀.le).trans hDε
  have hmε : (4 * (m : ℝ))*ε ≤ 1 := by
    have hMD : 4 * (m : ℝ) ≤ D := by dsimp only [D]; linarith only [hC]
    exact (mul_le_mul_of_nonneg_right hMD he₀.le).trans hDε
  have hCa : C*ε^r ≤ ε^a :=
    late_group_small_power he₀.le he.2 hC hCe (by dsimp [r]; omega)
  have hCd : C*ε^r ≤ ε^d :=
    late_group_small_power he₀.le he.2 hC hCe (by dsimp [r]; omega)
  obtain ⟨g, hp, _, _⟩ := hπ
  have hI : I.Nonempty := by
    have hm : 0 < m := by
      by_contra! hm
      have hm0 : m = 0 := by omega
      subst m
      have hh := congrArg Prod.fst hq
      norm_num [total] at hh
    let i : Fin m := ⟨0, hm⟩
    exact ⟨i.castAdd n, lateGroupActive_left i⟩
  have hEnergy : ε ≤ lateGroupEnergy I (L y) := (hg.1.1 I hI).trans (norm_sum_le I (L y))
  have hEnergy₀ := he₀.trans_le hEnergy
  have hx : L y ∈ S ε := ⟨hy, hg.1, hEnergy⟩
  let b := lateGroupSlope I π (L y)
  have hb : ε^5 ≤ |b| := by
    dsimp only [b, lateGroupSlope]
    rw [abs_div, abs_of_pos hEnergy₀]
    apply (le_div_iff₀ hEnergy₀).2
    calc
      _ ≤ ε^5 * (m : ℝ) := mul_le_mul_of_nonneg_left (late_group_active_energy_le hy) (by positivity)
      _ = ε^4 * (ε * (m : ℝ)) := by ring
      _ ≤ ε^4 * (1/4) := mul_le_mul_of_nonneg_left (by nlinarith only [hmε]) (by positivity)
      _ = ε^4/4 := by ring
      _ ≤ _ := hg.2 hsep
  have hr₁ : ε^r ≤ 1 := pow_le_one₀ he₀.le he.2
  refine ⟨b, (pow_le_pow_of_le_one he₀.le he.2 (by dsimp [r]; omega : 5 ≤ r)).trans hb, ?_⟩
  intro u hu
  let G := fun s => lateGroupFrequency π (L s) - b*(s-y)
  have hMotion (s : ℝ) (hs : s ∈ uIcc y (y+u)) : ‖L s - L y‖ ≤ C * |s-y| := by
    have hsabs : |s-y| ≤ |u| := by
      simpa only [add_sub_cancel_left] using abs_sub_left_of_mem_uIcc hs
    have hs' : y + (s-y) = s := by ring
    simpa only [hs', C] using
      late_group_line_motion c ϑ z v hq (hsabs.trans (hu.trans hr₁)) hy
  have hNear (s : ℝ) (hs : s ∈ uIcc y (y+u)) : ‖L s - L y‖ ≤ C*ε^r := by
    have hsabs : |s-y| ≤ |u| := by
      simpa only [add_sub_cancel_left] using abs_sub_left_of_mem_uIcc hs
    exact (hMotion s hs).trans (mul_le_mul_of_nonneg_left (hsabs.trans hu) hC)
  have hDeriv (s : ℝ) (hs : s ∈ uIcc y (y+u)) :
      HasDerivAt G (lateGroupSlope I π (L s) - b) s := by
    have hsNear : ‖L y - L s‖ ≤ ε^a := by
      rw [norm_sub_rev]
      exact (hNear s hs).trans hCa
    have hbuf := hbuffer I π hp.1 (L y) hy hg (L s) hsNear
    have hnonzero (p) (hpπ : p ∈ π) : lateGroupVector p.1 (L s) ≠ 0 :=
      norm_pos_iff.mp ((pow_pos he₀ 2).trans_le (hbuf.1.1 p.1 (hp.1.1 p hpπ)))
    simpa only [G, Pi.sub_def, mul_one] using
      (late_group_derivative c ϑ z v hq hp s hnonzero).sub
        (((hasDerivAt_id' s).sub_const y).const_mul b)
  have hDiff (s : ℝ) (hs : s ∈ uIcc y (y+u)) :
      ‖lateGroupSlope I π (L s) - b‖ ≤ (ε^d)⁻¹ * (C * |u|) := by
    have hsabs : |s-y| ≤ |u| := by
      simpa only [add_sub_cancel_left] using abs_sub_left_of_mem_uIcc hs
    have hh : ‖L y - L s‖ ≤ ε^d := by
      rw [norm_sub_rev]
      exact (hNear s hs).trans hCd
    have hl := (hsec ⟨π,hp.1⟩ (L y) hx (L s) hh).diff
    change ‖b - lateGroupSlope I π (L s)‖ ≤ (ε^d)⁻¹ * ‖L y - L s‖ at hl
    rw [norm_sub_rev b, norm_sub_rev (L y)] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left
      ((hMotion s hs).trans (mul_le_mul_of_nonneg_left hsabs hC)) (by positivity))
  have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hDeriv s hs).hasDerivWithinAt) hDiff (convex_uIcc y (y+u))
    left_mem_uIcc right_mem_uIcc
  have hremain :
      |lateGroupFrequency π (L (y+u)) - lateGroupFrequency π (L y) - b*u| ≤
        ((ε^d)⁻¹ * (C * |u|)) * |u| := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmean
    convert hmean using 1
    dsimp only [G]
    rw [sub_self, mul_zero, sub_zero, add_sub_cancel_left]
    congr 1
    ring
  have hPrice : (ε^d)⁻¹ * C ≤ (ε^r)⁻¹ := by
    rw [← one_div (ε^r), le_div_iff₀ (pow_pos he₀ _), mul_assoc,
      inv_mul_le_iff₀ (pow_pos he₀ _), mul_one]
    exact hCd
  refine hremain.trans ?_
  calc
    _ = ((ε^d)⁻¹ * C) * |u|^2 := by ring
    _ ≤ (ε^r)⁻¹ * |u|^2 := mul_le_mul_of_nonneg_right hPrice (sq_nonneg _)
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

end QG.Scalar.Scattering
