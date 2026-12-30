import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-! A quantitative implicit neighborhood from simultaneous bounds on the
vertical inverse, the center derivative, and its variation on a common ball. -/

noncomputable section
open Filter Set Metric ContinuousLinearMap
open scoped ContDiff NNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

set_option maxHeartbeats 1000000

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem skewProd_inverse_norm_le [CompleteSpace A] (T : A ≃L[ℝ] A)
    (B : E →L[ℝ] A) {C L : ℝ} (hC : ‖T.symm.toContinuousLinearMap‖ ≤ C) (hL : ‖B‖ ≤ L) :
    ‖((ContinuousLinearEquiv.refl ℝ E).skewProd T B).symm.toContinuousLinearMap‖ ≤
      1 + C * (1 + L) := by
  have h₀ : 0 ≤ C := (norm_nonneg _).trans hC
  have h₁ : 0 ≤ L := (norm_nonneg _).trans hL
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖((ContinuousLinearEquiv.refl ℝ E).skewProd T B).symm w‖ ≤ _
  rw [ContinuousLinearEquiv.skewProd_symm_apply, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, Prod.norm_def, max_le_iff]
  constructor
  · exact (norm_fst_le w).trans (le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (mul_nonneg h₀ (by positivity))))
  · have hB : ‖B w.1‖ ≤ L * ‖w‖ := (B.le_opNorm w.1).trans
      (mul_le_mul hL (norm_fst_le w) (norm_nonneg _) h₁)
    have hW : ‖w.2 - B w.1‖ ≤ (1 + L) * ‖w‖ := by
      rw [add_mul, one_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_snd_le w) hB)
    calc
      ‖T.symm (w.2 - B w.1)‖ ≤ C * ((1 + L) * ‖w‖) :=
        (T.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul hC hW (norm_nonneg _) h₀)
      _ ≤ _ := by
        rw [← mul_assoc, add_mul, one_mul]
        exact le_add_of_nonneg_left (norm_nonneg _)

/-- A common derivative bound gives one open free ball and one closed
auxiliary ball for existence and uniqueness. The graph is of the specified
finite regularity at the center. -/
theorem phaseSix_quantitativeImplicit_lipschitz
    [CompleteSpace E] [CompleteSpace A]
    {I : Type*} (F : I → E × A → A) (n : ℕ) (hn : n ≠ 0)
    {R : ℝ} (hR : 0 < R) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hF : ∀ i, ContDiffOn ℝ n (F i) (ball 0 R))
    (hzero : ∀ i, F i 0 = 0)
    (T : I → A ≃L[ℝ] A)
    (hT : ∀ i, (T i).toContinuousLinearMap =
      fderiv ℝ (F i) 0 ∘L ContinuousLinearMap.inr ℝ E A)
    (hTnorm : ∀ i, ‖(T i).symm.toContinuousLinearMap‖ ≤ C)
    (hD : ∀ i, ‖fderiv ℝ (F i) 0‖ ≤ L)
    (hmod : ∀ i, ∀ z ∈ ball (0 : E × A) R,
      ‖fderiv ℝ (F i) z - fderiv ℝ (F i) 0‖ ≤ L * ‖z‖) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ε ≤ δ ∧ δ < R ∧
      ∃ Lg : ℝ≥0, ∀ i, ∃ Z : E → A, Z 0 = 0 ∧
        ContDiffOn ℝ n Z (ball 0 ε) ∧ LipschitzOnWith Lg Z (ball 0 ε) ∧
        (∀ x ∈ ball (0 : E) ε, Z x ∈ closedBall (0 : A) δ) ∧
        ∀ x ∈ ball (0 : E) ε, ∀ u ∈ closedBall (0 : A) δ,
          F i (x,u) = 0 ↔ Z x = u := by
  classical
  rcases subsingleton_or_nontrivial (E × A) with htrivial | hnontrivial
  · have hA (v w : A) : v = w :=
      congrArg Prod.snd (htrivial.elim ((0 : E),v) (0,w))
    refine ⟨R / 2,half_pos hR,R / 2,half_pos hR,le_rfl,half_lt_self hR,0,fun _ => ?_⟩
    exact ⟨fun _ => 0,rfl,contDiffOn_const,(LipschitzWith.const (α := E) (0 : A)).lipschitzOnWith,fun _ _ => mem_closedBall_self (half_pos hR).le,
      fun _ _ _ _ => ⟨fun _ => hA _ _,fun _ => hA _ _⟩⟩
  let N := 1 + C * (1 + L)
  have hN : 0 < N := by positivity
  let δ := min (R / 2) (1 / (4 * N * (1 + L)))
  have hδ : 0 < δ := lt_min (half_pos hR) (by positivity)
  have hδR : δ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  let ε := δ / (4 * N)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hεδ : ε ≤ δ := by
    apply div_le_self hδ.le
    dsimp [N]
    nlinarith [mul_nonneg hC (show 0 ≤ 1 + L by positivity)]
  let c : ℝ≥0 := ⟨1 / (4 * N), by positivity⟩
  have hLc : L * δ ≤ (c : ℝ) := by
    calc
      L * δ ≤ (1 + L) * δ := by gcongr; linarith
      _ ≤ (1 + L) * (1 / (4 * N * (1 + L))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = c := by
        change _ = 1 / (4 * N)
        field_simp
  refine ⟨ε,hε,δ,hδ,hεδ,hδR,⟨2*N, by positivity⟩,fun i => ?_⟩
  let D := fderiv ℝ (F i) 0
  let B := D ∘L ContinuousLinearMap.inl ℝ E A
  let S := (ContinuousLinearEquiv.refl ℝ E).skewProd (T i) B
  let G (z : E × A) := (z.1,F i z)
  have hDB : ‖B‖ ≤ L := by
    apply ContinuousLinearMap.opNorm_le_bound _ hL
    intro x
    have h := D.le_opNorm (x,0)
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hD i) (norm_nonneg x))
  have hS (z : E × A) : S z = (z.1,D z) := by
    simp only [S, ContinuousLinearEquiv.skewProd_apply, ContinuousLinearEquiv.refl_apply, B,
      ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearEquiv.coe_coe, hT, ContinuousLinearMap.comp_apply, ← map_add]
    rw [show (ContinuousLinearMap.inr ℝ E A) z.2 + (ContinuousLinearMap.inl ℝ E A) z.1 = z from
      Prod.ext (zero_add _) (add_zero _)]
  have hSN : ‖S.symm.toContinuousLinearMap‖ ≤ N :=
    skewProd_inverse_norm_le (T i) B (hTnorm i) hDB
  have hU : closedBall (0 : E × A) δ ⊆ ball 0 R := closedBall_subset_ball hδR
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hdiff (z : E × A) (hz : z ∈ closedBall (0 : E × A) δ) :
      DifferentiableAt ℝ (F i) z :=
    ((hF i).contDiffAt (isOpen_ball.mem_nhds (hU hz))).differentiableAt hn'
  have hdiff' (z : E × A) (hz : z ∈ closedBall (0 : E × A) δ) :
      HasFDerivAt (F i - ⇑D) (fderiv ℝ (F i) z - D) z :=
    (hdiff z hz).hasFDerivAt.sub D.hasFDerivAt
  have ha : ApproximatesLinearOn G S.toContinuousLinearMap (closedBall 0 δ) c := by
    intro z hz w hw
    have he : (G z - G w - S (z - w)).2 = (F i - ⇑D) z - (F i - ⇑D) w := by
      change F i z - F i w - (S (z - w)).2 = _
      rw [hS, Prod.snd, map_sub]
      change F i z - F i w - (D z - D w) = F i z - D z - (F i w - D w)
      abel
    have hf : (G z - G w - S (z - w)).1 = 0 := by
      change z.1 - w.1 - (S (z - w)).1 = 0
      rw [hS, Prod.fst]
      exact sub_self _
    change ‖G z - G w - S (z - w)‖ ≤ _
    rw [Prod.norm_def, hf, he, norm_zero, max_eq_right (norm_nonneg _)]
    have hh := (convex_closedBall (0 : E × A) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hdiff' z hz).differentiableAt)
      (fun z hz => by
        rw [(hdiff' z hz).fderiv]
        exact (hmod i z (hU hz)).trans ((mul_le_mul_of_nonneg_left
          (by simpa only [mem_closedBall, dist_zero_right] using hz) hL).trans hLc))
      hw hz
    exact hh
  have hN₀ : 0 < ‖S.symm.toContinuousLinearMap‖ := by
    rw [norm_pos_iff]
    intro h
    obtain ⟨x,y,hxy⟩ := exists_pair_ne (E × A)
    have he := DFunLike.congr_fun h (S (x - y))
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, zero_apply] at he
    exact hxy (sub_eq_zero.mp he)
  have hc : c < ‖S.symm.toContinuousLinearMap‖₊⁻¹ := by
    change (c : ℝ) < (‖S.symm.toContinuousLinearMap‖)⁻¹
    rw [inv_eq_one_div, lt_div_iff₀ hN₀]
    calc
      (c : ℝ) * ‖S.symm.toContinuousLinearMap‖ ≤ (c : ℝ) * N :=
        mul_le_mul_of_nonneg_left hSN c.2
      _ = 1 / 4 := by change 1 / (4 * N) * N = _; field_simp
      _ < 1 := by norm_num
  have hε' : ε ≤ (‖S.symm.toContinuousLinearMap‖⁻¹ - (c : ℝ)) * δ := by
    calc
      ε = (N⁻¹ - (c : ℝ)) * δ / 3 := by
        change δ / (4 * N) = (N⁻¹ - 1 / (4 * N)) * δ / 3
        field_simp
        ring
      _ ≤ (N⁻¹ - (c : ℝ)) * δ := by
        apply div_le_self _ (by norm_num)
        apply mul_nonneg _ hδ.le
        change 0 ≤ N⁻¹ - 1 / (4 * N)
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_right (inv_anti₀ hN₀ hSN) _) hδ.le
  have hsol (x : E) (hx : x ∈ ball (0 : E) ε) :
      ∃ u ∈ closedBall (0 : A) δ, F i (x,u) = 0 := by
    have hG : G 0 = 0 := by simp [G, hzero]
    have intro' : (x,(0 : A)) ∈ closedBall (G 0)
        (((S.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - c) * δ) := by
      rw [hG, mem_closedBall, dist_zero_right]
      exact (show ‖(x,(0 : A))‖ ≤ ε by
        simpa only [mem_ball, dist_zero_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg x)]
          using (mem_ball.mp hx).le).trans hε'
    obtain ⟨z,hz,hz'⟩ := ha.surjOn_closedBall_of_nonlinearRightInverse
      S.toNonlinearRightInverse hδ.le Subset.rfl intro'
    have he := congrArg Prod.fst hz'
    have hF' := congrArg Prod.snd hz'
    change z.1 = x at he
    change F i z = 0 at hF'
    refine ⟨z.2, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact (norm_snd_le z).trans (by simpa only [mem_closedBall, dist_zero_right] using hz)
    · rw [← he]
      exact hF'
  have huniq (x : E) (hx : x ∈ ball (0 : E) ε) {u v : A} (hu : u ∈ closedBall (0 : A) δ)
      (hv : v ∈ closedBall (0 : A) δ) (hu' : F i (x,u) = 0) (hv' : F i (x,v) = 0) : u = v := by
    have hmem (w : A) (hw : w ∈ closedBall (0 : A) δ) : (x,w) ∈ closedBall (0 : E × A) δ := by
      rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      have hxe : ‖x‖ < ε := by simpa only [mem_ball, dist_zero_right] using hx
      exact ⟨hxe.le.trans hεδ,
        by simpa only [mem_closedBall, dist_zero_right] using hw⟩
    have he : G (x,u) = G (x,v) := by simp only [G, hu', hv']
    exact congrArg Prod.snd (ha.injOn (.inr hc) (hmem u hu) (hmem v hv) he)
  let Z (x : E) := if h : x ∈ ball (0 : E) ε then (hsol x h).choose else 0
  have hZ (x : E) (hx : x ∈ ball (0 : E) ε) : Z x ∈ closedBall (0 : A) δ ∧ F i (x,Z x) = 0 := by
    simp only [Z, dite_eq_left hx]
    exact (hsol x hx).choose_spec
  have hZ₀ : Z 0 = 0 :=
    huniq 0 (mem_ball_self hε) (hZ 0 (mem_ball_self hε)).1
      (mem_closedBall_self hδ.le) (hZ 0 (mem_ball_self hε)).2 (hzero i)
  have hLip : LipschitzOnWith ⟨2*N, by positivity⟩ Z (ball 0 ε) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [dist_eq_norm]
    let z : E × A := (x, Z x)
    let w : E × A := (y, Z y)
    have hb (p : E) (hp : p ∈ ball 0 ε) : (p, Z p) ∈ closedBall (0 : E × A) δ := by
      have h₁ : ‖p‖ < ε := by simpa only [mem_ball, dist_zero_right] using hp
      have h₂ : ‖Z p‖ ≤ δ := by simpa only [mem_closedBall, dist_zero_right] using (hZ p hp).1
      simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
        using And.intro (h₁.le.trans hεδ) h₂
    have hGw : G z - G w = (x-y, (0 : A)) := by simp [G,z,w,(hZ x hx).2,(hZ y hy).2]
    have hDiff : ‖G z - G w‖ = ‖x-y‖ := by
      rw [hGw, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    have hEst : ‖z-w‖ ≤ N * (‖x-y‖ + (c : ℝ)*‖z-w‖) := calc
      ‖z-w‖ = ‖S.symm (S (z-w))‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ N * ‖S (z-w)‖ := ((S.symm.toContinuousLinearMap.le_opNorm _)).trans
        (mul_le_mul_of_nonneg_right hSN (norm_nonneg _))
      _ ≤ N * (‖x-y‖ + (c : ℝ)*‖z-w‖) := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        have he : S (z-w) = (G z-G w) - (G z-G w-S (z-w)) := by abel
        calc
          ‖S (z-w)‖ = ‖(G z-G w) - (G z-G w-S (z-w))‖ := congrArg norm he
          _ ≤ ‖G z-G w‖ + ‖G z-G w-S (z-w)‖ := norm_sub_le _ _
          _ ≤ ‖x-y‖ + (c : ℝ)*‖z-w‖ := by rw [hDiff]; exact add_le_add_right (ha z (hb x hx) w (hb y hy)) _
    have hNc : N * (c : ℝ) = 1/4 := by
      change N * (1 / (4 * N)) = 1/4
      field_simp
    rw [mul_add, ← mul_assoc, hNc] at hEst
    have hbound : ‖z-w‖ ≤ (2*N) * ‖x-y‖ := by
      nlinarith only [hEst, mul_nonneg hN.le (norm_nonneg (x-y))]
    exact (norm_snd_le (z-w)).trans hbound
  have hSmooth : ContDiffOn ℝ n Z (ball 0 ε) := by
    intro x hx
    let p : E × A := (x,Z x)
    have hp : p ∈ closedBall (0 : E × A) δ := by
      have h₁ : ‖x‖ < ε := by simpa only [mem_ball, dist_zero_right] using hx
      have h₂ : ‖Z x‖ ≤ δ := by simpa only [mem_closedBall, dist_zero_right] using (hZ x hx).1
      simpa only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
        using And.intro (h₁.le.trans hεδ) h₂
    let Dp := fderiv ℝ (F i) p
    let Q := (ContinuousLinearMap.fst ℝ E A).prod Dp
    have hA : ApproximatesLinearOn Q S.toContinuousLinearMap univ c := by
      intro a _ b _
      rw [← map_sub]
      have he : Q (a-b) - S (a-b) = (0, (Dp-D) (a-b)) := by
        rw [hS]
        change ((a-b).1, Dp (a-b)) - ((a-b).1, D (a-b)) = _
        rw [Prod.mk_sub_mk, sub_self, sub_apply]
      change ‖Q (a-b) - S (a-b)‖ ≤ _
      rw [he, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      refine ((Dp-D).le_opNorm (a-b)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (hmod i p (hU hp)).trans ((mul_le_mul_of_nonneg_left
        (by simpa only [mem_closedBall, dist_zero_right] using hp) hL).trans hLc)
    let B := ContinuousLinearEquiv.ofBijective Q
      (LinearMap.ker_eq_bot.mpr (fun _ _ h => hA.injOn (.inr hc) (mem_univ _) (mem_univ _) h))
      (LinearMap.range_eq_top.mpr (hA.surjective (.inr hc)))
    have hDG : HasFDerivAt G (B : (E × A) →L[ℝ] E × A) p := by
      rw [ContinuousLinearEquiv.coe_ofBijective]
      exact hasFDerivAt_fst.prodMk ((hdiff p hp).hasFDerivAt)
    have hG : ContDiffAt ℝ n G p := contDiffAt_fst.prodMk
      ((hF i).contDiffAt (isOpen_ball.mem_nhds (hU hp)))
    have hGp : G p = (x,(0 : A)) := by simp [G, p, (hZ x hx).2]
    let V := hG.localInverse hDG hn'
    have hV : ContDiffAt ℝ n V (x,(0 : A)) := hGp ▸ hG.to_localInverse hDG hn'
    let D0 (u : E) : E × A := (u,0)
    have hD0 : ContDiffAt ℝ n D0 x := contDiffAt_id.prodMk contDiffAt_const
    have hSnd : ContDiffAt ℝ n (fun u => (V (D0 u)).2) x :=
      contDiffAt_snd.comp x (hV.comp x hD0)
    have hC : ContinuousAt (fun u => (u,Z u)) x := continuousAt_id.prodMk
      (hLip.continuousOn.continuousAt (isOpen_ball.mem_nhds hx))
    apply (hSnd.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hC.tendsto.eventually (hG.hasStrictFDerivAt' hDG hn').eventually_left_inverse,
      isOpen_ball.mem_nhds hx] with u hu hub
    have he : G (u,Z u) = D0 u := by simp [G,D0,(hZ u hub).2]
    change V (G (u,Z u)) = (u,Z u) at hu
    rw [he] at hu
    exact (congrArg Prod.snd hu).symm
  exact ⟨Z,hZ₀,hSmooth,hLip,fun x hx => (hZ x hx).1,
    fun x hx u hu => ⟨huniq x hx (hZ x hx).1 hu (hZ x hx).2,
      fun h => h ▸ (hZ x hx).2⟩⟩

/-- Existence and uniqueness form of the quantitative implicit graph. -/
theorem phaseSix_quantitativeImplicit
    [CompleteSpace E] [CompleteSpace A]
    {I : Type*} (F : I → E × A → A) (n : ℕ) (hn : n ≠ 0)
    {R : ℝ} (hR : 0 < R) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hF : ∀ i, ContDiffOn ℝ n (F i) (ball 0 R))
    (hzero : ∀ i, F i 0 = 0)
    (T : I → A ≃L[ℝ] A)
    (hT : ∀ i, (T i).toContinuousLinearMap =
      fderiv ℝ (F i) 0 ∘L ContinuousLinearMap.inr ℝ E A)
    (hTnorm : ∀ i, ‖(T i).symm.toContinuousLinearMap‖ ≤ C)
    (hD : ∀ i, ‖fderiv ℝ (F i) 0‖ ≤ L)
    (hmod : ∀ i, ∀ z ∈ ball (0 : E × A) R,
      ‖fderiv ℝ (F i) z - fderiv ℝ (F i) 0‖ ≤ L * ‖z‖) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ε ≤ δ ∧ δ < R ∧
      ∀ i, ∃ Z : E → A, Z 0 = 0 ∧ ContDiffAt ℝ n Z 0 ∧
        (∀ x ∈ ball (0 : E) ε, Z x ∈ closedBall (0 : A) δ) ∧
        ∀ x ∈ ball (0 : E) ε, ∀ u ∈ closedBall (0 : A) δ,
          F i (x,u) = 0 ↔ Z x = u := by
  obtain ⟨ε,hε,δ,hδ,hεδ,hδR,_,hgraph⟩ :=
    phaseSix_quantitativeImplicit_lipschitz F n hn hR hC hL hF hzero T hT hTnorm hD hmod
  refine ⟨ε,hε,δ,hδ,hεδ,hδR,fun i => ?_⟩
  obtain ⟨Z,hzero,hSmooth,_,hball,hunique⟩ := hgraph i
  exact ⟨Z,hzero,hSmooth.contDiffAt (ball_mem_nhds _ hε),hball,hunique⟩

end QG.Scalar.Geometry.Dirichlet
