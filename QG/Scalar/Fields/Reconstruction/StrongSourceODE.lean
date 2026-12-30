import QG.ScalarModel.StressSource
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Unitary evolution for a locally bounded, strongly continuous skew generator. -/

noncomputable section
open Filter Set
open scoped ComplexConjugate InnerProductSpace NNReal Topology

namespace QG.Scalar.Fields
open ScalarModel

private theorem boundedODE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E → E) (r : ℝ) (v : E)
    (hc : ∀ u, Continuous (fun t => f t u))
    (hb : ∀ a b : ℝ, ∃ L K : ℝ≥0, ∀ t ∈ Icc a b,
      (∀ u, ‖f t u‖ ≤ L) ∧ LipschitzWith K (f t)) :
    ∃ α : ℝ → E, α r = v ∧ ∀ t, HasDerivAt α (f t (α t)) t := by
  let lo (t : ℝ) := r - (|t - r| + 1)
  let hi (t : ℝ) := r + (|t - r| + 1)
  have hr (t : ℝ) : r ∈ Ioo (lo t) (hi t) := by
    constructor <;> dsimp [lo, hi] <;> linarith [abs_nonneg (t - r)]
  have ht (t : ℝ) : t ∈ Ioo (lo t) (hi t) := by
    constructor <;> dsimp [lo, hi] <;>
      linarith [neg_abs_le (t - r), le_abs_self (t - r)]
  have hlocal (n : ℝ) : ∃ α : ℝ → E, α r = v ∧
      ∀ t ∈ Ioo (lo n) (hi n), HasDerivAt α (f t (α t)) t := by
    obtain ⟨L, K, hLK⟩ := hb (lo n) (hi n)
    let T : ℝ≥0 := ⟨|n - r| + 1, by positivity⟩
    let t₀ : Icc (lo n) (hi n) := ⟨r, Ioo_subset_Icc_self (hr n)⟩
    have hp : IsPicardLindelof f t₀ v (L * T) 0 L K := by
      refine ⟨fun t ht => (hLK t ht).2.lipschitzOnWith,
        fun u _ => (hc u).continuousOn, fun t ht u _ => (hLK t ht).1 u, ?_⟩
      change (L : ℝ) * max (hi n - r) (r - lo n) ≤ (L : ℝ) * (T : ℝ) - 0
      change (L : ℝ) * max (hi n - r) (r - lo n) ≤ (L : ℝ) * (|n - r| + 1) - 0
      simp [hi, lo]
    obtain ⟨α, hα0, hα⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, fun t ht =>
      (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α hα0 hα using hlocal
  have hagree {a b t : ℝ} (ha : t ∈ Ioo (lo a) (hi a)) (hb' : t ∈ Ioo (lo b) (hi b)) :
      α a t = α b t := by
    let l := max (lo a) (lo b)
    let u := min (hi a) (hi b)
    have hr' : r ∈ Ioo l u := ⟨max_lt (hr a).1 (hr b).1, lt_min (hr a).2 (hr b).2⟩
    have hsuba : Ioo l u ⊆ Ioo (lo a) (hi a) :=
      Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hsubb : Ioo l u ⊆ Ioo (lo b) (hi b) :=
      Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
    obtain ⟨_, K, hK⟩ := hb l u
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => (univ : Set E))
      (fun t ht => (hK t (Ioo_subset_Icc_self ht)).2.lipschitzOnWith) hr'
      (fun t ht => ⟨hα a t (hsuba ht), mem_univ _⟩)
      (fun t ht => ⟨hα b t (hsubb ht), mem_univ _⟩)
      ((hα0 a).trans (hα0 b).symm) ⟨max_lt ha.1 hb'.1, lt_min ha.2 hb'.2⟩
  refine ⟨fun t => α t t, hα0 r, fun t => ?_⟩
  have heq : (fun u => α u u) =ᶠ[𝓝 t] α t := by
    filter_upwards [Ioo_mem_nhds (ht t).1 (ht t).2] with u hu
    exact hagree (ht u) hu
  exact (hα t t (ht t)).congr_of_eventuallyEq heq

variable {H : Hilbert}

private def clip (u : H.E) : H.E := (max 1 ‖u‖)⁻¹ • u

private theorem clip_norm (u : H.E) : ‖clip u‖ ≤ 1 := by
  have hp : 0 < max 1 ‖u‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [clip, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
  exact (div_le_one hp).mpr (le_max_right _ _)

private theorem clip_lipschitz : LipschitzWith 2 (clip (H := H)) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  let m := max 1 ‖u‖
  let n := max 1 ‖v‖
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hn : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmn : |n - m| ≤ ‖u - v‖ := by
    calc
      |n - m| ≤ |‖v‖ - ‖u‖| := by
        simpa only [m, n, max_comm _ (1 : ℝ)] using abs_max_sub_max_le_abs ‖v‖ ‖u‖ 1
      _ ≤ ‖u - v‖ := by simpa only [norm_sub_rev] using abs_norm_sub_norm_le v u
  have hs : |m⁻¹ - n⁻¹| * ‖v‖ ≤ ‖u - v‖ := by
    rw [inv_sub_inv hm.ne' hn.ne', abs_div, abs_of_pos (mul_pos hm hn), div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos hm hn)).mpr
    calc
      |n - m| * ‖v‖ ≤ ‖u - v‖ * n :=
        mul_le_mul hmn (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖u - v‖ * (m * n) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact le_mul_of_one_le_left hn.le (le_max_left _ _)
  rw [dist_eq_norm, dist_eq_norm]
  change ‖m⁻¹ • u - n⁻¹ • v‖ ≤ 2 * ‖u - v‖
  have hdiff : m⁻¹ • u - n⁻¹ • v = m⁻¹ • (u - v) + (m⁻¹ - n⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hm), two_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (le_max_left _ _))) hs

private theorem real_inner_skew {B : Op H} (hB : B.adjoint = -B) (u : H.E) :
    RCLike.re ⟪u, B u⟫_ℂ = 0 := by
  have h := B.adjoint_inner_right u u
  rw [hB, neg_apply, inner_neg_right] at h
  have hp := congrArg (RCLike.re (K := ℂ)) h
  change Complex.re (-⟪u, B u⟫_ℂ) = Complex.re ⟪B u, u⟫_ℂ at hp
  have hs := inner_re_symm (𝕜 := ℂ) (B u) u
  change Complex.re ⟪B u, u⟫_ℂ = Complex.re ⟪u, B u⟫_ℂ at hs
  rw [Complex.neg_re, hs] at hp
  change Complex.re ⟪u, B u⟫_ℂ = 0
  linarith

private theorem norm_const_of_radial_deriv {B : ℝ → Op H} (hB : ∀ t, (B t).adjoint = -B t)
    {α : ℝ → H.E} (g : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt α (g t • B t (α t)) t) (t r : ℝ) :
    ‖α t‖ = ‖α r‖ := by
  let : InnerProductSpace ℝ H.E := InnerProductSpace.rclikeToReal ℂ _
  have hs (s : ℝ) : HasDerivAt (fun z => ‖α z‖ ^ 2) 0 s := by
    have he : ⟪α s, g s • B s (α s)⟫_ℝ = 0 := by
      rw [real_inner_smul_right, real_inner_eq_re_inner ℂ, real_inner_skew (hB s), mul_zero]
    simpa only [he, mul_zero] using (hd s).norm_sq
  have he := is_const_of_deriv_eq_zero (fun s => (hs s).differentiableAt)
    (fun s => (hs s).deriv) t r
  nlinarith [norm_nonneg (α t), norm_nonneg (α r)]

private theorem skewODE_exists (B : ℝ → Op H) (hB : ∀ t, (B t).adjoint = -B t)
    (hc : ∀ u, Continuous (fun t => B t u))
    (hb : ∀ a b : ℝ, ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖B t‖ ≤ M)
    (r : ℝ) (v : H.E) :
    ∃ α : ℝ → H.E, α r = v ∧ ∀ t, HasDerivAt α (B t (α t)) t := by
  obtain ⟨α, hα, hα'⟩ := boundedODE (fun t u => B t (clip u)) r (clip v)
    (fun u => hc (clip u)) (fun a b => by
      obtain ⟨M, hM⟩ := hb a b
      refine ⟨M, M * 2, fun t ht => ⟨fun u => ?_, ?_⟩⟩
      · exact ((B t).le_opNorm (clip u)).trans
          (mul_le_of_le_one_right (norm_nonneg _) (clip_norm u)) |>.trans (hM t ht)
      · exact (((B t).lipschitzWith.weaken (show ‖B t‖₊ ≤ M from hM t ht)).comp
          clip_lipschitz))
  have hrad (t : ℝ) : HasDerivAt α ((max 1 ‖α t‖)⁻¹ • B t (α t)) t := by
    simpa only [clip, ← Complex.coe_smul, map_smul] using hα' t
  have hclip (t : ℝ) : clip (α t) = α t := by
    rw [clip, norm_const_of_radial_deriv hB _ hrad t r, hα,
      max_eq_left (clip_norm _), inv_one, one_smul]
  let m := max 1 ‖v‖
  refine ⟨fun t => m • α t, ?_, fun t => ?_⟩
  · change m • α r = v
    rw [hα, clip, smul_smul, mul_inv_cancel₀, one_smul]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  · have ht := hα' t
    change HasDerivAt α (B t (clip (α t))) t at ht
    rw [hclip] at ht
    simpa only [← Complex.coe_smul, map_smul, Pi.smul_def] using ht.const_smul m

private theorem skewODE_unique {B : ℝ → Op H} (hB : ∀ t, (B t).adjoint = -B t)
    {α β : ℝ → H.E} (ha : ∀ t, HasDerivAt α (B t (α t)) t)
    (hb : ∀ t, HasDerivAt β (B t (β t)) t) {r : ℝ} (hr : α r = β r) :
    α = β := by
  have hd (t : ℝ) : HasDerivAt (fun t => α t - β t) ((1 : ℝ) • B t (α t - β t)) t := by
    simpa only [one_smul, map_sub, Pi.sub_def] using (ha t).sub (hb t)
  funext t
  exact sub_eq_zero.mp (norm_eq_zero.mp (by
    simpa only [hr, sub_self, norm_zero] using
      norm_const_of_radial_deriv hB (fun _ => 1) hd t r))

/-- A locally operator-norm bounded, strongly continuous skew generator has a
unitary propagator through any initial time. Derivatives are on each vector. -/
theorem exists_strongUnitaryEvolution (B : ℝ → Op H) (hB : ∀ t, (B t).adjoint = -B t)
    (hc : ∀ u, Continuous (fun t => B t u))
    (hb : ∀ a b : ℝ, ∃ M : ℝ≥0, ∀ t ∈ Icc a b, ‖B t‖ ≤ M) (r : ℝ) :
    ∃ U : ℝ → Unitary H H, (∀ v, U r v = v) ∧
      ∀ t v, HasDerivAt (fun s => U s v) (B t (U t v)) t := by
  choose α hα hα' using skewODE_exists B hB hc hb r
  have hnorm (t : ℝ) (v : H.E) : ‖α v t‖ = ‖v‖ := by
    exact (norm_const_of_radial_deriv hB (fun _ => 1)
      (fun s => by simpa only [one_smul] using hα' v s) t r).trans (congrArg norm (hα v))
  have hadd (u v : H.E) : α (u + v) = fun t => α u t + α v t :=
    skewODE_unique hB (hα' _) (fun t => by simpa only [map_add, Pi.add_def] using (hα' u t).add (hα' v t))
      (by rw [hα, hα, hα])
  have hsmul (z : ℂ) (v : H.E) : α (z • v) = fun t => z • α v t :=
    skewODE_unique hB (hα' _) (fun t => by simpa only [map_smul, Pi.smul_def] using (hα' v t).const_smul z)
      (by rw [hα, hα])
  let F (t : ℝ) : Iso H H := ⟨
    { toFun := fun v => α v t
      map_add' := fun u v => congrFun (hadd u v) t
      map_smul' := fun z v => congrFun (hsmul z v) t }, hnorm t⟩
  have hsurj (t : ℝ) : Function.Surjective (F t) := by
    intro v
    obtain ⟨β, hβ, hβ'⟩ := skewODE_exists B hB hc hb t v
    refine ⟨β r, ?_⟩
    change α (β r) t = v
    rw [skewODE_unique hB (hα' _) hβ' (hα _), hβ]
  exact ⟨fun t => LinearIsometryEquiv.ofSurjective (F t) (hsurj t), hα,
    fun t v => hα' v t⟩

private def linearRadialCut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (u : E) : E := (R / max ‖u‖ R) • u

private theorem linearRadialCut_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (u : E) : ‖linearRadialCut R u‖ ≤ min R ‖u‖ := by
  have hmax : 0 < max ‖u‖ R := hR.trans_le (le_max_right _ _)
  rw [linearRadialCut, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hmax.le)]
  apply le_min
  · rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hR.le
  · have hle : R / max ‖u‖ R ≤ 1 := (div_le_one hmax).2 (le_max_right _ _)
    exact mul_le_of_le_one_left (norm_nonneg u) hle

private theorem linearRadialCut_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (linearRadialCut (E := E) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  let a := max ‖u‖ R
  let b := max ‖v‖ R
  have ha : 0 < a := hR.trans_le (le_max_right _ _)
  have hb : 0 < b := hR.trans_le (le_max_right _ _)
  have hRa : R / a ≤ 1 := (div_le_one ha).2 (le_max_right _ _)
  have hnorm : |R / a - R / b| * ‖v‖ ≤ ‖u-v‖ := by
    calc
      _ ≤ |R / a - R / b| * b :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      _ = (R/a) * |b-a| := by
        rw [show R / a - R / b = (R/a) * ((b-a)/b) by field_simp [ha.ne',hb.ne'],
          abs_mul,abs_of_nonneg (div_nonneg hR.le ha.le),abs_div (b-a) b,abs_of_pos hb,
          mul_assoc,div_mul_cancel₀ _ hb.ne']
      _ ≤ |b-a| := mul_le_of_le_one_left (abs_nonneg _) hRa
      _ ≤ |‖v‖ - ‖u‖| := abs_max_sub_max_le_abs _ _ _
      _ ≤ ‖u-v‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le _ _
  calc
    _ = ‖(R/a) • (u-v) + (R/a-R/b) • v‖ := by
      unfold linearRadialCut
      congr 1
      change (R/a) • u - (R/b) • v = _
      module
    _ ≤ (R/a) * ‖u-v‖ + |R/a-R/b| * ‖v‖ := by
      simpa only [norm_smul,Real.norm_of_nonneg (div_nonneg hR.le ha.le),Real.norm_eq_abs] using
        norm_add_le ((R/a) • (u-v)) ((R/a-R/b) • v)
    _ ≤ ‖u-v‖ + ‖u-v‖ := add_le_add (mul_le_of_le_one_left (norm_nonneg _) hRa) hnorm
    _ = _ := by norm_num [two_mul]

/-- Solve the bounded, strongly continuous linear evolution with forcing
on a compact forward interval. The same solution has the ordinary norm
bound throughout the interval, including both endpoint derivatives. -/
theorem boundedLinearODE_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : ℝ → E →L[ℝ] E) (f : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (u : E) (C B : ℝ≥0) (hAc : ∀ x, Continuous (fun t => A t x)) (hf : Continuous f)
    (hA : ∀ t, ‖A t‖ ≤ C) (hB : ∀ t, ‖f t‖ ≤ B) :
    ∃ v : ℝ → E, v a = u ∧
      (∀ t ∈ Icc a b, HasDerivAt v (A t (v t) + f t) t) ∧
      ∀ t ∈ Icc a b, ‖v t‖ ≤ gronwallBound ‖u‖ C B (t-a) := by
  let G := gronwallBound ‖u‖ C B
  have hG : Monotone G := gronwallBound_mono (norm_nonneg _) B.coe_nonneg C.coe_nonneg
  have hGpos : 0 ≤ G (b-a) :=
    (show 0 ≤ G 0 from by rw [show G 0 = ‖u‖ from gronwallBound_x0 _ _ _]; positivity).trans
      (hG (sub_nonneg.mpr hab))
  let R := G (b-a) + 1
  have hR : 0 < R := by dsimp [R]; linarith only [hGpos]
  let L : ℝ≥0 := C * ⟨R,hR.le⟩ + B
  let fR (t : ℝ) (x : E) := A t (linearRadialCut R x) + f t
  have hRder (t : ℝ) (x : E) : ‖fR t x‖ ≤ (C : ℝ) * ‖x‖ + B := by
    exact (norm_add_le _ _).trans (add_le_add
      (((A t).le_opNorm _).trans (mul_le_mul (hA t)
        ((linearRadialCut_norm hR x).trans (min_le_right _ _)) (norm_nonneg _) C.coe_nonneg)) (hB t))
  have hRbd (t : ℝ) (x : E) : ‖fR t x‖ ≤ L := by
    exact (norm_add_le _ _).trans (add_le_add
      (((A t).le_opNorm _).trans (mul_le_mul (hA t)
        ((linearRadialCut_norm hR x).trans (min_le_left _ _)) (norm_nonneg _) C.coe_nonneg)) (hB t))
  have hRL (t : ℝ) : LipschitzWith (C * 2) (fR t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (A t (linearRadialCut R x) + f t) (A t (linearRadialCut R y) + f t) ≤ _
    rw [dist_add_right,dist_eq_norm,← map_sub]
    have hx := (linearRadialCut_lipschitz (E := E) hR).dist_le_mul x y
    rw [dist_eq_norm] at hx
    exact ((A t).le_opNorm _).trans (by
      simpa only [NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc] using
        mul_le_mul (hA t) hx (norm_nonneg _) C.coe_nonneg)
  obtain ⟨v,hv,hv'⟩ := boundedODE fR a u (fun x => (hAc _).add hf)
    (fun _ _ => ⟨L,C*2,fun t _ => ⟨hRbd t,hRL t⟩⟩)
  have hbound : ∀ t ∈ Icc a b, ‖v t‖ ≤ G (t-a) :=
    norm_le_gronwallBound_of_norm_deriv_right_le
      (fun t _ => (hv' t).continuousAt.continuousWithinAt)
      (fun t _ => (hv' t).hasDerivWithinAt) (by rw [hv]) (fun t _ => hRder t (v t))
  refine ⟨v,hv,fun t ht => (hv' t).congr_deriv ?_,hbound⟩
  have hsmall : ‖v t‖ ≤ R := (hbound t ht).trans ((hG (sub_le_sub_right ht.2 a)).trans
    (le_add_of_nonneg_right zero_le_one))
  simp [fR,linearRadialCut,max_eq_right hsmall,hR.ne']

end QG.Scalar.Fields
