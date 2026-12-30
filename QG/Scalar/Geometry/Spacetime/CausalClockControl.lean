import QG.Scalar.Geometry.Spacetime.CausalSeedNeighborhood
import QG.Scalar.Fields.Slices.ADMEllipsoidControls
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A uniform clock displacement, indexed by coordinate time so it
acts on every finite causal chain through a compact prism. -/

noncomputable section
open Set Metric
open scoped ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

/-- The vertical cone margin on all normalized bounded spatial tangents. -/
def VerticalConeMargin (A : Wait) (C κ : ℝ) : Prop :=
  ∀ p : Four, p.1 ∈ A.times → ∀ u : Space3, ‖u‖ ≤ C →
    metricPair (A.metric p) (1,u) (1,0) + metricPair (A.metric p) (1,0) (1,u) ≤ -κ

/-- A fixed convex compact subset of a smooth wait has a common entrywise
metric modulus, including on all its vertical line segments. -/
theorem SolvedWait.exists_entry_modulus {c : Constants} {A : Wait} (hA : SolvedWait c A)
    {K : Set Four} (hK : IsCompact K) (hConv : Convex ℝ K) (hT : K ⊆ A.times ×ˢ univ) :
    ∃ L ≥ 0, ∀ p ∈ K, ∀ q ∈ K, ∀ i j,
      |A.metric p i j - A.metric q i j| ≤ L * dist p q := by
  have hDiff {p : Four} (hp : p ∈ K) (i j : Index) :
      ContDiffAt ℝ 1 (fun z => A.metric z i j) p :=
    ((hA.metric_smooth i j).of_le (by simp)).contDiffAt
      ((hA.times_open.prod isOpen_univ).mem_nhds (hT hp))
  have hCont (i j : Index) : ContinuousOn (fderiv ℝ (fun z => A.metric z i j)) K :=
    fun p hp => ((hDiff hp i j).continuousAt_fderiv one_ne_zero).continuousWithinAt
  choose B hB using fun i j => hK.exists_bound_of_continuousOn (hCont i j)
  let L := ∑ i : Index, ∑ j : Index, max 0 (B i j)
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => le_max_left _ _
  have hbound {p : Four} (hp : p ∈ K) (i j : Index) :
      ‖fderiv ℝ (fun z => A.metric z i j) p‖ ≤ L := calc
    _ ≤ B i j := hB i j p hp
    _ ≤ max 0 (B i j) := le_max_right _ _
    _ ≤ ∑ j' : Index, max 0 (B i j') :=
      Finset.single_le_sum (fun k _ => le_max_left _ _) (Finset.mem_univ j)
    _ ≤ L := Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg fun _ _ => le_max_left _ _) (Finset.mem_univ i)
  refine ⟨L,hL,fun p hp q hq i j => ?_⟩
  simpa only [Real.norm_eq_abs,dist_eq_norm] using hConv.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hDiff hx i j).differentiableAt one_ne_zero) (fun x hx => hbound hx i j) hq hp

/-- Translate the coordinate time without moving the spatial coordinate. -/
def displaceCausalClock (δ : ℝ → ℝ) (p : Four) : Four := (p.1 + δ p.1,p.2)

private theorem metricPair_scale (g : Tensor) (a : ℝ) (v w : Four) :
    metricPair g (a • v) (a • w) = a^2 * metricPair g v w := by
  simp only [metricPair,← coordinate_apply,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem metricPair_clock_expand (g : Tensor) (u : Space3) (a : ℝ) :
    metricPair g ((1,u) + a • ((1,0) : Four)) ((1,u) + a • ((1,0) : Four)) =
      metricPair g (1,u) (1,u) +
        a * (metricPair g (1,u) (1,0) + metricPair g (1,0) (1,u)) +
        a^2 * metricPair g (1,0) (1,0) := by
  simp only [metricPair,← coordinate_apply,map_add,map_smul,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- If the displacement derivative pays the metric variation by the mixed
vertical margin, every causal tangent stays causal. -/
theorem causal_tangent_of_clock_displacement {A : Wait} {K : Set Four}
    {C L κ : ℝ} (hC : C ≤ 9) (hL : 0 ≤ L) (hSpeed : CausalSpeedBound A C)
    (hVert : VerticalCausality A) (hMixed : VerticalConeMargin A C κ)
    (hT : K ⊆ A.times ×ˢ univ)
    (hMod : ∀ p ∈ K, ∀ q ∈ K, ∀ i j, |A.metric p i j - A.metric q i j| ≤ L * dist p q)
    {p : Four} (hp : p ∈ K) {d ν : ℝ} (hν : 0 ≤ ν) (hPay : (1296*L) * |d| ≤ κ * ν)
    (hq : (p.1+d,p.2) ∈ K)
    {v : Four} (hv : 0 ≤ v.1) (hvC : metricPair (A.metric p) v v ≤ 0) :
    let w := v + (ν*v.1) • ((1,0) : Four)
    0 ≤ w.1 ∧ metricPair (A.metric (p.1+d,p.2)) w w ≤ 0 := by
  let q : Four := (p.1+d,p.2)
  intro w
  have hw : 0 ≤ w.1 := by
    change 0 ≤ v.1 + (ν*v.1) * 1
    positivity
  refine ⟨hw,?_⟩
  rcases eq_or_lt_of_le hv with hzero | hpos
  · have hspace := hSpeed p (hT hp).1 v hv hvC
    rw [← hzero,mul_zero] at hspace
    have hv0 : v = 0 := Prod.ext hzero.symm (norm_le_zero_iff.mp hspace)
    have hAtZero (i : Index) : at4 (0 : Four) i = 0 := Fin.cases rfl (fun _ => rfl) i
    simp [w,hv0,metricPair,hAtZero]
  · let u := v.1⁻¹ • v.2
    have hu : ‖u‖ ≤ C := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
      calc
        _ ≤ v.1⁻¹ * (C*v.1) :=
          mul_le_mul_of_nonneg_left (hSpeed p (hT hp).1 v hv hvC) (inv_pos.mpr hpos).le
        _ = (v.1⁻¹ * v.1) * C := by ring
        _ = C := by rw [inv_mul_cancel₀ hpos.ne',one_mul]
    have he : v.1 • ((1,u) : Four) = v := by
      apply Prod.ext
      · simp
      · change v.1 • (v.1⁻¹ • v.2) = v.2
        rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    have hBase : metricPair (A.metric p) (1,u) (1,u) ≤ 0 := by
      rw [← he,metricPair_scale] at hvC
      exact nonpos_of_mul_nonpos_right hvC (sq_pos_of_pos hpos)
    have hdist : dist q p = |d| := by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,Real.dist_eq]
      simp [q]
    have hUpper := adm_trace_metric_modulus hL hMod hq hp (s := 1) (by norm_num) (hu.trans hC)
    rw [hdist] at hUpper
    have hCross := hMixed q (hT hq).1 u hu
    have hGround := hVert q (hT hq).1
    have hwExpr : w = v.1 • (((1,u) : Four) + ν • ((1,0) : Four)) := by
      simp only [w,smul_add,he,smul_smul,mul_comm ν]
    change metricPair (A.metric q) w w ≤ 0
    rw [hwExpr,metricPair_scale,metricPair_clock_expand]
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    have hc := mul_le_mul_of_nonneg_left hCross hν
    have hq' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ν) hGround
    linarith only [hBase,hUpper,hc,hq',hPay]

/-- A controlled clock displacement preserves every piece through the
prism on which the coefficients were estimated. -/
theorem causalPiece_of_clock_displacement {A : Wait} {K : Set Four}
    {C L κ : ℝ} (hC : C ≤ 9) (hL : 0 ≤ L) (hSpeed : CausalSpeedBound A C)
    (hVert : VerticalCausality A) (hMixed : VerticalConeMargin A C κ)
    (hT : K ⊆ A.times ×ˢ univ)
    (hMod : ∀ p ∈ K, ∀ q ∈ K, ∀ i j, |A.metric p i j - A.metric q i j| ≤ L * dist p q)
    {f : ℝ → Four} (hf : ContDiff ℝ 1 f) {δ ν : ℝ → ℝ} (hδ : ContDiff ℝ 1 δ)
    (hDer : ∀ s, HasDerivAt δ (ν s) s)
    (hTrace : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ K ∧ displaceCausalClock δ (f t) ∈ K ∧
      0 ≤ (deriv f t).1 ∧ metricPair (A.metric (f t)) (deriv f t) (deriv f t) ≤ 0)
    (hPrice : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ν (f t).1 ∧
      (1296*L) * |δ (f t).1| ≤ κ * ν (f t).1) :
    causalPiece A.metric A.times (displaceCausalClock δ (f 0)) (displaceCausalClock δ (f 1)) := by
  let F := displaceCausalClock δ ∘ f
  have hF : ContDiff ℝ 1 F := (hf.fst.add (hδ.comp hf.fst)).prodMk hf.snd
  refine ⟨F,rfl,rfl,hF,fun t ht => ?_⟩
  obtain ⟨hp,hq,hv,hvC⟩ := hTrace t ht
  obtain ⟨hν,hPay⟩ := hPrice t ht
  have hd := (hf.differentiable one_ne_zero t).hasDerivAt
  have hdTime : HasDerivAt (fun s => (f s).1) (deriv f t).1 t := hd.fst
  have hdSpace : HasDerivAt (fun s => (f s).2) (deriv f t).2 t := hd.snd
  have hdelay : HasDerivAt (fun s => δ (f s).1) (ν (f t).1 * (deriv f t).1) t := by
    simpa only [Function.comp_def,mul_comm] using (hDer (f t).1).comp t hdTime
  have hFDeriv : HasDerivAt F (deriv f t + (ν (f t).1*(deriv f t).1) • ((1,0) : Four)) t := by
    have he : ((deriv f t).1 + ν (f t).1*(deriv f t).1,(deriv f t).2) =
        deriv f t + (ν (f t).1*(deriv f t).1) • ((1,0) : Four) := by
      apply Prod.ext <;> simp
    rw [← he]
    exact (hdTime.add hdelay).prodMk hdSpace
  rw [hFDeriv.deriv]
  exact ⟨(hT hq).1,causal_tangent_of_clock_displacement hC hL hSpeed hVert hMixed hT hMod
    hp hν hPay hq hv hvC⟩

end QG.Scalar.Geometry
