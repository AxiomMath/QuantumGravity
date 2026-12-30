import QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier

/-! A compact value range and common rate jet bounds control the
spatial multiplier norms of the homogeneous Hessian coefficients. -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

open private ratePowerExponent homogeneous_bound homogeneous_fderiv from
  QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier
open private spatialDifferentialWord_prodMk from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private field_holder_three_three from QG.Scalar.Geometry.Dirichlet.PerturbSpatial

variable {I V D : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedSpace ℝ D] [FiniteDimensional ℝ D] in
private theorem lpNorm_prodMk_le {f : Space3 → V} {g : Space3 → D}
    (hf : MemLp f 3 volume) (hg : MemLp g 3 volume) :
    lpNorm (fun x => (f x,g x)) 3 volume ≤ lpNorm f 3 volume + lpNorm g 3 volume := by
  have hfg : ∀ x, ‖(f x,g x)‖ ≤ (norm ∘ f + norm ∘ g) x := fun x =>
    max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  exact (lpNorm_mono_real (hf.norm.add hg.norm) hfg).trans (by
    have hb := lpNorm_add_le hf.norm (g := fun x => ‖g x‖) (by norm_num)
    simpa only [Function.comp_def,lpNorm_norm hf.aestronglyMeasurable,lpNorm_norm hg.aestronglyMeasurable]
      using hb)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem homogeneous_lpNorm_le {m : ℕ} (hm : m ≤ 2) {F : V × D → ℝ}
    {S : Set V} (hS : IsCompact S) (hF : ∀ v ∈ S, ∀ d : D, ContinuousAt F (v,d))
    (hq : ∀ v ∈ S, ∀ (d : D) (q : ℝ), F (v,q • d) = q^m * F (v,d)) :
    ∃ C ≥ (0 : ℝ), ∀ (v : Space3 → V) (d : Space3 → D), (∀ x, v x ∈ S) →
      Continuous v → Continuous d → MemLp d 3 volume →
      lpNorm (fun x => F (v x,d x)) (ratePowerExponent m) volume ≤ C * lpNorm d 3 volume ^ m := by
  obtain ⟨C,hC,hbound⟩ := homogeneous_bound hS hF hq
  refine ⟨C,hC,fun v d hvS hv hd hmem => ?_⟩
  let r : Function3 := norm ∘ d
  have hr : MemLp r 3 volume := hmem.norm
  have hn : lpNorm r 3 volume = lpNorm d 3 volume := lpNorm_norm hmem.aestronglyMeasurable _
  rcases m with _ | _ | _ | m
  · simp only [ratePowerExponent,pow_zero,mul_one]
    have hcont : Continuous (fun x => F (v x,d x)) := continuous_iff_continuousAt.mpr fun x =>
      (hF (v x) (hvS x) (d x)).comp (f := fun x => (v x,d x)) (hv.prodMk hd).continuousAt
    rw [← toReal_eLpNorm,eLpNorm_exponent_top hcont.aestronglyMeasurable]
    have he := eLpNormEssSup_le_of_ae_bound (μ := volume) (.of_forall fun x =>
      show ‖F (v x,d x)‖ ≤ C from by simpa only [pow_zero,mul_one] using hbound (v x) (hvS x) (d x))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hC)
  · have hh := lpNorm_mono_real (f := fun x => F (v x,d x)) (hr.const_mul C)
      (fun x => by simpa only [Nat.zero_add, pow_one, r, Function.comp_apply] using hbound (v x) (hvS x) (d x))
    simpa only [ratePowerExponent,Nat.zero_add,pow_one,← smul_eq_mul,← Pi.smul_def,lpNorm_const_smul,
      coe_nnnorm,Real.norm_of_nonneg hC,hn] using hh
  · let _ := field_holder_three_three
    have hh := lpNorm_mono_real (f := fun x => F (v x,d x)) ((hr.mul hr : MemLp (r*r) (3/2) volume).const_mul C)
      (fun x => by simpa only [show (0 + 1 + 1 : ℕ) = 2 by decide,pow_two,Pi.mul_apply,r,Function.comp_apply]
        using hbound (v x) (hvS x) (d x))
    have hrr : lpNorm (r*r) (3/2) volume ≤ lpNorm d 3 volume ^ (2 : ℕ) := by
      rw [pow_two,← hn]
      exact spatial_lpNorm_mul hr hr
    change lpNorm (fun x => F (v x,d x)) (3/2) volume ≤ _
    exact hh.trans (by
      change lpNorm (C • (r*r)) (3/2) volume ≤ _
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_left hrr hC)
  · omega

private theorem spatialWord_prod_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space3 → E} (hf : ∀ n : ℕ, ContDiff ℝ n f) (i : Axis) (w : List Axis) :
    spatialDifferentialWord (fun x => (f x,spatialDirection i f x)) w =
      fun x => (spatialDifferentialWord f w x,spatialDifferentialWord f (w ++ [i]) x) := by
  change spatialDifferentialWord (fun x => (f x, spatialDifferentialWord f [i] x)) w = _
  rw [spatialDifferentialWord_prodMk hf (spatialDifferentialWord_smooth hf [i]) w]
  simp only [spatialDifferentialWord, List.foldr_append]

/-- The same compact-domain bound applies to every date for each fixed
ordered spatial derivative, with only bounded value jets and spatial
Lebesgue L³ rate jets. -/
theorem homogeneous_spatialWord_lpNorm_bound {F : V × D → ℝ}
    {U S : Set V} {m : ℕ} (hm : m ≤ 2) (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    (hF : ∀ v ∈ U, ∀ d : D, ∀ n : ℕ, ContDiffAt ℝ n F (v,d))
    (hq : ∀ v ∈ U, ∀ (d : D) (q : ℝ), F (v,q • d) = q^m * F (v,d))
    (v : I → Space3 → V) (d : I → Space3 → D)
    (hv : ∀ t, SpatialJetMemLp ∞ (v t)) (hd : ∀ t, SpatialJetMemLp 3 (d t))
    (hvS : ∀ t x, v t x ∈ S)
    (hvB : ∀ l : List Axis, ∃ C ≥ (0 : ℝ), ∀ t x, ‖spatialDifferentialWord (v t) l x‖ ≤ C)
    (hdB : ∀ l : List Axis, ∃ C ≥ (0 : ℝ), ∀ t, lpNorm (spatialDifferentialWord (d t) l) 3 volume ≤ C)
    (l : List Axis) :
    ∃ C ≥ (0 : ℝ), ∀ t, lpNorm (spatialDifferentialWord (fun x => F (v t x,d t x)) l)
      (ratePowerExponent m) volume ≤ C := by
  induction l using List.reverseRecOn generalizing V D with
  | nil =>
    obtain ⟨C,hC,hbound⟩ := homogeneous_lpNorm_le hm hS
      (fun w hw a => (hF w (hSU hw) a 0).continuousAt) (fun w hw => hq w (hSU hw))
    obtain ⟨B,hB,hdB⟩ := hdB []
    refine ⟨C * B^m,mul_nonneg hC (pow_nonneg hB _),fun t => ?_⟩
    exact (hbound (v t) (d t) (hvS t) ((hv t).smooth 0).continuous
      ((hd t).smooth 0).continuous ((hd t).memLp [])).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hdB t) _) hC)
  | append_singleton l i ih =>
    obtain ⟨B,_,hB⟩ := hvB [i]
    let V' (t : I) (x : Space3) := (v t x,spatialDirection i (v t) x)
    let D' (t : I) (x : Space3) := (d t x,spatialDirection i (d t) x)
    let G (p : (V × V) × (D × D)) := fderiv ℝ F (p.1.1,p.2.1) (p.1.2,p.2.2)
    let U' := U ×ˢ (univ : Set V)
    let S' := S ×ˢ closedBall (0 : V) B
    have hG (w : V × V) (hw : w ∈ U') (a : D × D) (n : ℕ) : ContDiffAt ℝ n G (w,a) := by
      have H := (hF w.1 hw.1 a.1 (n+1)).fderiv_right (m := n) (by norm_cast)
      have h₁ : ContDiff ℝ n (fun p : (V × V) × (D × D) => (p.1.1,p.2.1)) :=
        contDiff_fst.fst.prodMk contDiff_snd.fst
      have h₂ : ContDiff ℝ n (fun p : (V × V) × (D × D) => (p.1.2,p.2.2)) :=
        contDiff_fst.snd.prodMk contDiff_snd.snd
      exact (H.comp (w,a) h₁.contDiffAt).clm_apply h₂.contDiffAt
    have hGq (w : V × V) (hw : w ∈ U') (a : D × D) (q : ℝ) :
        G (w,q • a) = q^m * G (w,a) :=
      homogeneous_fderiv hU (fun w hw a => (hF w hw a 1).differentiableAt_one) hq
        w.1 hw.1 w.2 a.1 a.2 q
    have hv' (t : I) : SpatialJetMemLp ∞ (V' t) := (hv t).prodMk ((hv t).direction i)
    have hd' (t : I) : SpatialJetMemLp 3 (D' t) := (hd t).prodMk ((hd t).direction i)
    have hVS (t : I) (x : Space3) : V' t x ∈ S' := by
      refine ⟨hvS t x,?_⟩
      rw [mem_closedBall,dist_zero_right]
      exact hB t x
    have hvB' (w : List Axis) : ∃ C ≥ (0 : ℝ), ∀ t x,
        ‖spatialDifferentialWord (V' t) w x‖ ≤ C := by
      obtain ⟨C,hC,h₁⟩ := hvB w
      obtain ⟨R,_,h₂⟩ := hvB (w ++ [i])
      refine ⟨max C R,hC.trans (le_max_left _ _),fun t x => ?_⟩
      change ‖spatialDifferentialWord (fun x => (v t x,spatialDirection i (v t) x)) w x‖ ≤ max C R
      rw [spatialWord_prod_direction (hv t).smooth,Prod.norm_def]
      exact max_le_max (h₁ t x) (h₂ t x)
    have hdB' (w : List Axis) : ∃ C ≥ (0 : ℝ), ∀ t,
        lpNorm (spatialDifferentialWord (D' t) w) 3 volume ≤ C := by
      obtain ⟨C,hC,h₁⟩ := hdB w
      obtain ⟨R,hR,h₂⟩ := hdB (w ++ [i])
      refine ⟨C+R,add_nonneg hC hR,fun t => ?_⟩
      change lpNorm (spatialDifferentialWord (fun x => (d t x,spatialDirection i (d t) x)) w) 3 volume ≤ C + R
      rw [spatialWord_prod_direction (hd t).smooth]
      exact (lpNorm_prodMk_le ((hd t).memLp w) ((hd t).memLp (w++[i]))).trans
        (add_le_add (h₁ t) (h₂ t))
    obtain ⟨C,hC,hbound⟩ := ih (hU.prod isOpen_univ) (hS.prod (isCompact_closedBall _ _))
      (prod_mono hSU (subset_univ _)) hG hGq V' D' hv' hd' hVS hvB' hdB'
    refine ⟨C,hC,fun t => ?_⟩
    have he : spatialDirection i (fun x => F (v t x,d t x)) = fun x => G (V' t x,D' t x) := by
      funext x
      have h₁ := (((hv t).smooth 1).differentiable one_ne_zero x).hasFDerivAt
      have h₂ := (((hd t).smooth 1).differentiable one_ne_zero x).hasFDerivAt
      have hh := (hF (v t x) (hSU (hvS t x)) (d t x) 1).differentiableAt_one.hasFDerivAt.comp x
        (h₁.prodMk h₂)
      change fderiv ℝ (F ∘ fun x => (v t x,d t x)) x (axis i) = _
      rw [hh.fderiv]
      rfl
    rw [show spatialDifferentialWord (fun x => F (v t x,d t x)) (l ++ [i]) =
      spatialDifferentialWord (spatialDirection i (fun x => F (v t x,d t x))) l by
        simp only [spatialDifferentialWord,List.foldr_append,List.foldr_cons,List.foldr_nil],he]
    exact hbound t

end QG.Scalar.Geometry.Dirichlet
