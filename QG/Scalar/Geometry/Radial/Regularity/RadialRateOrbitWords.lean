import QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

/-! Spatial word extraction from a smooth function of a spatial shift
and an independent continuous parameter. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def spatialWordParameter (G : Space3 × E → F) (l : List Axis) : Space3 × E → F :=
  l.foldr (fun i H z => fderiv ℝ H z (axis i,0)) G

private theorem spatialWordParameter_contDiffOn {G : Space3 × E → F}
    {U : Set (Space3 × E)} (hU : IsOpen U) (l : List Axis) (n : ℕ)
    (hG : ContDiffOn ℝ (n+l.length : ℕ) G U) :
    ContDiffOn ℝ n (spatialWordParameter G l) U := by
  induction l generalizing n with
  | nil => simpa only [spatialWordParameter,List.foldr_nil,List.length_nil,Nat.add_zero] using hG
  | cons i l ih =>
    have h' : ContDiffOn ℝ (↑(n+1) : ℕ∞ω) (spatialWordParameter G l) U :=
      ih (n+1) (by
        rw [show n+1+l.length = n+(i :: l).length by simp only [List.length_cons]; omega]
        exact hG)
    exact (h'.fderiv_of_isOpen hU (m := n) (by simp)).clm_apply contDiffOn_const

private theorem spatialWordParameter_slice {G : Space3 × E → F} (l : List Axis)
    {U : Set (Space3 × E)} (hU : IsOpen U) (hG : ContDiffOn ℝ (l.length : ℕ) G U)
    (p : E) (x : Space3) (hx : (x,p) ∈ U) :
    spatialDifferentialWord (fun y => G (y,p)) l x = spatialWordParameter G l (x,p) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change fderiv ℝ (spatialDifferentialWord (fun y => G (y,p)) l) x (axis i) =
      fderiv ℝ (spatialWordParameter G l) (x,p) (axis i,0)
    have hl : ContDiffOn ℝ (l.length : ℕ) G U := hG.of_le (by simp)
    let S (y : Space3) := (y,p)
    have hc : Continuous S := continuous_id.prodMk continuous_const
    have he : spatialDifferentialWord (fun y => G (y,p)) l =ᶠ[𝓝 x] fun y =>
        spatialWordParameter G l (y,p) :=
      (hc.continuousAt.eventually (hU.mem_nhds hx)).mono fun y hy => ih hl y hy
    let L : Space3 →L[ℝ] Space3 × E := (ContinuousLinearMap.id ℝ Space3).prod 0
    have hS : HasFDerivAt S L x := (hasFDerivAt_id x).prodMk (hasFDerivAt_const p x)
    have hH : ContDiffOn ℝ 1 (spatialWordParameter G l) U :=
      spatialWordParameter_contDiffOn hU l 1 (by simpa only [List.length_cons,Nat.add_comm] using hG)
    have hF := ((hH.contDiffAt (hU.mem_nhds hx)).differentiableAt_one.hasFDerivAt).comp x hS
    change fderiv ℝ (spatialDifferentialWord (fun y => G (y,p)) l) x (axis i) = _
    rw [he.fderiv_eq]
    exact congrArg (fun a : Space3 →L[ℝ] F => a (axis i)) hF.fderiv

private theorem spatialDifferentialWord_eventuallyEq {f g : Space3 → F}
    {x : Space3} (h : f =ᶠ[𝓝 x] g) (l : List Axis) :
    spatialDifferentialWord f l =ᶠ[𝓝 x] spatialDifferentialWord g l := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.fderiv.mono fun _ he => congrArg (fun D : Space3 →L[ℝ] F => D (axis i)) he

private theorem spatialDifferentialWord_contDiffAt_local {f : Space3 → E} {x : Space3}
    (l : List Axis) (n : ℕ) (hf : ContDiffAt ℝ (n+l.length : ℕ) f x) :
    ContDiffAt ℝ n (spatialDifferentialWord f l) x := by
  induction l generalizing n with
  | nil => simpa only [List.length_nil,Nat.add_zero,spatialDifferentialWord_nil] using hf
  | cons i l ih =>
    have h' := ih (n+1) (by
      rw [show n+1+l.length = n+(i :: l).length by simp only [List.length_cons]; omega]
      exact hf)
    exact (h'.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const

theorem spatialDifferentialWord_clm_at (L : E →L[ℝ] F) {f : Space3 → E} {x : Space3}
    (l : List Axis) (hf : ContDiffAt ℝ (l.length : ℕ) f x) :
    spatialDifferentialWord (L ∘ f) l x = L (spatialDifferentialWord f l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨V,hV,hFV⟩ := hf.contDiffOn (le_refl _) (by simp)
    obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp hV
    have hB := hFV.mono hSub
    have hMem : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball x r := Metric.ball_mem_nhds x hr
    have he : spatialDifferentialWord (L ∘ f) l =ᶠ[𝓝 x] L ∘ spatialDifferentialWord f l :=
      hMem.mono fun y hy =>
        ih ((hB.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).of_le (by simp))
    have hd : DifferentiableAt ℝ (spatialDifferentialWord f l) x :=
      (spatialDifferentialWord_contDiffAt_local l 1
        (by simpa only [List.length_cons,Nat.add_comm] using hf)).differentiableAt_one
    change fderiv ℝ (spatialDifferentialWord (L ∘ f) l) x (axis i) = _
    rw [he.fderiv_eq,fderiv_comp x L.differentiableAt hd,L.fderiv]
    rfl

/-- Spatial words of an orbit with a continuously varying parameter depend
continuously on the parameter whenever the orbit has a local smooth formula. -/
theorem spatialDifferentialWord_continuousAt_of_parameter
    {O : ℝ → Space3 → F} {G : Space3 × E → F} {p : ℝ → E} {t : ℝ}
    (hp : ContinuousAt p t) {l : List Axis}
    (hG : ContDiffAt ℝ (l.length : ℕ) G (0,p t))
    (he : ∀ᶠ z : ℝ × Space3 in 𝓝 (t,0), O z.1 z.2 = G (z.2,p z.1)) :
    ContinuousAt (fun s => spatialDifferentialWord (O s) l 0) t := by
  obtain ⟨V,hV,hGV⟩ := hG.contDiffOn (le_refl _) (by simp)
  obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp hV
  let U : Set (Space3 × E) := Metric.ball (0,p t) r
  have hU : IsOpen U := Metric.isOpen_ball
  have hAt : U ∈ 𝓝 (0,p t) := Metric.ball_mem_nhds _ hr
  have hGU : ContDiffOn ℝ (l.length : ℕ) G U := hGV.mono hSub
  have hWord : ContinuousAt (spatialWordParameter G l) (0,p t) := by
    apply (spatialWordParameter_contDiffOn hU l 0 (by simpa using hGU)).continuousOn.continuousAt
    exact hAt
  let P (s : ℝ) : Space3 × E := (0,p s)
  have hP : ContinuousAt P t := continuousAt_const.prodMk hp
  have hContinuous : ContinuousAt (fun s => spatialWordParameter G l (P s)) t :=
    hWord.comp (f := P) hP
  apply hContinuous.congr_of_eventuallyEq
  rw [nhds_prod_eq] at he
  have hNear : ∀ᶠ s in 𝓝 t, P s ∈ U := hP.eventually (show U ∈ 𝓝 (P t) from hAt)
  filter_upwards [he.curry, hNear] with s hs hsU
  have hEq := (spatialDifferentialWord_eventuallyEq hs l).self_of_nhds
  rw [hEq]
  exact spatialWordParameter_slice l hU hGU (p s) 0 hsU

end QG.Scalar.Geometry.Dirichlet
