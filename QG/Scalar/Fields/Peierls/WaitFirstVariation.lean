import QG.Scalar.Fields.Returns.Laws.ScaledHistory
import QG.Scalar.Fields.Flight.Screen.VacuumGradient
import QG.Scalar.Fields.Operators.FreeFlightDerivative
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique

/-! The vacuum first variation of each actual canonical wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Canonical.TangentBuffer Canonical.BH.RegularFlow Boson
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem partial_parameter {F : ℝ × ℝ → E} {b t : ℝ}
    (h : DifferentiableAt ℝ F (b,t)) :
    HasDerivAt (fun u => F (u,t)) (fderiv ℝ F (b,t) (1,0)) b :=
  h.hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_id' b).prodMk (hasDerivAt_const b t))

private theorem partial_time {F : ℝ × ℝ → E} {b t : ℝ}
    (h : DifferentiableAt ℝ F (b,t)) :
    HasDerivAt (fun s => F (b,s)) (fderiv ℝ F (b,t) (0,1)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t b).prodMk (hasDerivAt_id' t))

private theorem partial_of_fderiv {F : ℝ × ℝ → E} {q : ℝ × ℝ}
    (h : DifferentiableAt ℝ (fderiv ℝ F) q) (v : ℝ × ℝ) :
    HasFDerivAt (fun x => fderiv ℝ F x v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ F) q)) q :=
  (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp q h.hasFDerivAt

variable {c : Constants} {C : Chart c}

/-- The first variation of a buffered wait about vacuum is the exact
Fourier free flight on the order-two energy coordinates. -/
theorem buffered_wait_first (e : Canonical.Evolution C) {y : ℝ → Amp}
    {U : Set ℝ} {δ : ℝ}
    (N : Neighbourhood c e.radius e.grad e.lift e.flow y 0 U δ (e.time / δ))
    (hδ : δ ∈ Ioc 0 e.small) (hsize : xNorm 6 (y 0) ≤ δ) (hy₀ : y 0 =ᵐ[volume] 0)
    {v : Amp} (hv : X 2 v) (hfirst : HasDerivAt (coordinates 2 ∘ y) (coordinates 2 v) 0)
    {t : ℝ} (ht : |t| ≤ e.time / δ) :
    HasDerivAt (fun b => coordinates 2 (e.flow (y b) t)) (coordinates 2 (freeFlight t v)) 0 := by
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension e
  let T := e.time / δ
  let I := Ioo (-N.horizon) N.horizon
  let F (q : ℝ × ℝ) := coordinates 2 (e.flow (y q.1) q.2)
  let D (s : ℝ) := fderiv ℝ F (0,s) (1,0)
  have hT : 0 < T := div_pos e.positive.2.2.1 hδ.1
  have hI : IsOpen I := isOpen_Ioo
  have hTI : Icc (-T) T ⊆ I := fun s hs => N.publicTime (abs_le.mpr hs)
  have hI₀ : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hO : IsOpen (N.domain ×ˢ I) := N.openDomain.prod hI
  have hF : ContDiffOn ℝ ∞ F (N.domain ×ˢ I) := N.planes 2
  have hFat {b s : ℝ} (hb : b ∈ N.domain) (hs : s ∈ I) : ContDiffAt ℝ ∞ F (b,s) :=
    (hF (b,s) ⟨hb, hs⟩).contDiffAt (hO.mem_nhds ⟨hb, hs⟩)
  have hD (s : ℝ) (hs : s ∈ I) : HasDerivAt (fun b => F (b,s)) (D s) 0 :=
    partial_parameter ((hFat N.centre hs).differentiableAt (by simp))
  have hDc : ContinuousOn D I := by
    have hc := ((hF.fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).continuousOn
    exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => ⟨N.centre, hs⟩)
  have hsol {b s : ℝ} (hb : b ∈ N.domain) (hs : s ∈ I) :=
    (N.equation b hb).2.2.1.2 s (Ioo_subset_Icc_self hs)
  have hmem (s : ℝ) (hs : s ∈ I) : D s ∈ freeSpace := by
    have hnear := (eventually_mem_set.mpr (N.openDomain.mem_nhds N.centre)).filter_mono
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    apply freeSpace_closed.mem_of_tendsto (hD s hs).tendsto_slope_zero
    filter_upwards [hnear] with b hb
    simp only [zero_add]
    exact freeSpace.smul_mem b⁻¹ (freeSpace.sub_mem
      (coordinates_mem_freeSpace (hsol hb hs).1.1) (coordinates_mem_freeSpace (hsol N.centre hs).1.1))
  have hF₀ (s : ℝ) (hs : s ∈ Icc (-T) T) : F (0,s) = 0 := by
    have hzero := (e.evolution (y 0) δ (N.equation 0 N.centre).1 hsize hδ).2.1 _
      (zero_development e hy₀ T) s (abs_le.mpr hs)
    exact (Canonical.SmallBranch.coordinates_congr (hsol N.centre (hTI hs)).1.1 (x_zero 2)
      hzero.symm).trans (coordinates_zero 2)
  have hinit : D 0 = coordinates 2 v := by
    have heq : (fun b => F (b,0)) =ᶠ[𝓝 0] coordinates 2 ∘ y := by
      filter_upwards [eventually_mem_set.mpr (N.openDomain.mem_nhds N.centre)] with b hb
      exact Canonical.SmallBranch.coordinates_congr (hsol hb (hTI hI₀)).1.1
        ((N.equation b hb).1 2) (N.equation b hb).2.2.1.1
    exact (hD 0 (hTI hI₀)).unique (hfirst.congr_of_eventuallyEq heq)
  have htime (n : ℕ) (s : ℝ) (hs : s ∈ Ioo (-T) T) :
      HasDerivAt (fun a => cutP n (D a)) (cutJ n (cutP n (D s))) s := by
    have hsI := hTI (Ioo_subset_Icc_self hs)
    let Q := fun q : ℝ × ℝ => fderiv ℝ F q (0,1)
    have hFd := hFat N.centre hsI
    have hh : DifferentiableAt ℝ (fderiv ℝ F) (0,s) :=
      (hFd.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hDs := partial_time (partial_of_fderiv hh ((1 : ℝ), 0)).differentiableAt
    have hQs := partial_parameter (partial_of_fderiv hh ((0 : ℝ), 1)).differentiableAt
    have hsym := (hFd.isSymmSndFDerivAt (by simp)).eq ((1 : ℝ), 0) ((0 : ℝ), 1)
    have hDs' : HasDerivAt D (fderiv ℝ (fderiv ℝ F) (0,s) (0,1) (1,0)) s := by
      simpa only [D, (partial_of_fderiv hh ((1 : ℝ), 0)).fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hDs
    have hQs' : HasDerivAt (fun b => Q (b,s))
        (fderiv ℝ (fderiv ℝ F) (0,s) (1,0) (0,1)) 0 := by
      simpa only [Q, (partial_of_fderiv hh ((0 : ℝ), 1)).fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using hQs
    have hGe : HasFDerivAt G (fderiv ℝ G 0) (F (0,s)) := by
      rw [hF₀ s (Ioo_subset_Icc_self hs)]
      exact hG.differentiableAt.hasFDerivAt
    have hgrad := hGe.comp_hasDerivAt 0 (hD s hsI)
    have hR : (fun b => cutP n (Q (b,s))) =ᶠ[𝓝 0]
        fun b => cutJ n (G (F (b,s))) := by
      filter_upwards [eventually_mem_set.mpr (N.openDomain.mem_nhds N.centre)] with b hb
      have htder := solves_coordinates_hasDerivAt (N.equation b hb).2.2.1 2 s
        (Ioo_subset_Icc_self hsI)
      have he := (partial_time ((hFat hb hsI).differentiableAt (by simp))).unique htder
      have hball := (hsol hb hsI).1
      have hgradX := (e.analytic _ hball).1
      have hvf := ((hsol hb hsI).2.2 2).1
      change cutP n (fderiv ℝ F (b,s) (0,1)) =
        cutJ n (G (coordinates 2 (e.flow (y b) s)))
      rw [he, cutP_apply n hvf, hGeq _ hball, cutJ_apply n hgradX, energyCutoff_vectorField]
    have hk := ((cutJ n).hasFDerivAt.comp_hasDerivAt 0 hgrad).congr_of_eventuallyEq hR
    have he := ((cutP n).hasFDerivAt.comp_hasDerivAt 0 hQs').unique hk
    rw [hsym] at he
    have hall := hGid (D s) (hmem s hsI)
    have hcut : cutJ n (cutP n (D s)) = cutJ n (D s) := by
      obtain ⟨u, hu, heu⟩ := freeSpace_realize (hmem s hsI)
      rw [← heu, cutP_apply n hu, cutJ_apply n (energyCutoff_smooth hu n 2),
        energyCutoff_idem, cutJ_apply n hu]
    have hct := (cutP n).hasFDerivAt.comp_hasDerivAt s hDs'
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, he, hall, hcut] using hct
  have hmatch (n : ℕ) :
      cutP n (D t) = coordinates 2 (freeFlight t (energyCutoff n v)) := by
    let f := fun s => cutP n (D s)
    let g := fun s => coordinates 2 (freeFlight s (energyCutoff n v))
    have hgd (s : ℝ) : HasDerivAt g (cutJ n (g s)) s := freeFlight_cutoff_hasDerivAt n hv s
    have hfc : ContinuousOn f (Icc (-T) T) :=
      (cutP n).continuous.comp_continuousOn (hDc.mono hTI)
    have hgc : ContinuousOn g (Icc (-T) T) :=
      (continuous_iff_continuousAt.mpr fun s => (hgd s).continuousAt).continuousOn
    have h₀ : f 0 = g 0 := by simp only [f, g, hinit, cutP_apply n hv, freeFlight_zero]
    have huniq := ODE_solution_unique_of_mem_Icc
      (s := fun _ => univ) (v := fun _ => cutJ n) (K := ‖cutJ n‖₊) (f := f) (g := g)
      (fun _ _ => (cutJ n).lipschitzWith.lipschitzOnWith)
      (show (0 : ℝ) ∈ Ioo (-T) T from ⟨by linarith, hT⟩)
      hfc (htime n) (fun _ _ => mem_univ _) hgc (fun s _ => hgd s) (fun _ _ => mem_univ _) h₀
    exact huniq (abs_le.mp ht)
  have htI := hTI (abs_le.mp ht)
  obtain ⟨u, hu, heu⟩ := freeSpace_realize (hmem t htI)
  have heq : D t = coordinates 2 (freeFlight t v) := by
    have h₁ := coordinates_cutoff_tendsto hu
    rw [heu] at h₁
    exact tendsto_nhds_unique h₁ ((coordinates_cutoff_tendsto (freeFlight_X t hv)).congr
      fun n => by rw [← freeFlight_cutoff, ← hmatch, ← heu, cutP_apply n hu])
  exact heq ▸ hD t htI

end QG.Scalar.Fields
