import QG.Scalar.Geometry.MassVariation.MassRayAuxJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Mixed differentiation on a jointly smooth local parameter chart. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

private theorem fderiv_slice_space {F : ℝ × Space3 → ℝ} {t : ℝ} {x : Space3}
    (h : DifferentiableAt ℝ F (t,x)) (i : Axis) :
    partialD (fun z => F (t,z)) i x = fderiv ℝ F (t,x) (0,axis i) := by
  have hA : HasFDerivAt (fun z : Space3 => (t,z))
      ((0 : Space3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space3)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hB := h.hasFDerivAt.comp x hA
  have he := congrArg (fun l : Space3 →L[ℝ] ℝ => l (axis i)) hB.fderiv
  simpa only [partialD, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using he

private theorem fderiv_slice_time {F : ℝ × Space3 → ℝ} {t : ℝ} {x : Space3}
    (h : DifferentiableAt ℝ F (t,x)) :
    deriv (fun s => F (s,x)) t = fderiv ℝ F (t,x) (1,0) := by
  have hA : HasFDerivAt (fun s : ℝ => (s,x))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space3)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hB := h.hasFDerivAt.comp t hA
  have he := congrArg (fun l : ℝ →L[ℝ] ℝ => l 1) hB.fderiv
  simpa only [fderiv_apply_one_eq_deriv, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply] using he

/-- Taking one spatial derivative costs one order of joint regularity. -/
theorem contDiffOn_partialD_of_joint {F : ℝ × Space3 → ℝ} {I : Set ℝ} {n : ℕ}
    (hI : IsOpen I) (hF : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) F (I ×ˢ (univ : Set Space3)))
    (i : Axis) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => partialD (fun x => F (p.1,x)) i p.2)
      (I ×ˢ (univ : Set Space3)) := by
  have hU : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
  have hc := (hF.fderiv_of_isOpen hU (m := n) le_rfl).clm_apply
    (g := fun _ => (0,axis i)) contDiffOn_const
  apply hc.congr
  rintro ⟨t,x⟩ ht
  exact fderiv_slice_space ((hF.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)) i

/-- The fixed-coordinate spatial derivative is continuous on the product
of an open parameter set and physical space for a joint (C^1) field. -/
theorem continuousOn_partialD_of_joint_contDiff {F : ℝ × Space3 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hF : ContDiffOn ℝ 1 F (I ×ˢ (univ : Set Space3))) (i : Axis) :
    ContinuousOn (fun p : ℝ × Space3 => partialD (fun x => F (p.1,x)) i p.2)
      (I ×ˢ (univ : Set Space3)) :=
  (contDiffOn_partialD_of_joint hI (n := 0) (by simpa only [Nat.cast_zero, zero_add] using hF) i).continuousOn

private theorem contDiffOn_timeDeriv_of_joint {F : ℝ × Space3 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) {n : ℕ}
    (hF : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) F (I ×ˢ (univ : Set Space3))) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => deriv (fun t => F (t,p.2)) p.1)
      (I ×ˢ (univ : Set Space3)) := by
  have hU : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
  have hc := (hF.fderiv_of_isOpen hU (m := n) le_rfl).clm_apply
    (g := fun _ => (1,0)) contDiffOn_const
  apply hc.congr
  rintro ⟨t,x⟩ ht
  exact fderiv_slice_time ((hF.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp))

theorem contDiffOn_iterated_timeDeriv_of_joint {F : ℝ × Space3 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) {n k : ℕ}
    (hF : ContDiffOn ℝ ((n + k : ℕ) : WithTop ℕ∞) F (I ×ˢ (univ : Set Space3))) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => iteratedDeriv k (fun t => F (t,p.2)) p.1)
      (I ×ˢ (univ : Set Space3)) := by
  induction k generalizing n with
  | zero => simpa only [Nat.add_zero, iteratedDeriv_zero] using hF
  | succ k ih =>
    have he : n + 1 + k = n + (k + 1) := by omega
    have hp := ih (n := n + 1) (he.symm ▸ hF)
    have hp' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1)
        (fun p : ℝ × Space3 => iteratedDeriv k (fun t => F (t,p.2)) p.1)
        (I ×ˢ (univ : Set Space3)) := by simpa only [Nat.cast_add, Nat.cast_one] using hp
    simpa only [iteratedDeriv_succ] using contDiffOn_timeDeriv_of_joint hI hp'

/-- Joint (C^2) on the open chart identifies the time derivative of the
physical spatial gradient with the spatial gradient of the time jet. -/
theorem hasDerivAt_partialD_of_joint_contDiff {F : ℝ × Space3 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hF : ContDiffOn ℝ 2 F (I ×ˢ (univ : Set Space3)))
    {t : ℝ} (ht : t ∈ I) (x : Space3) (i : Axis) :
    HasDerivAt (fun s => partialD (fun z => F (s,z)) i x)
      (partialD (fun z => deriv (fun s => F (s,z)) t) i x) t := by
  let U : Set (ℝ × Space3) := I ×ˢ univ
  let p := (t,x)
  let T : ℝ × Space3 := (1,0)
  let X : ℝ × Space3 := (0,axis i)
  have hU : IsOpen U := hI.prod isOpen_univ
  have hAt (s : ℝ) (hs : s ∈ I) (z : Space3) : ContDiffAt ℝ 2 F (s,z) :=
    hF.contDiffAt (hU.mem_nhds ⟨hs, mem_univ z⟩)
  have hD := ((hAt t ht x).fderiv_right (m := 1) le_rfl).differentiableAt (by norm_num)
  have hX : DifferentiableAt ℝ (fun q => fderiv ℝ F q X) p :=
    hD.clm_apply (differentiableAt_const X)
  have hT : DifferentiableAt ℝ (fun q => fderiv ℝ F q T) p :=
    hD.clm_apply (differentiableAt_const T)
  have heX : (fun s => partialD (fun z => F (s,z)) i x) =ᶠ[𝓝 t]
      fun s => fderiv ℝ F (s,x) X :=
    mem_of_superset (hI.mem_nhds ht) fun s hs =>
      fderiv_slice_space ((hAt s hs x).differentiableAt (by norm_num)) i
  have heT : (fun z => deriv (fun s => F (s,z)) t) = fun z => fderiv ℝ F (t,z) T :=
    funext fun z => fderiv_slice_time ((hAt t ht z).differentiableAt (by norm_num))
  have hA : HasFDerivAt (fun s : ℝ => (s,x))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space3)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hh := hX.hasFDerivAt.comp t hA
  have hdt : HasDerivAt (fun s => fderiv ℝ F (s,x) X)
      (fderiv ℝ (fun q => fderiv ℝ F q X) p T) t := by
    simpa only [Function.comp_def, p, T,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply] using hh.hasDerivAt
  have happly (u w : ℝ × Space3) :
      fderiv ℝ (fun q => fderiv ℝ F q w) p u = fderiv ℝ (fderiv ℝ F) p u w := by
    rw [fderiv_clm_apply hD (differentiableAt_const w)]
    simp [fderiv_const_apply, p]
  rw [heT, fderiv_slice_space hT i, happly]
  rw [happly] at hdt
  rw [(hAt t ht x).isSymmSndFDerivAt (by norm_num) |>.eq X T]
  exact hdt.congr_of_eventuallyEq heX

/-- Joint regularity through (k+2) supplies the mixed derivative of order
(k+1) in the parameter and order one in physical space. -/
theorem hasDerivAt_iterated_partialD_of_joint {F : ℝ × Space3 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (k : ℕ)
    (hF : ContDiffOn ℝ ((2 + k : ℕ) : WithTop ℕ∞) F (I ×ˢ (univ : Set Space3)))
    {t : ℝ} (ht : t ∈ I) (x : Space3) (i : Axis) :
    HasDerivAt (fun s => partialD (fun z => iteratedDeriv k (fun u => F (u,z)) s) i x)
      (partialD (fun z => iteratedDeriv (k+1) (fun u => F (u,z)) t) i x) t := by
  have h := contDiffOn_iterated_timeDeriv_of_joint hI (n := 2) hF
  simpa only [iteratedDeriv_succ] using hasDerivAt_partialD_of_joint_contDiff hI h ht x i

/-- Time jets of the spatial derivative agree with spatial derivatives of
the pointwise time jets through order (k) for a joint (C^(k+1)) field. -/
theorem iteratedDeriv_partialD_of_joint {F : ℝ × Space3 → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (k : ℕ)
    (hF : ContDiffOn ℝ ((1 + k : ℕ) : WithTop ℕ∞) F (I ×ˢ (univ : Set Space3)))
    {t : ℝ} (ht : t ∈ I) (x : Space3) (i : Axis) :
    iteratedDeriv k (fun s => partialD (fun z => F (s,z)) i x) t =
      partialD (fun z => iteratedDeriv k (fun u => F (u,z)) t) i x := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have he : (fun s => iteratedDeriv k (fun a => partialD (fun z => F (a,z)) i x) s) =ᶠ[𝓝 t]
        fun s => partialD (fun z => iteratedDeriv k (fun u => F (u,z)) s) i x :=
      mem_of_superset (hI.mem_nhds ht) fun s hs => ih (hF.of_le (by exact_mod_cast Nat.le_succ (1+k))) hs
    have hn : 2 + k = 1 + (k + 1) := by omega
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact (hasDerivAt_iterated_partialD_of_joint hI k (hn.symm ▸ hF) ht x i).deriv


end QG.Scalar.Geometry.Dirichlet
