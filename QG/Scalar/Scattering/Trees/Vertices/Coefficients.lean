import QG.Canonical.Scattering
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Smoothness of mixed coefficients and invariance under relabeling. -/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {ι κ V X : Type}
variable [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

def coordinateDerivative (i : ι) (f : (ι → ℝ) → V) (t : ι → ℝ) : V :=
  fderiv ℝ f t (Pi.single i 1)

private theorem contDiffAt_coordinateDerivative_family
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ∞ω}
    (i : ι) (F : X → (ι → ℝ) → V) (x : X) (t : ι → ℝ)
    (h : ContDiffAt ℝ (m + 1) (Function.uncurry F) (x, t)) :
    ContDiffAt ℝ m (Function.uncurry fun y => coordinateDerivative i (F y)) (x, t) := by
  have hfamily : ContDiffAt ℝ (m + 1)
      (Function.uncurry fun (z : X × (ι → ℝ)) u => F z.1 u) ((x, t), t) :=
    h.comp ((x, t), t) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  have hd := hfamily.fderiv_succ contDiffAt_snd
  exact hd.clm_apply contDiffAt_const

/-- Taking the mixed coefficient preserves smoothness in the external parameter. -/
theorem smooth_coefficient
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Finset ι) (F : X → (ι → ℝ) → V) (x : X)
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) (x, 0)) :
    ContDiffAt ℝ ∞ (fun y => coefficient A (F y)) x := by
  have hfold (l : List ι) :
      ContDiffAt ℝ ∞ (Function.uncurry fun y => l.foldr coordinateDerivative (F y)) (x, 0) := by
    induction l with
    | nil => exact h
    | cons i l ih =>
      exact contDiffAt_coordinateDerivative_family i
        (fun y => l.foldr coordinateDerivative (F y)) x 0 (by simpa using ih)
  exact (hfold A.toList).comp x (contDiffAt_id.prodMk contDiffAt_const)

theorem contDiffAt_foldr_coordinateDerivative
    (l : List ι) {f : (ι → ℝ) → V} {t : ι → ℝ} {m : ℕ∞ω}
    (h : ContDiffAt ℝ (m + (l.length : ℕ∞ω)) f t) :
    ContDiffAt ℝ m (l.foldr coordinateDerivative f) t := by
  induction l generalizing m with
  | nil => simpa using h
  | cons i l ih =>
    have htail : ContDiffAt ℝ (m + 1) (l.foldr coordinateDerivative f) t :=
      ih (by simpa [Nat.cast_succ, add_comm, add_left_comm, add_assoc] using h)
    exact (htail.fderiv_right_succ).clm_apply contDiffAt_const

private theorem coordinateDerivative_swap
    (i j : ι) {f : (ι → ℝ) → V} {t : ι → ℝ} (h : ContDiffAt ℝ 2 f t) :
    coordinateDerivative i (coordinateDerivative j f) t =
      coordinateDerivative j (coordinateDerivative i f) t := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) t :=
    (h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have happly (v w : ι → ℝ) :
      fderiv ℝ (fun u => fderiv ℝ f u w) t v =
        fderiv ℝ (fderiv ℝ f) t v w := by
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp [fderiv_const_apply]
  change fderiv ℝ (fun u => fderiv ℝ f u (Pi.single j 1)) t (Pi.single i 1) =
    fderiv ℝ (fun u => fderiv ℝ f u (Pi.single i 1)) t (Pi.single j 1)
  rw [happly, happly]
  exact (h.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

theorem foldr_coordinateDerivative_perm
    {l l' : List ι} (p : l.Perm l') {f : (ι → ℝ) → V} {t : ι → ℝ}
    (h : ContDiffAt ℝ (l.length : ℕ∞ω) f t) :
    l.foldr coordinateDerivative f t = l'.foldr coordinateDerivative f t := by
  induction p generalizing t with
  | nil => rfl
  | @cons i l l' _ ih =>
    have hlocal : ∀ᶠ u in 𝓝 t, ContDiffAt ℝ (l.length : ℕ∞ω) f u :=
      (h.of_le (by simp)).eventually (by simp)
    have heq : l.foldr coordinateDerivative f =ᶠ[𝓝 t] l'.foldr coordinateDerivative f :=
      hlocal.mono fun _ hu => ih hu
    exact congrArg (fun d : (ι → ℝ) →L[ℝ] V => d (Pi.single i 1)) heq.fderiv_eq
  | swap i j l =>
    exact coordinateDerivative_swap j i
      (contDiffAt_foldr_coordinateDerivative l (by simpa [Nat.cast_succ, add_comm, add_left_comm,
        add_assoc, one_add_one_eq_two] using h))
  | trans p _ ih₁ ih₂ =>
    exact (ih₁ h).trans (ih₂ (by rwa [← p.length_eq]))

private theorem foldr_coordinateDerivative_relabel [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (l : List ι) (f : (ι → ℝ) → V) :
    (l.map e).foldr coordinateDerivative (fun t => f (t ∘ e)) =
      fun t => l.foldr coordinateDerivative f (t ∘ e) := by
  let L : (κ → ℝ) ≃L[ℝ] (ι → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e.symm
  have hL (t : κ → ℝ) : L t = t ∘ e := by
    funext j
    change Equiv.piCongrLeft (fun _ : ι => ℝ) e.symm t j = t (e j)
    simp [Equiv.piCongrLeft_apply_eq_cast]
  have hsingle (i : ι) : L (Pi.single (e i) 1) = Pi.single i 1 := by
    ext j
    rw [hL]
    by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun hj => h (e.injective hj))]
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    funext t
    simp only [← hL]
    change fderiv ℝ ((l.foldr coordinateDerivative f) ∘ L) t (Pi.single (e i) 1) =
      fderiv ℝ (l.foldr coordinateDerivative f) (L t) (Pi.single i 1)
    rw [L.comp_right_fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (l.foldr coordinateDerivative f) (L t) (L (Pi.single (e i) 1)) = _
    rw [hsingle]

/-- A bijection of slots leaves the mixed coefficient unchanged. -/
theorem coefficient_invariant [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Finset ι) (f : (ι → ℝ) → V) (h : ContDiffAt ℝ ∞ f 0) :
    coefficient (A.map e.toEmbedding) (fun t => f (t ∘ e)) = coefficient A f := by
  have hp : (A.map e.toEmbedding).toList.Perm (A.toList.map e) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList A).map e.injective)).2 ?_
    intro i
    rw [Finset.mem_toList, Finset.mem_map, List.mem_map]
    simp only [Finset.mem_toList, Equiv.coe_toEmbedding]
  have hpull : ContDiffAt ℝ ∞ (fun t : κ → ℝ => f (t ∘ e)) 0 := by
    apply h.comp 0
    exact contDiffAt_pi.mpr fun i => contDiffAt_apply ℝ ℝ (e i) (0 : κ → ℝ)
  change (A.map e.toEmbedding).toList.foldr coordinateDerivative (fun t => f (t ∘ e)) 0 =
    A.toList.foldr coordinateDerivative f 0
  rw [foldr_coordinateDerivative_perm hp (hpull.of_le (by simp))]
  simpa using congrFun (foldr_coordinateDerivative_relabel e A.toList f) 0

end QG.Scalar.Scattering
