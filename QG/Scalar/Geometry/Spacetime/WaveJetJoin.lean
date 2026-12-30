import QG.Scalar.Fields.Reconstruction.WaveJointRegularity
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! A signed wave joins across its Cauchy date when the two spatial jet
families and their time derivatives agree there. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open ScalarModel Fields

private theorem hasDerivAt_of_join {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a t b : ℝ} (hat : a < t) (htb : t < b) {f g : ℝ → E}
    (hfl : ContinuousOn f (Icc a t)) (hfr : ContinuousOn f (Icc t b))
    (hgl : ContinuousOn g (Icc a t)) (hgr : ContinuousOn g (Icc t b))
    (hdl : ∀ u ∈ Ioo a t, HasDerivAt f (g u) u)
    (hdr : ∀ u ∈ Ioo t b, HasDerivAt f (g u) u) :
    HasDerivAt f (g t) t := by
  have hright : Ioo t b ∈ 𝓝[>] t := Ioo_mem_nhdsGT htb
  have hleft : Ioo a t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hat
  have hr : HasDerivWithinAt f (g t) (Ici t) t := by
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun u hu => (hdr u hu).differentiableAt.differentiableWithinAt)
      ((hfr t ⟨le_rfl, htb.le⟩).mono Ioo_subset_Icc_self) hright
    have hsub : Icc t b ∈ 𝓝[>] t := Filter.mem_of_superset hright Ioo_subset_Icc_self
    apply ((hgr t ⟨le_rfl, htb.le⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hsub))).congr'
    exact Filter.mem_of_superset hright fun u hu => (hdr u hu).deriv.symm
  have hl : HasDerivWithinAt f (g t) (Iic t) t := by
    apply hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun u hu => (hdl u hu).differentiableAt.differentiableWithinAt)
      ((hfl t ⟨hat.le, le_rfl⟩).mono Ioo_subset_Icc_self) hleft
    have hsub : Icc a t ∈ 𝓝[<] t := Filter.mem_of_superset hleft Ioo_subset_Icc_self
    apply ((hgl t ⟨hat.le, le_rfl⟩).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hsub))).congr'
    exact Filter.mem_of_superset hleft fun u hu => (hdl u hu).deriv.symm
  exact (hasDerivAt_iff_hasFDerivAt.mpr ((hl.hasFDerivWithinAt.union hr.hasFDerivWithinAt).hasFDerivAt
    (by rw [Iic_union_Ici]; exact univ_mem)))

private def joinAt {E : Type*} (t : ℝ) (l r : Four → E) (p : Four) : E :=
  if p.1 < t then l p else r p

private theorem joinAt_left {E : Type*} {t : ℝ} {l r : Four → E}
    (h : ∀ x, l (t,x) = r (t,x)) {p : Four} (hp : p.1 ≤ t) :
    joinAt t l r p = l p := by
  rcases hp.lt_or_eq with hlt | he
  · exact ite_eq_left hlt
  · obtain ⟨u,x⟩ := p
    change u = t at he
    subst u
    simpa only [joinAt, lt_irrefl, ite_false] using (h x).symm

private theorem joinAt_right {E : Type*} {t : ℝ} {l r : Four → E} {p : Four}
    (hp : t ≤ p.1) : joinAt t l r p = r p :=
  ite_eq_right hp.not_gt

private theorem joinAt_continuousOn {E : Type*} [TopologicalSpace E] {a t b : ℝ}
    {l r : Four → E}
    (hl : ContinuousOn l (Icc a t ×ˢ univ)) (hr : ContinuousOn r (Icc t b ×ˢ univ))
    (he : ∀ x, l (t,x) = r (t,x)) :
    ContinuousOn (joinAt t l r) (Icc a b ×ˢ univ) := by
  have h := (hl.congr fun _ hp => joinAt_left he hp.1.2).union_of_isClosed
    (hr.congr fun _ hp => joinAt_right hp.1.1)
    (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ)
  apply h.mono
  intro p hp
  exact (le_total p.1 t).elim (fun hle => Or.inl ⟨⟨hp.1.1, hle⟩, hp.2⟩)
    (fun hge => Or.inr ⟨⟨hge, hp.1.2⟩, hp.2⟩)

/-- Join the continuous spatial jet representatives of two signed wave
solutions and recover their joint smoothness on the whole open slab. -/
theorem join_wave_spacetime_jets {ι : Type*} [Fintype ι] {a t b : ℝ}
    (hat : a < t) (htb : t < b) (s : WaveSmoothSystem ι) (f : ι → Four → ℂ)
    (vL rL vR rR : List Axis → ι → Four → ℂ)
    (hA : ∀ k i j, ContDiffOn ℝ ∞ (fun p : Four => ((s.principal k i j).point [] p.1 p.2 : ℂ))
      (Ioo a b ×ˢ univ))
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p : Four => ((s.lower i j).point [] p.1 p.2 : ℂ))
      (Ioo a b ×ˢ univ))
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ioo a b ×ˢ univ))
    (hl : ∀ w i, ContinuousOn (vL w i) (Icc a t ×ˢ univ))
    (hr : ∀ w i, ContinuousOn (vR w i) (Icc t b ×ˢ univ))
    (hlr : ∀ w i, ContinuousOn (rL w i) (Icc a t ×ˢ univ))
    (hrr : ∀ w i, ContinuousOn (rR w i) (Icc t b ×ˢ univ))
    (hVl : ∀ u ∈ Icc a t, ∀ w i, Differentiable ℝ (fun x => vL w i (u,x)))
    (hVr : ∀ u ∈ Icc t b, ∀ w i, Differentiable ℝ (fun x => vR w i (u,x)))
    (hRl : ∀ u ∈ Icc a t, ∀ w i, Differentiable ℝ (fun x => rL w i (u,x)))
    (hRr : ∀ u ∈ Icc t b, ∀ w i, Differentiable ℝ (fun x => rR w i (u,x)))
    (hxVl : ∀ u ∈ Icc a t, ∀ w i j x, fderiv ℝ (fun y => vL w i (u,y)) x (axis j) =
      vL (w ++ [j]) i (u,x))
    (hxVr : ∀ u ∈ Icc t b, ∀ w i j x, fderiv ℝ (fun y => vR w i (u,y)) x (axis j) =
      vR (w ++ [j]) i (u,x))
    (hxRl : ∀ u ∈ Icc a t, ∀ w i j x, fderiv ℝ (fun y => rL w i (u,y)) x (axis j) =
      rL (w ++ [j]) i (u,x))
    (hxRr : ∀ u ∈ Icc t b, ∀ w i j x, fderiv ℝ (fun y => rR w i (u,y)) x (axis j) =
      rR (w ++ [j]) i (u,x))
    (htl : ∀ u ∈ Ioo a t, ∀ w i x, HasDerivAt (fun z => vL w i (z,x)) (rL w i (u,x)) u)
    (htr : ∀ u ∈ Ioo t b, ∀ w i x, HasDerivAt (fun z => vR w i (z,x)) (rR w i (u,x)) u)
    (hel : ∀ i p, p ∈ Icc a t ×ˢ (univ : Set Space3) → rL [] i p = s.pointRhs f vL i p)
    (her : ∀ i p, p ∈ Icc t b ×ˢ (univ : Set Space3) → rR [] i p = s.pointRhs f vR i p)
    (hdata : ∀ i x, vL [] i (t,x) = vR [] i (t,x)) :
    ∃ v : List Axis → ι → Four → ℂ,
      (∀ i x, v [] i (t,x) = vR [] i (t,x)) ∧
      (∀ w i, ContDiffOn ℝ ∞ (v w i) (Ioo a b ×ˢ univ)) ∧
      (∀ u ∈ Ioo a b, ∀ w i j x, fderiv ℝ (fun y => v w i (u,y)) x (axis j) =
        v (w ++ [j]) i (u,x)) ∧
      ∀ u ∈ Ioo a b, ∀ i x, HasDerivAt (fun z => v [] i (z,x)) (s.pointRhs f v i (u,x)) u := by
  let v w i := joinAt t (vL w i) (vR w i)
  let r w i := joinAt t (rL w i) (rR w i)
  have htL : t ∈ Icc a t := ⟨hat.le, le_rfl⟩
  have htR : t ∈ Icc t b := ⟨le_rfl, htb.le⟩
  have hvSeam (w : List Axis) (i : ι) (x : Space3) : vL w i (t,x) = vR w i (t,x) := by
    induction w using List.reverseRecOn generalizing x with
    | nil => exact hdata i x
    | append_singleton w j ih =>
      exact (hxVl t htL w i j x).symm.trans
        ((congrArg (fun q : Space3 → ℂ => fderiv ℝ q x (axis j)) (funext ih)).trans
          (hxVr t htR w i j x))
  have hrSeam (w : List Axis) (i : ι) (x : Space3) : rL w i (t,x) = rR w i (t,x) := by
    induction w using List.reverseRecOn generalizing x with
    | nil =>
      rw [hel i (t,x) ⟨htL,mem_univ _⟩, her i (t,x) ⟨htR,mem_univ _⟩]
      simp only [WaveSmoothSystem.pointRhs, hvSeam]
    | append_singleton w j ih =>
      exact (hxRl t htL w i j x).symm.trans
        ((congrArg (fun q : Space3 → ℂ => fderiv ℝ q x (axis j)) (funext ih)).trans
          (hxRr t htR w i j x))
  have hcv : ∀ w i, ContinuousOn (v w i) (Icc a b ×ˢ univ) := fun w i =>
    joinAt_continuousOn (hl w i) (hr w i) (hvSeam w i)
  have hcr : ∀ w i, ContinuousOn (r w i) (Icc a b ×ˢ univ) := fun w i =>
    joinAt_continuousOn (hlr w i) (hrr w i) (hrSeam w i)
  have hv (u : ℝ) (hu : u ∈ Ioo a b) (w : List Axis) (i : ι) :
      Differentiable ℝ (fun x => v w i (u,x)) := by
    by_cases h : u < t
    · simpa only [v, joinAt, ite_eq_left h] using hVl u ⟨hu.1.le,h.le⟩ w i
    · simpa only [v, joinAt, ite_eq_right h] using hVr u ⟨le_of_not_gt h,hu.2.le⟩ w i
  have hR (u : ℝ) (hu : u ∈ Ioo a b) (w : List Axis) (i : ι) :
      Differentiable ℝ (fun x => r w i (u,x)) := by
    by_cases h : u < t
    · simpa only [r, joinAt, ite_eq_left h] using hRl u ⟨hu.1.le,h.le⟩ w i
    · simpa only [r, joinAt, ite_eq_right h] using hRr u ⟨le_of_not_gt h,hu.2.le⟩ w i
  have hx (u : ℝ) (hu : u ∈ Ioo a b) (w : List Axis) (i : ι) (j : Axis) (x : Space3) :
      fderiv ℝ (fun y => v w i (u,y)) x (axis j) = v (w ++ [j]) i (u,x) := by
    by_cases h : u < t
    · simpa only [v, joinAt, ite_eq_left h] using hxVl u ⟨hu.1.le,h.le⟩ w i j x
    · simpa only [v, joinAt, ite_eq_right h] using hxVr u ⟨le_of_not_gt h,hu.2.le⟩ w i j x
  have hxr (u : ℝ) (hu : u ∈ Ioo a b) (w : List Axis) (i : ι) (j : Axis) (x : Space3) :
      fderiv ℝ (fun y => r w i (u,y)) x (axis j) = r (w ++ [j]) i (u,x) := by
    by_cases h : u < t
    · simpa only [r, joinAt, ite_eq_left h] using hxRl u ⟨hu.1.le,h.le⟩ w i j x
    · simpa only [r, joinAt, ite_eq_right h] using hxRr u ⟨le_of_not_gt h,hu.2.le⟩ w i j x
  have hD (w : List Axis) (i : ι) (x : Space3) :
      ∀ u ∈ Ioo a b, HasDerivAt (fun z => v w i (z,x)) (r w i (u,x)) u := by
    have hl' (u : ℝ) (hu : u ∈ Ioo a t) :
        HasDerivAt (fun z => v w i (z,x)) (r w i (u,x)) u := by
      rw [show r w i (u,x) = rL w i (u,x) from ite_eq_left hu.2]
      apply (htl u hu w i x).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hu.2] with z hz
      exact ite_eq_left (show z < t from hz)
    have hr' (u : ℝ) (hu : u ∈ Ioo t b) :
        HasDerivAt (fun z => v w i (z,x)) (r w i (u,x)) u := by
      rw [show r w i (u,x) = rR w i (u,x) from ite_eq_right hu.1.not_gt]
      apply (htr u hu w i x).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hu.1] with z hz
      exact ite_eq_right (lt_asymm (show t < z from hz))
    have hline {S : Set ℝ} {F : Four → ℂ} (hF : ContinuousOn F (Icc a b ×ˢ univ))
        (hS : S ⊆ Icc a b) : ContinuousOn (fun z => F (z,x)) S :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun z hz => ⟨hS hz,mem_univ _⟩)
    intro u hu
    rcases lt_trichotomy u t with h | rfl | h
    · exact hl' u ⟨hu.1,h⟩
    · exact hasDerivAt_of_join hat htb
        (hline (hcv w i) (Icc_subset_Icc le_rfl htb.le))
        (hline (hcv w i) (Icc_subset_Icc hat.le le_rfl))
        (hline (hcr w i) (Icc_subset_Icc le_rfl htb.le))
        (hline (hcr w i) (Icc_subset_Icc hat.le le_rfl)) hl' hr'
    · exact hr' u ⟨h,hu.2⟩
  have he (i : ι) (p : Four) (hp : p ∈ Ioo a b ×ˢ (univ : Set Space3)) :
      r [] i p = s.pointRhs f v i p := by
    by_cases h : p.1 < t
    · simpa only [r, v, joinAt, WaveSmoothSystem.pointRhs, ite_eq_left h] using
        hel i p ⟨⟨hp.1.1.le,h.le⟩,hp.2⟩
    · simpa only [r, v, joinAt, WaveSmoothSystem.pointRhs, ite_eq_right h] using
        her i p ⟨⟨le_of_not_gt h,hp.1.2.le⟩,hp.2⟩
  refine ⟨v, fun i x => joinAt_right (p := (t,x)) le_rfl, ?_, hx, ?_⟩
  · exact wave_spacetime_smooth_from_jets isOpen_Ioo s f v r hA hB hf
      (fun w i => (hcv w i).mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) hv hR hx hxr
      (fun u hu w i x => hD w i x u hu) he
  · intro u hu i x
    exact (hD [] i x u hu).congr_deriv (he i (u,x) ⟨hu,mem_univ _⟩)

end QG.Scalar.Geometry
