import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedAffineSlab

/-! A common smooth endpoint for the affine arcs and the parallel screen.
The time domain is open even when the tested segment is closed. -/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Area.Sky

open QG.Scalar.Laboratory
open private compactTube_vectorField from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedAffineSlab

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A solution on a compact segment with both endpoints of the queried
motion strictly inside. -/
def Arc (f : X → X) (V : Set X) (p : X × ℝ) (z : ℝ → X) : Prop :=
  z 0 = p.1 ∧ ∃ l u : ℝ, (0 : ℝ) ∈ Ioo l u ∧ p.2 ∈ Ioo l u ∧
    ∀ s ∈ Icc l u, z s ∈ V ∧ HasDerivAt z (f (z s)) s

def reach (f : X → X) (V : Set X) : Set (X × ℝ) := {p | ∃ z, Arc f V p z}

private def regular (f : X → X) : Set X := interior {x | ContDiffAt ℝ 1 f x}

/-- Pick only once, independently of the tube, time bound and
differentiability order used to certify the arc. -/
def endpoint (f : X → X) (p : X × ℝ) : X :=
  Classical.epsilon (Arc f (regular f) p) p.2

variable {f : X → X} {V : Set X} {p : X × ℝ} {z : ℝ → X}

omit [FiniteDimensional ℝ X] in
private theorem Arc.regular_of (hz : Arc f V p z) (hV : IsOpen V)
    (hf : ContDiffOn ℝ 1 f V) : Arc f (regular f) p z := by
  have h : V ⊆ regular f := interior_maximal (fun _ hx =>
    hf.contDiffAt (hV.mem_nhds hx)) hV
  obtain ⟨h0,l,u,hlu,ht,hs⟩ := hz
  exact ⟨h0,l,u,hlu,ht,fun s h' => ⟨h (hs s h').1,(hs s h').2⟩⟩

private theorem Arc.unique {y : ℝ → X} (hz : Arc f (regular f) p z)
    (hy : Arc f (regular f) p y) : z p.2 = y p.2 := by
  obtain ⟨hz₀,l,u,h0,ht,hz⟩ := hz
  obtain ⟨hy₀,l',u',h0',ht',hy⟩ := hy
  let I := Icc (max l l') (min u u')
  have hZero : (0 : ℝ) ∈ Ioo (max l l') (min u u') :=
    ⟨max_lt h0.1 h0'.1, lt_min h0.2 h0'.2⟩
  have hTime : p.2 ∈ I := ⟨(max_lt ht.1 ht'.1).le, (lt_min ht.2 ht'.2).le⟩
  have hI : I ⊆ Icc l u := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hI' : I ⊆ Icc l' u' := Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
  have hcz := HasDerivAt.continuousOn fun s (hs : s ∈ I) => (hz s (hI hs)).2
  have hcy := HasDerivAt.continuousOn fun s (hs : s ∈ I) => (hy s (hI' hs)).2
  let K := z '' I ∪ y '' I
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hcz).union
    (isCompact_Icc.image_of_continuousOn hcy)
  have hKV : K ⊆ regular f := by
    rintro _ (⟨s,hs,rfl⟩ | ⟨s,hs,rfl⟩)
    · exact (hz s (hI hs)).1
    · exact (hy s (hI' hs)).1
  have hf : ContDiffOn ℝ (1 : ℕ) f (regular f) :=
    fun a ha => (show ContDiffAt ℝ 1 f a from interior_subset ha).contDiffWithinAt
  obtain ⟨O,F,_,M,_,hKO,_,hEq,_,_,hLip⟩ :=
    compactTube_vectorField (by decide : (1:ℕ) ≤ 1) isOpen_interior hK hKV hf
  refine ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ => univ) (K := M)
    (fun _ _ => hLip.lipschitzOnWith) hZero hcz ?_ (fun _ _ => mem_univ _) hcy ?_
    (fun _ _ => mem_univ _) (hz₀.trans hy₀.symm) hTime
  · intro s hs
    rw [hEq (hKO (Or.inl ⟨s,Ioo_subset_Icc_self hs,rfl⟩))]
    exact (hz s (hI (Ioo_subset_Icc_self hs))).2
  · intro s hs
    rw [hEq (hKO (Or.inr ⟨s,Ioo_subset_Icc_self hs,rfl⟩))]
    exact (hy s (hI' (Ioo_subset_Icc_self hs))).2

theorem Arc.endpoint_eq (hz : Arc f V p z) (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f V) :
    endpoint f p = z p.2 := by
  have h := hz.regular_of hV hf
  exact Arc.unique (Classical.epsilon_spec (show ∃ z, Arc f (regular f) p z from ⟨z,h⟩)) h

theorem endpoint_solves (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f V)
    (hp : p ∈ reach f V) :
    endpoint f p ∈ V ∧ HasDerivAt (fun s => endpoint f (p.1,s)) (f (endpoint f p)) p.2 := by
  obtain ⟨z,hz⟩ := hp
  have he := hz.endpoint_eq hV hf
  obtain ⟨hi,l,u,h0,ht,hs⟩ := hz
  rw [he]
  refine ⟨(hs _ (Ioo_subset_Icc_self ht)).1,
    (hs _ (Ioo_subset_Icc_self ht)).2.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
  exact Arc.endpoint_eq (p := (p.1,s)) (z := z) ⟨hi,l,u,h0,hs',hs⟩ hV hf

theorem endpoint_zero (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f V)
    {y : X} (h : (y, (0 : ℝ)) ∈ reach f V) : endpoint f (y,0) = y := by
  obtain ⟨z,hz⟩ := h
  exact (hz.endpoint_eq hV hf).trans hz.1

set_option maxHeartbeats 750000 in
private theorem endpoint_local {m : ℕ} (hm : 1 ≤ m) (hV : IsOpen V)
    (hf : ContDiffOn ℝ m f V) (hp : p ∈ reach f V) :
    reach f V ∈ 𝓝 p ∧ ContDiffAt ℝ m (endpoint f) p := by
  obtain ⟨z,hz₀,l,u,h0,ht,hz⟩ := hp
  have hc := HasDerivAt.continuousOn fun s hs => (hz s hs).2
  have hK := isCompact_Icc.image_of_continuousOn hc
  have hKV : z '' Icc l u ⊆ V := image_subset_iff.mpr fun s hs => (hz s hs).1
  obtain ⟨O,F,_,M,hO,hKO,hOV,hEq,hF,hBound,hLip⟩ :=
    compactTube_vectorField hm hV hK hKV hf
  let R := ‖p.1‖ + 1
  let T := |l| + |u| + 1
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := by unfold T; positivity
  have hx : p.1 ∈ ball 0 R := by simp [mem_ball,R]
  have hJ : Icc l u ⊆ Ioo (-T) T := by
    apply Icc_subset_Ioo <;> unfold T <;>
      linarith [neg_le_abs l,le_abs_self u,abs_nonneg l,abs_nonneg u]
  obtain ⟨A,hA,hFlow⟩ := bounded_contDiff_slab_flow hm hF hBound hLip hR hT
  have hPath (s : ℝ) (hs : s ∈ Icc l u) := (hFlow p.1 hx).2 s (hJ hs)
  have hzA : EqOn (fun s => A (p.1,s)) z (Icc l u) := by
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ => univ) (K := M)
      (fun _ _ => hLip.lipschitzOnWith) h0 (HasDerivAt.continuousOn hPath)
      (fun _ hs => hPath _ (Ioo_subset_Icc_self hs)) (fun _ _ => mem_univ _) hc ?_
      (fun _ _ => mem_univ _) ((hFlow _ hx).1.trans hz₀.symm)
    intro s hs
    rw [hEq (hKO ⟨s,Ioo_subset_Icc_self hs,rfl⟩)]
    exact (hz _ (Ioo_subset_Icc_self hs)).2
  have hOpen := hA.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_Ioo) hO
  have hTube : ({p.1} : Set X) ×ˢ Icc l u ⊆ (ball 0 R ×ˢ Ioo (-T) T) ∩ A ⁻¹' O := by
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    have h : y = p.1 := hy
    subst y
    refine ⟨⟨hx,hJ hs⟩,?_⟩
    change A (p.1,s) ∈ O
    rw [show A (p.1,s) = z s from hzA hs]
    exact hKO ⟨s,hs,rfl⟩
  obtain ⟨P,J,hP,_,hxP,hIJ,hPJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hOpen hTube
  have hBox : P ×ˢ Ioo l u ∈ 𝓝 p :=
    (hP.prod isOpen_Ioo).mem_nhds ⟨hxP (mem_singleton _),ht⟩
  have hArc (q : X × ℝ) (hq : q ∈ P ×ˢ Ioo l u) :
      Arc f V q (fun s => A (q.1,s)) := by
    have hb : q.1 ∈ ball 0 R := (hPJ (a := (q.1,0)) ⟨hq.1,hIJ (Ioo_subset_Icc_self h0)⟩).1.1
    refine ⟨(hFlow _ hb).1,l,u,h0,hq.2,fun s hs => ?_⟩
    have ho : A (q.1,s) ∈ O := (hPJ (a := (q.1,s)) ⟨hq.1,hIJ hs⟩).2
    rw [← hEq ho]
    exact ⟨hOV ho,(hFlow _ hb).2 _ (hJ hs)⟩
  have he : endpoint f =ᶠ[𝓝 p] A := by
    filter_upwards [hBox] with q hq
    exact (hArc q hq).endpoint_eq hV (hf.of_le (by exact_mod_cast hm))
  exact ⟨mem_of_superset hBox fun q hq => ⟨_,hArc q hq⟩,
    (hA.contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨hx,hJ (Ioo_subset_Icc_self ht)⟩)).congr_of_eventuallyEq he⟩

theorem reach_open (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) : IsOpen (reach f V) :=
  isOpen_iff_mem_nhds.mpr fun _ hp =>
    (endpoint_local (by decide : (1:ℕ) ≤ 1) hV (hf.of_le (by simp)) hp).1

theorem endpoint_smooth (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) :
    ContDiffOn ℝ ∞ (endpoint f) (reach f V) :=
  contDiffOn_infty.mpr fun n p hp =>
    ((endpoint_local (Nat.succ_pos n) hV (hf.of_le (by simp)) hp).2.of_le
      (by exact_mod_cast Nat.le_succ n)).contDiffWithinAt

end QG.Scalar.Measurements.Area.Sky
