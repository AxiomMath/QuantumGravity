import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedAffineSlab

/-! Joint continuation near a compact reference slab for a smooth autonomous system. -/

noncomputable section

open Filter Metric Set QG.ScalarModel
open QG.Scalar.Geometry
open scoped ContDiff Topology NNReal

namespace QG.Scalar.Laboratory

open private compactTube_vectorField affineBox_of_open from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedAffineSlab

set_option maxHeartbeats 850000 in
/-- Continue a smooth autonomous system near the reference trajectories over the
original compact affine slab, retaining an open signed product around it. -/
theorem contDiff_slab_of_compact_reference {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {m : ℕ} (hm : 1 ≤ m) {V : Set X} (hV : IsOpen V)
    {f : X → X} (hf : ContDiffOn ℝ m f V) {B : ℝ} (hB : 0 < B)
    {P : Set (ℝ × Space3)} (hP : IsOpen P)
    (hPCore : ({0} : Set ℝ) ×ˢ Metric.sphere (0 : Space3) 1 ⊆ P)
    {initial : ℝ × Space3 → X} (hi : ContDiffOn ℝ m initial P)
    {reference : Space3 → ℝ → X} (hRefC : Continuous (fun p : Space3 × ℝ => reference p.1 p.2))
    (hRef0 : ∀ n : Space3, initial (0,n) = reference n 0)
    (hRefV : ∀ n ∈ Metric.sphere (0 : Space3) 1, ∀ t ∈ Icc 0 B, reference n t ∈ V)
    (hRefD : ∀ n t, reference n t ∈ V → HasDerivAt (reference n) (f (reference n t)) t) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ N : Set Space3, IsOpen N ∧
      Metric.sphere (0 : Space3) 1 ⊆ N ∧ N ⊆ {n | 0 < ‖n‖} ∧
      ∃ Z : ((ℝ × Space3) × ℝ) → X,
        let D := (Ioo (-ε) ε ×ˢ N) ×ˢ Ioo (-δ) (B+δ)
        ContDiffOn ℝ m Z D ∧
        (∀ a ∈ Ioo (-ε) ε, ∀ n ∈ N, Z ((a,n),0) = initial (a,n)) ∧
        (∀ a ∈ Ioo (-ε) ε, ∀ n ∈ N, ∀ t ∈ Ioo (-δ) (B+δ),
          Z ((a,n),t) ∈ V ∧ HasDerivAt (fun s => Z ((a,n),s)) (f (Z ((a,n),t))) t) ∧
        ∀ n ∈ N, ∀ t ∈ Ioo (-δ) (B+δ), Z ((0,n),t) = reference n t := by
  let S := Metric.sphere (0 : Space3) 1
  let K := (fun p : Space3 × ℝ => reference p.1 p.2) '' (S ×ˢ Icc 0 B)
  have hS : IsCompact S := isCompact_sphere (0 : Space3) 1
  have hK : IsCompact K := (hS.prod isCompact_Icc).image hRefC
  have hKV : K ⊆ V := by
    rintro _ ⟨p,hp,rfl⟩
    exact hRefV _ hp.1 _ hp.2
  obtain ⟨O,F,L,M,hO,hKO,hOV,hAgree,hF,hBound,hLip⟩ :=
    compactTube_vectorField hm hV hK hKV hf
  let K₀ := (fun n => reference n 0) '' S
  have hK₀ : IsCompact K₀ := hS.image (hRefC.comp (continuous_id.prodMk continuous_const))
  obtain ⟨R,hR,hRIn⟩ := hK₀.isBounded.subset_ball_lt 0 (0 : X)
  let T := B+1
  have hT : 0 < T := by dsimp [T]; linarith
  let J := Ioo (-T) T
  have hJSub : Icc 0 B ⊆ J := fun t ht => ⟨(neg_lt_zero.mpr hT).trans_le ht.1,
    ht.2.trans_lt (by dsimp [T]; linarith)⟩
  obtain ⟨A,hA,hFlow⟩ := bounded_contDiff_slab_flow hm hF hBound hLip hR hT
  have hInitialBall (n : Space3) (hn : n ∈ S) : initial (0,n) ∈ ball 0 R := by
    rw [hRef0]
    exact hRIn ⟨n,hn,rfl⟩
  have hAtRef (n : Space3) (hn : n ∈ S) :
      EqOn (fun t => A (initial (0,n),t)) (reference n) (Icc 0 B) := by
    have hIn := hInitialBall n hn
    have hD₁ (t : ℝ) (ht : t ∈ Icc 0 B) := (hFlow _ hIn).2 t (hJSub ht)
    have hD₂ (t : ℝ) (ht : t ∈ Icc 0 B) : HasDerivAt (reference n) (F (reference n t)) t := by
      rw [hAgree (hKO ⟨(n,t),⟨hn,ht⟩,rfl⟩)]
      exact hRefD n t (hRefV n hn t ht)
    exact ODE_solution_unique (v := fun _ => F) (fun _ => hLip)
      (HasDerivAt.continuousOn hD₁) (fun t ht => (hD₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (HasDerivAt.continuousOn hD₂) (fun t ht => (hD₂ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      ((hFlow _ hIn).1.trans (hRef0 n))
  let q (p : (ℝ × Space3) × ℝ) := (initial p.1,p.2)
  have hq : ContDiffOn ℝ m q (P ×ˢ J) :=
    (hi.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)).prodMk contDiff_snd.contDiffOn
  let P' := (P ×ˢ J) ∩ q ⁻¹' (ball (0 : X) R ×ˢ J)
  have hP' : IsOpen P' :=
    hq.continuousOn.isOpen_inter_preimage (hP.prod isOpen_Ioo) (isOpen_ball.prod isOpen_Ioo)
  let Z := A ∘ q
  have hZ : ContDiffOn ℝ m Z P' := hA.comp (hq.mono inter_subset_left) fun _ hp => hp.2
  let ref (p : (ℝ × Space3) × ℝ) := reference p.1.2 p.2
  have hRef : Continuous ref := hRefC.comp (continuous_fst.snd.prodMk continuous_snd)
  let Good := (P' ∩ Z ⁻¹' O) ∩ ref ⁻¹' O
  have hGood : IsOpen Good := (hZ.continuousOn.isOpen_inter_preimage hP' hO).inter (hO.preimage hRef)
  have hCore : (({0} : Set ℝ) ×ˢ S) ×ˢ Icc 0 B ⊆ Good := by
    rintro ⟨⟨a,n⟩,t⟩ ⟨⟨ha,hn⟩,ht⟩
    have ha₀ : a = 0 := ha
    subst a
    have hRefIn : ref ((0,n),t) ∈ O := hKO ⟨(n,t),⟨hn,ht⟩,rfl⟩
    refine ⟨⟨⟨⟨hPCore ⟨rfl,hn⟩,hJSub ht⟩,hInitialBall n hn,hJSub ht⟩,?_⟩,hRefIn⟩
    change A (initial (0,n),t) ∈ O
    have hEq : A (initial (0,n),t) = reference n t := hAtRef n hn ht
    rw [hEq]
    exact hRefIn
  obtain ⟨ε,hε,δ,hδ,N,hN,hSphere,hNNonzero,hBox⟩ := affineBox_of_open hGood hB.le hCore
  let I := Ioo (-δ) (B+δ)
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ,add_pos hB hδ⟩
  have hAt (a : ℝ) (ha : a ∈ Ioo (-ε) ε) (n : Space3) (hn : n ∈ N) (t : ℝ) (ht : t ∈ I) :
      ((a,n),t) ∈ Good := hBox ⟨⟨ha,hn⟩,ht⟩
  have hInit (a : ℝ) (ha : a ∈ Ioo (-ε) ε) (n : Space3) (hn : n ∈ N) :
      Z ((a,n),0) = initial (a,n) := (hFlow _ (hAt a ha n hn 0 h0I).1.1.2.1).1
  have hODE (a : ℝ) (ha : a ∈ Ioo (-ε) ε) (n : Space3) (hn : n ∈ N) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s => Z ((a,n),s)) (F (Z ((a,n),t))) t :=
    (hFlow _ (hAt a ha n hn t ht).1.1.2.1).2 t (hAt a ha n hn t ht).1.1.2.2
  refine ⟨ε,hε,δ,hδ,N,hN,hSphere,hNNonzero,Z,hZ.mono (fun _ hp => (hBox hp).1.1),hInit,?_,?_⟩
  · intro a ha n hn t ht
    have hp := hAt a ha n hn t ht
    exact ⟨hOV hp.1.2, hAgree hp.1.2 ▸ hODE a ha n hn t ht⟩
  · intro n hn t ht
    have hZero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
    have hβ (s : ℝ) (hs : s ∈ I) : HasDerivAt (reference n) (F (reference n s)) s := by
      have hp := (hAt 0 hZero n hn s hs).2
      rw [hAgree hp]
      exact hRefD n s (hOV hp)
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => univ) (K := M)
      (fun _ _ => hLip.lipschitzOnWith) h0I (fun s hs => ⟨hODE 0 hZero n hn s hs,mem_univ _⟩)
      (fun s hs => ⟨hβ s hs,mem_univ _⟩) ((hInit 0 hZero n hn).trans (hRef0 n)) ht

end QG.Scalar.Laboratory
