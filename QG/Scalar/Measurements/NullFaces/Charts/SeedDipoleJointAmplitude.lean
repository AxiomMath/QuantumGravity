import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointReads
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor

/-! Divide the original scalar reads by signed amplitude at the vacuum. -/

noncomputable section
open Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}

theorem SeedDipoleJointContext.amplitudeFactor {χ : Test} {shape : ℝ}
    (C : SeedDipoleJointContext e χ shape) :
    ∃ δ > 0, let O := ball (((0,shape) : Param),(0 : ℝ)) δ
      let I := Ioo (-δ) δ
      O ×ˢ I ⊆ C.chart.domain ∧
      ∃ F U : (Param × ℝ) × ℝ → ℝ,
        ContDiffOn ℝ ∞ F (O ×ˢ I) ∧ ContDiffOn ℝ ∞ U (O ×ˢ I) ∧
        ∀ a ∈ O ×ˢ I, C.radial a = a.1.1.1 * F a ∧ C.transverse a = a.1.1.1 * U a := by
  obtain ⟨δ,hδ,hN⟩ := Metric.mem_nhds_iff.mp (C.chart.open_domain.mem_nhds C.chart.reference)
  let O := ball (((0,shape) : Param),(0 : ℝ)) δ
  let I := Ioo (-δ) δ
  let S := O ×ˢ I
  let P := ball (((shape,0) : Param),(0 : ℝ)) δ
  let R := P ×ˢ I
  have h0 : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hSI : S ⊆ C.chart.domain := by
    intro a ha
    apply hN
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨ha.1,ha.2⟩
  let reorder (a : (Param × ℝ) × ℝ) : (Param × ℝ) × ℝ :=
    (((a.1.1.2,a.1.2),a.2),a.1.1.1)
  let restore (a : (Param × ℝ) × ℝ) : (Param × ℝ) × ℝ :=
    (((a.2,a.1.1.1),a.1.1.2),a.1.2)
  have hRestore : ContDiff ℝ ∞ restore := by unfold restore; fun_prop
  have hReorder : ContDiff ℝ ∞ reorder := by unfold reorder; fun_prop
  have hRP : MapsTo restore R S := by
    rintro ⟨⟨⟨s,t⟩,r⟩,η⟩ ⟨ha,hη⟩
    change dist ((s,t),r) ((shape,0),0) < δ at ha
    change dist ((η,s),t) ((0,shape),0) < δ ∧ r ∈ I
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at ha ⊢
    exact ⟨⟨⟨abs_lt.mpr hη,ha.1.1⟩,ha.1.2⟩,abs_lt.mp ha.2⟩
  have hPS : MapsTo reorder S R := by
    rintro ⟨⟨⟨η,s⟩,t⟩,r⟩ ⟨ha,hr⟩
    change dist ((η,s),t) ((0,shape),0) < δ at ha
    change dist ((s,t),r) ((shape,0),0) < δ ∧ η ∈ I
    simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero] at ha ⊢
    exact ⟨⟨⟨ha.1.2,ha.2⟩,abs_lt.mpr hr⟩,abs_lt.mp ha.1.1⟩
  have hFact {f : (Param × ℝ) × ℝ → ℝ}
      (hf : ContDiffOn ℝ ∞ f C.chart.domain)
      (hVac : ∀ s t r : ℝ, (((0,s),t),r) ∈ C.chart.domain → f (((0,s),t),r) = 0) :
      ∃ g : (Param × ℝ) × ℝ → ℝ, ContDiffOn ℝ ∞ g S ∧
        ∀ a ∈ S, f a = a.1.1.1 * g a := by
    let L := f ∘ restore
    let M := seedFibreMean (seedFibreDerivative L)
    have hL := hf.comp hRestore.contDiffOn (fun _ ha => hSI (hRP ha))
    have hM := seedFibreMean_smooth isOpen_ball isOpen_Ioo (convex_Ioo _ _) h0
      (seedFibreDerivative_smooth isOpen_ball isOpen_Ioo hL)
    refine ⟨M ∘ reorder,hM.comp hReorder.contDiffOn hPS,?_⟩
    rintro ⟨⟨⟨η,s⟩,t⟩,r⟩ ha
    have hh := hPS ha
    have hAt₀ : (((s,t),r),(0 : ℝ)) ∈ R := ⟨hh.1,h0⟩
    have hVac₀ : L (((s,t),r),0) = 0 := hVac s t r (hSI (hRP hAt₀))
    have h := seedFibreTaylor_one isOpen_ball isOpen_Ioo (convex_Ioo _ _) h0 hL hh.1 hh.2
    change f (((η,s),t),r) = L (((s,t),r),0) + η * M (((s,t),r),η) at h
    change f (((η,s),t),r) = η * M (((s,t),r),η)
    simpa only [hVac₀,zero_add] using h
  obtain ⟨F,hF,hFη⟩ := hFact C.smooth.2.1 (fun s t r ha => (C.vacuum (s := s) (t := t) (r := r) ha).1)
  obtain ⟨U,hU,hUη⟩ := hFact C.smooth.2.2 (fun s t r ha => (C.vacuum (s := s) (t := t) (r := r) ha).2)
  exact ⟨δ,hδ,hSI,F,U,hF,hU,fun a ha => ⟨hFη a ha,hUη a ha⟩⟩

end QG.Scalar.Laboratory
