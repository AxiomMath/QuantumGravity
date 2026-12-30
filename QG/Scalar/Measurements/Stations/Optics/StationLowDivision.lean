import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointAmplitude

/-! Smooth division of the low scalar reads by signed amplitude. -/

noncomputable section

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Both smooth reads have a smooth signed-amplitude factor on a common product neighborhood. -/
theorem stationLowDivision {a : ℝ} {V : Set ((Param × ℝ) × ℝ)}
    {f g : (Param × ℝ) × ℝ → ℝ}
    (hV : IsOpen V) (h₀ : (((0,a),0),0) ∈ V)
    (hf : ContDiffOn ℝ ∞ f V)
    (hg : ContDiffOn ℝ ∞ g V)
    (hZ : ∀ s t r : ℝ, f (((0,s),t),r) = 0 ∧ g (((0,s),t),r) = 0) :
    ∃ δ > (0:ℝ), let O := ball (((0,a) : Param),(0 : ℝ)) δ
      let I := Ioo (-δ) δ
      O ×ˢ I ⊆ V ∧
      ∃ F U : (Param × ℝ) × ℝ → ℝ,
        ContDiffOn ℝ ∞ F (O ×ˢ I) ∧ ContDiffOn ℝ ∞ U (O ×ˢ I) ∧
        ∀ p ∈ O ×ˢ I, f p = p.1.1.1 * F p ∧ g p = p.1.1.1 * U p := by
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h₀)
  let O := ball (((0,a) : Param),(0 : ℝ)) δ
  let I := Ioo (-δ) δ
  let O' := ball (((a,0) : Param),(0 : ℝ)) δ
  have hSub : O ×ˢ I ⊆ V := by
    intro p hp
    apply hBall
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hp.1, hp.2⟩
  have hZero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ, hδ⟩
  let reorder (p : (Param × ℝ) × ℝ) : (Param × ℝ) × ℝ :=
    (((p.1.1.2,p.1.2),p.2),p.1.1.1)
  let restore (p : (Param × ℝ) × ℝ) : (Param × ℝ) × ℝ :=
    (((p.2,p.1.1.1),p.1.1.2),p.1.2)
  have hReorder : ContDiff ℝ ∞ reorder := by unfold reorder; fun_prop
  have hRestore : ContDiff ℝ ∞ restore := by unfold restore; fun_prop
  have hTo : MapsTo reorder (O ×ˢ I) (O' ×ˢ I) := by
    rintro ⟨⟨⟨η,s⟩,t⟩,r⟩ ⟨hp,hr⟩
    change dist ((η,s),t) ((0,a),0) < δ at hp
    change dist ((s,t),r) ((a,0),0) < δ ∧ η ∈ I
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hp ⊢
    exact ⟨⟨⟨hp.1.2,hp.2⟩,abs_lt.mpr hr⟩,abs_lt.mp hp.1.1⟩
  have hBack : MapsTo restore (O' ×ˢ I) (O ×ˢ I) := by
    rintro ⟨⟨⟨s,t⟩,r⟩,η⟩ ⟨hp,hη⟩
    change dist ((s,t),r) ((a,0),0) < δ at hp
    change dist ((η,s),t) ((0,a),0) < δ ∧ r ∈ I
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hp ⊢
    exact ⟨⟨⟨abs_lt.mpr hη,hp.1.1⟩,hp.1.2⟩,abs_lt.mp hp.2⟩
  have factor {m : (Param × ℝ) × ℝ → ℝ} (hm : ContDiffOn ℝ ∞ m V)
      (hVacuum : ∀ s t r : ℝ, m (((0,s),t),r) = 0) :
      ∃ M : (Param × ℝ) × ℝ → ℝ, ContDiffOn ℝ ∞ M (O ×ˢ I) ∧
        ∀ p ∈ O ×ˢ I, m p = p.1.1.1 * M p := by
    let L := m ∘ restore
    let M := seedFibreMean (seedFibreDerivative L)
    have hL := hm.comp hRestore.contDiffOn (fun _ hp => hSub (hBack hp))
    have hM := seedFibreMean_smooth isOpen_ball isOpen_Ioo (convex_Ioo _ _) hZero
      (seedFibreDerivative_smooth isOpen_ball isOpen_Ioo hL)
    refine ⟨M ∘ reorder, hM.comp hReorder.contDiffOn hTo, ?_⟩
    rintro ⟨⟨⟨η,s⟩,t⟩,r⟩ hp
    have hp' := hTo hp
    have h := seedFibreTaylor_one isOpen_ball isOpen_Ioo (convex_Ioo _ _) hZero hL hp'.1 hp'.2
    change m (((η,s),t),r) = m (((0,s),t),r) + η * M (((s,t),r),η) at h
    change m (((η,s),t),r) = η * M (((s,t),r),η)
    simpa only [hVacuum s t r, zero_add] using h
  obtain ⟨F, hF, hEqF⟩ := factor hf (fun s t r => (hZ s t r).1)
  obtain ⟨U, hU, hEqU⟩ := factor hg (fun s t r => (hZ s t r).2)
  exact ⟨δ, hδ, hSub, F, U, hF, hU, fun p hp => ⟨hEqF p hp, hEqU p hp⟩⟩

end QG.Scalar.Measurements.Stations
