import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphLow

/-! Common open sets for the annular initial value problems, including the
actual low-degree pivots and the incoming vacuum strip. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null

namespace QG.Scalar.Laboratory

open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param} {positive : Bool}

/-- The domain is chosen before any angular index or radial datum. -/
structure SeedMasterAnnularChart (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ)
    (hz : Seed c χ θ z) (positive : Bool) (s : ℝ) (O : Set QuotientPoint) : Prop where
  isOpen : IsOpen O
  patch : O ⊆ (P.realize hχ hz).patch
  slope : 0 < s
  graph : ∀ r ∈ Ioo 0 P.rim, (s*(P.rim-r),r) ∈ O ∧ s*monopoleD P (s*(P.rim-r),r) < 2
  curved : positive = true → ∃ L : SeedMasterLowChart P, O ⊆ L.positive
  flat : positive = false → ∀ p ∈ O, P.q p = (P.future-p.1-p.2,p.2) ∧
    P.fields.k p = 1 ∧ P.fields.V p = p.2 ∧ P.fields.φ p = 0

private theorem SeedMasterGraph.annular {P : SeedDiamondRawInputs e z τ b} {U I : Set ℝ}
    (G : SeedMasterGraph P U I) {s : ℝ} (hs : s ∈ Ioc 0 G.s) :
    ∀ r ∈ Ioo 0 P.rim, (s*(P.rim-r),r) ∈ U ×ˢ (I ∩ Ioi 0) ∧
      s*monopoleD P (s*(P.rim-r),r) < 2 := by
  intro r hr
  let p : QuotientPoint := (s*(P.rim-r),r)
  have h : p ∈ seedMasterGraphTriangle G.s P.rim :=
    seedMasterGraphTriangle_mono hs.2
      ⟨Ioo_subset_Icc_self hr,mul_nonneg hs.1.le (sub_nonneg.mpr hr.2.le),le_rfl⟩
  have hi := G.inside h
  refine ⟨⟨hi.1,hi.2,hr.1⟩,?_⟩
  rw [← (G.germ h hr.1).eq_of_nhds]
  exact lt_of_le_of_lt
    ((mul_le_mul_of_nonneg_left (G.base p h).1.2 hs.1.le).trans
      ((mul_le_mul_of_nonneg_right hs.2 (by positivity)).trans G.small)) (by norm_num)

/-- A common interval of allowable slopes. The open set can be restricted to
any preassigned open neighborhood of the open graph. -/
theorem SeedDiamondRawInputs.seedMaster_annularChart
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hS : Strict (P.realize hχ hz) C positive) (hv : positive = false → z = 0 ∧ θ.1 = 0) :
    ∃ t > 0, ∀ s ∈ Ioc 0 t, ∀ A : Set QuotientPoint, IsOpen A →
      (∀ r ∈ Ioo 0 P.rim, (s*(P.rim-r),r) ∈ A) →
      ∃ O ⊆ A, SeedMasterAnnularChart P hχ hz positive s O := by
  cases positive
  · obtain ⟨rfl,_⟩ := hv rfl
    obtain ⟨δ,hδ,hU,hV,_⟩ := P.vacuum_incoming
    have h₀ : (0:ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ,hδ⟩
    obtain ⟨G,_⟩ := P.seedMaster_graphChoice hχ hz isOpen_Ioo P.open_s h₀ P.arc
      (prod_mono hU Subset.rfl) (fun _ => 0) (fun _ => 0) continuousOn_const continuousOn_const
    refine ⟨G.s,G.slope,fun s hs A hA hG =>
      ⟨A ∩ (Ioo (-δ) δ ×ˢ (P.S ∩ Ioi 0)),inter_subset_left,
        hA.inter (isOpen_Ioo.prod (P.open_s.inter isOpen_Ioi)),?_,hs.1,?_,by simp,?_⟩⟩
    · exact fun _ hp => ⟨hU hp.2.1,hp.2.2⟩
    · intro r hr
      exact ⟨⟨hG r hr,(G.annular hs r hr).1⟩,(G.annular hs r hr).2⟩
    · exact fun _ p hp => hV p.1 hp.2.1 p.2 hp.2.2.1 hp.2.2.2.le
  · obtain ⟨L⟩ := P.seedMaster_lowChart hχ hz hS
    obtain ⟨G,_⟩ := P.seedMaster_graphChoice hχ hz L.open_u L.open_i L.zero_u L.arc L.sub
      (fun _ => 0) (fun _ => 0) continuousOn_const continuousOn_const
    refine ⟨G.s,G.slope,fun s hs A hA hG =>
      ⟨A ∩ L.positive,inter_subset_left,hA.inter (L.open_u.prod (L.open_i.inter isOpen_Ioi)),
        inter_subset_right.trans (L.patch hχ hz),hs.1,?_,fun _ => ⟨L,inter_subset_right⟩,by simp⟩⟩
    intro r hr
    exact ⟨⟨hG r hr,(G.annular hs r hr).1⟩,(G.annular hs r hr).2⟩

end QG.Scalar.Laboratory
