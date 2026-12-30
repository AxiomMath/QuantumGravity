import QG.Canonical.PartialSection

/-! Realize the full transition set by actual open partial charts. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Integration
open ScalarModel Canonical.Section

/-- The source and target are the original overlap of the installed label map. -/
def overlapChart (A : SectionChange) (h : Transport.overlap A) :
    OpenPartialHomeomorph Label Label where
  toPartialEquiv := A.chart.toPartialEquivOfImageEq A.source A.target A.maps.image_eq
  open_source := h.1.1
  open_target := h.2.1.1
  continuousOn_toFun := fun z hz => (h.2.2.1 z hz).1.continuousWithinAt
  continuousOn_invFun := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := A.maps.surjOn hy
    exact (h.2.2.1 z hz).2.continuousWithinAt

def InverseVariation (A : SectionChange) : Prop :=
  ∀ y ∈ A.target, ∀ w,
    Directional A.chart.symm y w ((A.tangent (A.chart.symm y)).symm w)

def presentOverlap (A : SectionChange) (h : Transport.overlap A)
    (hi : InverseVariation A) : Change where
  chart := overlapChart A h
  tangent := A.tangent
  regular := ⟨h.1, h.2.1, A.variation, hi⟩
  symplectic := A.symplectic

theorem presentOverlap_presents (A : SectionChange) (h : Transport.overlap A)
    (hi : InverseVariation A) : (presentOverlap A h hi).Presents A :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem inverseVariation_of_presents {A : SectionChange} {B : Change}
    (h : B.Presents A) : InverseVariation A := by
  intro y hy w
  have hInv : Set.EqOn B.chart.symm A.chart.symm A.target := by
    intro u hu
    have hs : A.chart.symm u ∈ A.source := by
      obtain ⟨z, hz, rfl⟩ := A.maps.surjOn hu
      simpa using hz
    have he := B.chart.left_inv (h.source ▸ hs)
    rw [h.point hs, A.chart.apply_symm_apply] at he
    exact he
  have hB := B.regular.variationInv y (h.target ▸ hy) w
  rw [hInv hy] at hB
  have hs : A.chart.symm y ∈ A.source := by
    obtain ⟨z, hz, rfl⟩ := A.maps.surjOn hy
    simpa using hz
  rw [h.tangent hs] at hB
  have hline : Tendsto (fun t : ℝ => y + t • w) (𝓝[≠] 0) (𝓝 y) := by
    have hc : Continuous (fun t : ℝ => y + t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hOpen : IsOpen A.target := h.target ▸ B.chart.open_target
  apply hB.congr'
  filter_upwards [hline (hOpen.mem_nhds hy)] with t ht
  rw [hInv hy, hInv ht]

theorem overlap_presents_iff {A : SectionChange} (h : Transport.overlap A) :
    (∃ B : Change, B.Presents A) ↔ InverseVariation A := by
  constructor
  · rintro ⟨B, hB⟩
    exact inverseVariation_of_presents hB
  · intro hi
    exact ⟨presentOverlap A h hi, presentOverlap_presents A h hi⟩

/-- One local seminorm bound for each continuous Schwartz seminorm.
The input seminorm and the neighbourhood may depend on the output seminorm. -/
def InverseSeminormBounds (A : SectionChange) : Prop :=
  ∀ y ∈ A.target, ∀ p : Seminorm ℝ Label, Continuous p →
    ∃ (q : Seminorm ℝ Label) (C : ℝ) (V : Set Label),
      Continuous q ∧ 0 ≤ C ∧ V ∈ 𝓝 y ∧
      ∀ a ∈ V, ∀ b ∈ V, p (A.chart.symm a - A.chart.symm b) ≤ C * q (a - b)

theorem inverseVariation_of_seminormBounds {A : SectionChange}
    (h : Transport.overlap A) (hb : InverseSeminormBounds A) : InverseVariation A := by
  intro y hy w
  let z := A.chart.symm y
  have hz : z ∈ A.source := by
    obtain ⟨z', hz', rfl⟩ := A.maps.surjOn hy
    simpa [z] using hz'
  let v := (A.tangent z).symm w
  let straight := fun t : ℝ => y + t • w
  let image := fun t : ℝ => A.chart (z + t • v)
  have hpath (a b : Label) : Tendsto (fun t : ℝ => a + t • b) (𝓝[≠] 0) (𝓝 a) := by
    have hc : Continuous (fun t : ℝ => a + t • b) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hStraight : Tendsto straight (𝓝[≠] 0) (𝓝 y) := hpath y w
  have hImage : Tendsto image (𝓝[≠] 0) (𝓝 y) := by
    simpa only [image, Function.comp_def, z, Equiv.apply_symm_apply] using
      ((h.2.2.1 z hz).1.tendsto.comp (hpath z v))
  have hnz : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  have hd := A.variation z hz v
  rw [show A.tangent z v = w from (A.tangent z).apply_symm_apply w] at hd
  have herr : Tendsto (fun t : ℝ => t⁻¹ • (image t - straight t)) (𝓝[≠] 0) (𝓝 (0 : Label)) := by
    have hd' := hd.sub_const w
    rw [sub_self] at hd'
    apply hd'.congr'
    filter_upwards [hnz] with t ht
    change t⁻¹ • (image t - A.chart z) - w = t⁻¹ • (image t - straight t)
    rw [show A.chart z = y from A.chart.apply_symm_apply y]
    simp [straight, sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht]
  have hs := PolynormableSpace.withSeminorms ℝ Label
  apply (hs.tendsto_nhds _ _).mpr
  intro ⟨p, hp⟩ ε hε
  obtain ⟨q, C, V, hq, hC, hV, hbound⟩ := hb y hy p hp
  have hq_small := (hs.tendsto_nhds _ _).mp herr ⟨q, hq⟩ (ε / (C + 1))
    (div_pos hε (by linarith))
  filter_upwards [hnz, hStraight hV, hImage hV, hq_small] with t ht ha hb' hsmall
  change p (t⁻¹ • (A.chart.symm (straight t) - z) - v) < ε
  have he : t⁻¹ • (A.chart.symm (straight t) - z) - v =
      t⁻¹ • (A.chart.symm (straight t) - A.chart.symm (image t)) := by
    simp [image, sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ ht]
  rw [he]
  have hscaled : p (t⁻¹ • (A.chart.symm (straight t) - A.chart.symm (image t))) ≤
      C * q (t⁻¹ • (image t - straight t)) := by
    rw [map_smul_eq_mul, map_smul_eq_mul, mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hswap : p (A.chart.symm (straight t) - A.chart.symm (image t)) =
        p (A.chart.symm (image t) - A.chart.symm (straight t)) := by
      simpa only [neg_sub] using
        (map_neg_eq_map p (A.chart.symm (image t) - A.chart.symm (straight t)))
    rw [hswap]
    exact hbound _ hb' _ ha
  apply hscaled.trans_lt
  have hg : q (t⁻¹ • (image t - straight t)) < ε / (C + 1) := by
    simpa only [sub_zero] using hsmall
  have hq_nonneg := apply_nonneg q (t⁻¹ • (image t - straight t))
  calc
    C * q (t⁻¹ • (image t - straight t)) ≤
        (C + 1) * q (t⁻¹ • (image t - straight t)) := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hg (by linarith)
    _ = ε := by field_simp

theorem sections_of_all_overlaps {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {S : History → Tangent} (h : Transport.transportSections x)
    (hi : ∀ A : SectionChange, Transport.overlap A → InverseVariation A)
    (he : Canonical.Linearizes e S) : OnSections e S := by
  refine ⟨?_, he⟩
  intro A hA
  have hO := (h.1 A).mp hA
  exact (overlap_presents_iff hO).mpr (hi A hO)

end QG.Scalar.Integration
