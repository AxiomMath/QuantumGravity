import QG.Scalar.Scattering.Radial.SoftRadialImage

/-! Uniform enclosures for the input and output of the principal values.
All steps of width at most one stay in timelike compacts. Small steps
retain the joint hard margins as well. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel
open private softPhysicalRho_compact_bounds from QG.Scalar.Scattering.SoftLimits.Packets.SoftPhysicalRho

variable {U V : Set (Shell 2)} {Q : Set (Shell 3)} {r R : ℝ}

private theorem softRadial_image_continuous (h : ∀ k ∈ Q, total (firstTwo k) ∈ futureCone) :
    ContinuousOn (fun z : ℝ × ℝ × Shell 3 => firstTwo (softRadialImage z.1 z.2.1 z.2.2))
      (Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Q) := by
  rintro ⟨a,s,k⟩ hz
  have hcont := continuousAt_softRadialImage (h k hz.2.2) a s
  apply ContinuousAt.continuousWithinAt
  exact (softShift_coords hcont.tendsto).1

private theorem softRadial_image_mark (hQ : IsCompact Q)
    (h : ∀ k ∈ Q, total (firstTwo k) ∈ futureCone ∧ k 2 ≠ 0) :
    ∃ d > (0 : ℝ), ∃ D > (0 : ℝ),
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, |s| ≤ 1 → ∀ k ∈ Q, ‖softRadialImage a s k 2‖ ∈ Icc d D := by
  let F (z : ℝ × ℝ × Shell 3) := ‖softRadialImage z.1 z.2.1 z.2.2 2‖
  let Z := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Q
  have hZ : IsCompact Z := isCompact_Icc.prod (isCompact_Icc.prod hQ)
  have hc : ContinuousOn F Z := by
    rintro ⟨a,s,k⟩ hz
    have hcont := continuousAt_softRadialImage (h k hz.2.2).1 a s
    exact (((continuous_apply 2).continuousAt.comp hcont).norm).continuousWithinAt
  have hpos : ∀ z ∈ Z, 0 < F z := by
    rintro ⟨a,s,k⟩ hz
    obtain ⟨hP,hl⟩ := h k hz.2.2
    exact norm_pos_iff.mpr (softRadialStep_ne_zero (softRecoilShell_future hP a) s hl)
  obtain ⟨d,hd,D,hD,hb⟩ := softPhysicalRho_compact_bounds hZ hc hpos
  exact ⟨d,hd,D,hD,fun a ha s hs k hk => hb (a,s,k) ⟨ha,abs_le.mp hs,hk⟩⟩

/-- Uniformly in all admissible widths, scaling back the mark leaves
a compact triple with both its hard total and soft annulus regular. -/
theorem softRadial_enclosure (hV : IsCompact V) (hf : ∀ y ∈ V, total y ∈ futureCone)
    (hr : 0 < r) (R : ℝ) :
    ∃ W : Set (Shell 2), IsCompact W ∧ (∀ y ∈ W, total y ∈ futureCone) ∧
      ∃ d > (0 : ℝ), ∃ D > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
        ∀ s : ℝ, |s| ≤ 1 → ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R →
          firstTwo (softRadialImage a s k) ∈ W ∧ ‖softRadialImage a s k 2‖ ∈ Icc d D := by
  let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
  obtain ⟨hQ,_,hcone,_⟩ := softBand_data (R := R) (softHard_empty hV hf) hr
  obtain ⟨δ,hδ,W,hW,hWf,hnear⟩ := softRadialInterior hV hf
  obtain ⟨d,hd,D,hD,hmark⟩ := softRadial_image_mark hQ hcone
  have hC := (isCompact_Icc.prod (isCompact_Icc.prod hQ)).uniformContinuousOn_of_continuous
    (softRadial_image_continuous fun k hk => (hcone k hk).1)
  obtain ⟨b,hb,hb'⟩ := Metric.uniformContinuousOn_iff.mp hC δ hδ
  refine ⟨W,hW,hWf,d,hd,D,hD,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT hb] with a ha ha' s hs k hk hl
  have ha₀ : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2⟩
  have hsk : (s,k) ∈ Icc (-1:ℝ) 1 ×ˢ Q := ⟨abs_le.mp hs,hk,hl⟩
  refine ⟨hnear _ hk s hs _ ?_,hmark a ha₀ s hs k ⟨hk,hl⟩⟩
  change dist (firstTwo (softRadialImage a s k)) (softRadialPair s (firstTwo k)) ≤ δ
  rw [← firstTwo_softRadialImage_zero]
  apply le_of_lt
  apply hb' (a,s,k) ⟨ha₀,hsk⟩ (0,s,k) ⟨⟨le_rfl,zero_le_one⟩,hsk⟩
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ha.1,dist_self,max_lt_iff]
  exact ⟨ha'.2,hb⟩

/-- Small steps retain the hard separation uniformly, independently
of how small the last leg is relative to the pair. -/
theorem softRadial_hard (hUV : Hard U V) (hr : 0 < r) (R : ℝ) :
    ∃ w > (0:ℝ), w ≤ 1 ∧ ∃ P W : Set (Shell 2), Hard P W ∧
      (∀ s : ℝ, |s| ≤ w → ∀ x ∈ U, softRadialPair s x ∈ P) ∧
      ∀ a ∈ Icc (0:ℝ) 1, ∀ s : ℝ, |s| ≤ w →
        ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ∈ Icc r R → firstTwo (softRadialImage a s k) ∈ W := by
  let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
  obtain ⟨hQ,_,hcone,_⟩ := softBand_data (R := R) hUV hr
  obtain ⟨δ,hδ,P,W,hPW,hP,hW,_⟩ := softHardMargins hUV
  obtain ⟨e,he,hleg,_⟩ := hUV.2.2
  have hf (x) (hx : x ∈ U) : total x ∈ futureCone :=
    ordinary_total_future_of_mass_pos x (he.trans_le (hleg x hx).2)
  have hp : ContinuousOn (fun z : ℝ × Shell 2 => softRadialPair z.1 z.2) (Icc (-1) 1 ×ˢ U) :=
    fun z hz => (continuousAt_softRadialPair (hf z.2 hz.2) z.1).continuousWithinAt
  have hL := (isCompact_Icc.prod hUV.1).uniformContinuousOn_of_continuous hp
  have hR := (isCompact_Icc.prod (isCompact_Icc.prod hQ)).uniformContinuousOn_of_continuous
    (softRadial_image_continuous fun k hk => (hcone k hk).1)
  obtain ⟨b,hb,hb'⟩ := Metric.uniformContinuousOn_iff.mp hL δ hδ
  obtain ⟨d,hd,hd'⟩ := Metric.uniformContinuousOn_iff.mp hR δ hδ
  let w := min 1 (min (b/2) (d/2))
  have hw : 0 < w := lt_min zero_lt_one (lt_min (half_pos hb) (half_pos hd))
  have hw₁ : w ≤ 1 := min_le_left _ _
  have hz : (0:ℝ) ∈ Icc (-1) 1 := by constructor <;> norm_num
  refine ⟨w,hw,hw₁,P,W,hPW,?_,?_⟩
  · intro s hs x hx
    have hsb : |s| < b :=
      (hs.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hb)
    apply hP x hx
    have hdist : dist (s,x) ((0:ℝ),x) < b := by
      simpa only [Prod.dist_eq,dist_self,max_lt_iff,Real.dist_eq,sub_zero] using And.intro hsb hb
    have hb'' := hb' (s,x) ⟨abs_le.mp (hs.trans hw₁),hx⟩ (0,x) ⟨hz,hx⟩ hdist
    simpa only [softRadialPair_zero (hf x hx)] using hb''.le
  intro a ha s hs k hk hl
  have hsd : |s| < d :=
    (hs.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hd)
  have hk' : k ∈ Q := ⟨hk,hl⟩
  apply hW _ hk
  have hdist : dist (a,s,k) (a,(0:ℝ),k) < d := by
    simpa only [Prod.dist_eq,dist_self,max_lt_iff,Real.dist_eq,sub_zero] using
      And.intro hd (And.intro hsd hd)
  have hd'' := hd' (a,s,k) ⟨ha,abs_le.mp (hs.trans hw₁),hk'⟩ (a,0,k) ⟨ha,hz,hk'⟩ hdist
  simpa only [softRadialImage_zero (hcone k hk').1] using hd''.le

end QG.Scalar.Scattering
