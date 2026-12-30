import QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
import Mathlib.Topology.MetricSpace.Cover

/-! Finite annular menus of dilated one-particle modes at each dyadic scale. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical NNReal Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson

set_option autoImplicit false

def newtonHitBand (c : Constants) (j : ℕ) : Set Space3 :=
  {k | frequency c k ∈ Icc ((r j) ^ (-(5 / 4) : ℝ)) ((r j) ^ (-(3 / 4) : ℝ))}

private theorem hitMenu_exhaustion {E : Set Amp} (hE : E.Countable) :
    ∃ F : ℕ → Finset Amp, Monotone F ∧ (∀ j, (F j : Set Amp) ⊆ E) ∧
      ∀ e ∈ E, ∀ᶠ j in atTop, e ∈ F j := by
  obtain ⟨code, hCode⟩ := countable_iff_exists_injOn.mp hE
  let A (j : ℕ) := {e ∈ E | code e < j}
  have hFinite (j : ℕ) : (A j).Finite :=
    (Finset.range j).finite_toSet.of_injOn
      (fun _ h => Finset.mem_range.mpr h.2) (hCode.mono fun _ h => h.1)
  let F (j : ℕ) := (hFinite j).toFinset
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i j hij e he
    have h := (hFinite i).mem_toFinset.mp he
    exact (hFinite j).mem_toFinset.mpr ⟨h.1, h.2.trans_le hij⟩
  · intro j e he
    exact ((hFinite j).mem_toFinset.mp he).1
  · intro e he
    filter_upwards [eventually_gt_atTop (code e)] with j hj
    exact (hFinite j).mem_toFinset.mpr ⟨he, hj⟩

private theorem hitMenu_dilate_annular {L : ℝ} (hL : 0 < L) {e : Amp} (he : Annular e) :
    Annular (dilate L e) := by
  obtain ⟨hAmp, hSmooth, a, b, ha, hab, hSupp⟩ := he
  refine ⟨dilate_valid hL hAmp, fun i m => ?_, a / L, b / L, div_pos ha hL,
    div_lt_div_of_pos_right hab hL, fun k hk => ?_⟩
  · have hSmoothScale : ContDiff ℝ m (fun k : Space3 => L • k) := by fun_prop
    exact contDiff_const.mul ((hSmooth i m).comp hSmoothScale)
  · have hOutside : ‖L • k‖ ∉ Icc a b := by
      intro hp
      apply hk
      rw [norm_smul, Real.norm_of_nonneg hL.le, mul_comm] at hp
      exact ⟨(div_le_iff₀ hL).mpr hp.1, (le_div_iff₀ hL).mpr hp.2⟩
    funext i
    simp [dilate, hSupp _ hOutside]

private theorem hitMenu_finite_net {I X : Type} [TopologicalSpace I] [CompactSpace I]
    [PseudoMetricSpace X] {W : I → X} (hW : Continuous W) (S : Set I)
    (ε : ℝ≥0) (hε : ε ≠ 0) :
    ∃ T : Finset I, (∀ t ∈ T, t ∈ S) ∧
      ∀ x ∈ S, ∃ t ∈ T, dist (W x) (W t) ≤ (ε : ℝ) := by
  classical
  have hTot : TotallyBounded (W '' S) :=
    (isCompact_range hW).totallyBounded.subset (image_subset_range _ _)
  obtain ⟨C, hCS, hCF, hCover⟩ := Metric.exists_finite_isCover_of_totallyBounded hε hTot
  have hRep (q : C) : ∃ t : I, t ∈ S ∧ W t = q.val := hCS q.property
  choose t hTS hTW using hRep
  let : Fintype C := hCF.fintype
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    exact hTS q
  · intro x hx
    have hx' : W x ∈ W '' S := ⟨x, hx, rfl⟩
    obtain ⟨q, hq, hdist⟩ : ∃ q ∈ C, dist (W x) q ≤ (ε : ℝ) := by
      simpa only [mem_iUnion, exists_prop, Metric.mem_closedBall] using
        hCover.subset_iUnion_closedBall hx'
    let u : C := ⟨q, hq⟩
    refine ⟨t u, Finset.mem_image_of_mem t (Finset.mem_univ u), ?_⟩
    rw [hTW u]
    exact hdist

private theorem hitMenu_net (c : Constants) (j : ℕ) {e : Amp} (he : Annular e)
    (hUnit : pairAmp e e = 1) :
    ∃ N : Finset Amp, (∀ g ∈ N, Annular g ∧ pairAmp g g = 1 ∧
      ∀ᵐ k ∂volume, k ∉ newtonHitBand c j → g k = 0) ∧
      ∀ L ∈ Icc (r j)⁻¹ (r j ^ (2 : ℕ)),
        (∀ᵐ k ∂volume, k ∉ newtonHitBand c j → dilate L e k = 0) →
        ∃ g ∈ N, dist (ampLp (dilate L e)) (ampLp g) ≤ (r j) ^ (-4 : ℝ) := by
  let I := Icc (r j)⁻¹ (r j ^ (2 : ℕ))
  have hB : 0 < r j := by unfold r; positivity
  let toPositive (L : I) : Ioi (0 : ℝ) := ⟨L, (inv_pos.mpr hB).trans_le L.property.1⟩
  let W := (fun L : Ioi (0 : ℝ) => ampLp (dilate (L : ℝ) e)) ∘ toPositive
  have hPositive : Continuous toPositive := continuous_subtype_val.subtype_mk _
  have hW := (Geometry.ampLp_dilate_continuous he.1).comp hPositive
  let S : Set I := {L | ∀ᵐ k ∂volume, k ∉ newtonHitBand c j → dilate (L : ℝ) e k = 0}
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let ε : ℝ≥0 := ⟨(r j) ^ (-4 : ℝ), Real.rpow_nonneg hB.le _⟩
  have hε : ε ≠ 0 := by
    intro h
    exact (Real.rpow_pos_of_pos hB (-4)).ne' (congrArg (fun x : ℝ≥0 => (x : ℝ)) h)
  obtain ⟨T, hTS, hCover⟩ := hitMenu_finite_net (W := W) hW S ε hε
  let N : Finset Amp := T.image (fun t : I => dilate (t : ℝ) e)
  refine ⟨N, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    have hPos := (toPositive t).property
    exact ⟨hitMenu_dilate_annular hPos he, (dilate_pair hPos e e).trans hUnit, hTS t ht⟩
  · intro L hL hSupp
    obtain ⟨t, ht, hdist⟩ := hCover ⟨L, hL⟩ hSupp
    exact ⟨dilate (t : ℝ) e, Finset.mem_image_of_mem _ ht, hdist⟩

/-- A single finite menu at each scale covers every fixed mode of a
countable family eventually, throughout its admissible dilation range. -/
theorem newton_hit_menu (c : Constants) {E : Set Amp} (hE : E.Countable)
    (hModes : ∀ e ∈ E, Annular e ∧ pairAmp e e = 1) :
    ∃ G : ℕ → Finset Amp,
      (∀ j g, g ∈ G j → Annular g ∧ pairAmp g g = 1 ∧
        ∀ᵐ k ∂volume, k ∉ newtonHitBand c j → g k = 0) ∧
      ∀ e ∈ E, ∀ᶠ j in atTop, ∀ L ∈ Icc (r j)⁻¹ (r j ^ (2 : ℕ)),
        (∀ᵐ k ∂volume, k ∉ newtonHitBand c j → dilate L e k = 0) →
        ∃ g ∈ G j, dist (ampLp (dilate L e)) (ampLp g) ≤ (r j) ^ (-4 : ℝ) := by
  obtain ⟨F, _, hFE, hTail⟩ := hitMenu_exhaustion hE
  have hNet (j : ℕ) (e : {e // e ∈ F j}) :=
    hitMenu_net c j (hModes e.val (hFE j e.property)).1 (hModes e.val (hFE j e.property)).2
  choose N hModesN hCover using hNet
  let G (j : ℕ) := (F j).attach.biUnion (N j)
  refine ⟨G, ?_, ?_⟩
  · intro j g hg
    obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hg
    exact hModesN j e g he
  · intro e he
    filter_upwards [hTail e he] with j hej
    intro L hL hSupp
    let u : {e // e ∈ F j} := ⟨e, hej⟩
    obtain ⟨g, hg, hd⟩ := hCover j u L hL hSupp
    exact ⟨g, Finset.mem_biUnion.mpr ⟨u, Finset.mem_attach _ _, hg⟩, hd⟩

end QG.Scalar.Laboratory
