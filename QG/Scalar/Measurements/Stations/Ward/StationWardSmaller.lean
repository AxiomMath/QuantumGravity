import QG.Scalar.Measurements.Stations.Ward.StationWardList
import QG.Scalar.Measurements.Stations.Ward.StationWardMatch
import QG.Scalar.Measurements.Stations.Ward.StationWardBounds
import QG.Scalar.Measurements.Stations.Rays.StationCauchyNorm
import QG.Scalar.Measurements.Stations.Rays.StationCutProjections

/-! Restricting a physical Ward reading to a smaller equatorial cut. -/

noncomputable section

open Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null Fields
open private polarOrder from QG.Scalar.Measurements.Stations.Rays.StationCutProjections
open private stationCutListLinear from QG.Scalar.Measurements.Stations.Rays.StationJoinedForm

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem stationWard_restrictMode {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hdb : d ≤ b)
    (n : ℕ) {f p g q : ℝ → ℝ} (h : StationCutRegular b f p) (k : StationCutRegular b g q)
    (eq : stationCutMode b n f p = stationCutMode b n g q) :
    stationCutMode d n f p = stationCutMode d n g q := by
  obtain ⟨hf, hp, _, _⟩ := stationCutMode_ae hb n h
  obtain ⟨hg, hq, _, _⟩ := stationCutMode_ae hb n k
  rw [eq] at hf hp
  have hPos : f =ᵐ[volume.restrict (Ioo (0:ℝ) b)] g :=
    (hf.symm.trans hg).mono fun x hx => (div_left_inj' hb.ne').mp hx
  have hMom : p =ᵐ[volume.restrict (Ioo (0:ℝ) b)] q := hp.symm.trans hq
  have hPosOn := Measure.eqOn_Ioo_of_ae_eq volume hPos
    (fun x hx => (h.1 x (Ioo_subset_Icc_self hx)).continuousAt.continuousWithinAt)
    (fun x hx => (k.1 x (Ioo_subset_Icc_self hx)).continuousAt.continuousWithinAt)
  have hMomOn := Measure.eqOn_Ioo_of_ae_eq volume hMom
    (h.2.2.mono Ioo_subset_Icc_self) (k.2.2.mono Ioo_subset_Icc_self)
  have restrict {u v : ℝ → ℝ} (huv : StationCutRegular b u v) : StationCutRegular d u v :=
    ⟨fun x hx => huv.1 x (Icc_subset_Icc_right hdb hx),
      huv.2.1, huv.2.2.mono (Icc_subset_Icc_right hdb)⟩
  refine stationCutMode_congr hd n (restrict h) (restrict k) ?_
  intro x hx
  have hx' := Ioo_subset_Ioo_right hdb hx
  exact ⟨hPosOn hx', hMomOn hx'⟩

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ a b d : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p} {Z : SeedBox e hχ d τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B} {T : Amp → FaceAffineL2 (Z.D θ).B}

theorem StationRankBox.wardSmaller (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {K : ℝ} (hK : 1 ≤ K) (bound : C.CanonicalBound K)
    (R₀ : StationRankBox D Z) (hθ₀ : θ ∈ closedBall p Z.r)
    (C₀ : StationRankCone D Z θ (fun q => R₀.u (θ,q)) (fun q => R₀.v (θ,q)) T)
    (hd : d ≤ b) (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) (f : Amp) (hf : Annular f)
    {W : Profile} (Y : StationCapField C W) (hy : C.CutRead f (Y.cut S P)) :
    C₀.CutRead f (Y.wardCut S P d) ∧
    ∃ q r : StationCutSlot S P → ℝ → ℝ,
      (∀ i, StationCutRegular b (q i) (r i)) ∧
      Y.cut S P = stationCauchyCut b true q r ∧ Y.wardCut S P d = stationCauchyCut d true q r := by
  obtain ⟨q, r, hReg, hBig, hSmall⟩ := R.wardMatch hθ C R₀ hθ₀ C₀ hd S P ho f hf
  obtain ⟨_, read, _⟩ := R.wardCharts hθ C hK bound S P ho
  have hb := C.P.radius_pos
  have hd₀ := C₀.P.radius_pos
  let X : StationCutInside hb true S P := ⟨Y.cut S P, R.cut_mem hθ C S P ho Y⟩
  let U : StationCutInside hb true S P := ⟨stationCauchyCut b true q r, by
    obtain ⟨_, _, _, _, _, _, _, _, _, F, hF, _⟩ := hBig
    rw [hF]
    exact R.cut_mem hθ C S P ho F⟩
  have hNorm : ‖X - U‖ ≤ 0 := by
    refine stationCauchyNorm hb true (X - U) le_rfl ?_
    intro z hz L _ _
    obtain ⟨_, _, hRead⟩ := read z hz
    have hPair : (Y.cut S P).form z = (stationCauchyCut b true q r).form z :=
      (hRead f _ hy).trans (hRead f _ hBig).symm
    change |stationCutListLinear (Y.cut S P - stationCauchyCut b true q r) z| ≤ 0 * L
    rw [map_sub, LinearMap.sub_apply]
    change |(Y.cut S P).form z - (stationCauchyCut b true q r).form z| ≤ 0 * L
    simp only [hPair, sub_self, abs_zero, zero_mul, le_rfl]
  have hLarge : Y.cut S P = stationCauchyCut b true q r :=
    congrArg Subtype.val (sub_eq_zero.mp (norm_le_zero_iff.mp hNorm))
  have hSmaller : Y.wardCut S P d = stationCauchyCut d true q r := by
    apply PiLp.ext
    intro slot
    change Y.wardCut S P d slot =
      stationCutMode d (order true (stationCutIndex slot)) (q slot) (r slot)
    have hSlot := congrArg (fun F : StationCutList b S P => F slot) hLarge
    change Y.cut S P slot =
      stationCutMode b (order true (stationCutIndex slot)) (q slot) (r slot) at hSlot
    rcases slot with j | ⟨m, i⟩
    · exact stationWard_restrictMode hb hd₀ hd (order true j.val)
        ((Y.ordinary j.val (ho j.val j.property)).1.equator hb) (hReg (Sum.inl j)) hSlot
    · simp only [stationCutIndex, Sum.elim_inr, polarOrder] at hSlot ⊢
      exact stationWard_restrictMode hb hd₀ hd m.val.1.val
        (R.polarEquator hθ C Y m.val i) (hReg (Sum.inr (m,i))) hSlot
  exact ⟨hSmaller ▸ hSmall, q, r, hReg, hLarge, hSmaller⟩

end QG.Scalar.Measurements.Stations
