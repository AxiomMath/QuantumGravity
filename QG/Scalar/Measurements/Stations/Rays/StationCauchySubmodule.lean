import QG.Scalar.Measurements.Stations.Rays.StationCutWeak
import QG.Scalar.Measurements.Stations.Rays.StationCutProduct
import QG.Scalar.Measurements.Stations.Rays.StationCutOperations

/-! Compact radial test lists form a real submodule. -/

noncomputable section

open Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private compactCut_regular from QG.Scalar.Measurements.Stations.Rays.StationCutWeak

private theorem compactRadial_zero {b : ℝ} (hb : 0 < b) (n : ℕ) :
    StationCutTest b n 0 := by
  have hSmooth : ContDiff ℝ ∞ (0 : ℝ → ℝ) := contDiff_zero_fun
  have hSupport : tsupport (0 : ℝ → ℝ) ⊆ Ioo 0 b := by simp
  have hReg := compactCut_regular hSmooth hSmooth hSupport
  refine ⟨0, 0, hSmooth, hSmooth, .zero, .zero, hSupport, hSupport, ?_⟩
  simpa only [sub_self] using stationCutMode_sub hb n hReg hReg hReg
    (fun _ _ => by simp)

private theorem compactRadial_sub {b : ℝ} (hb : 0 < b) {n : ℕ}
    {X Y : StationCutMode b} (hX : StationCutTest b n X) (hY : StationCutTest b n Y) :
    StationCutTest b n (X-Y) := by
  obtain ⟨f, p, hf, hp, hfCompact, hpCompact, hfSupport, hpSupport, rfl⟩ := hX
  obtain ⟨g, q, hg, hq, hgCompact, hqCompact, hgSupport, hqSupport, rfl⟩ := hY
  have hF : tsupport (f-g) ⊆ Ioo 0 b := (tsupport_sub _ _).trans (union_subset hfSupport hgSupport)
  have hP : tsupport (p-q) ⊆ Ioo 0 b := (tsupport_sub _ _).trans (union_subset hpSupport hqSupport)
  refine ⟨f-g, p-q, hf.sub hg, hp.sub hq, hfCompact.sub hgCompact, hpCompact.sub hqCompact,
    hF, hP, ?_⟩
  exact stationCutMode_sub hb n (compactCut_regular hf hp hfSupport)
    (compactCut_regular hg hq hgSupport) (compactCut_regular (hf.sub hg) (hp.sub hq) hF)
    (fun _ _ => ⟨rfl, rfl⟩)

private theorem compactRadial_smul {b : ℝ} (hb : 0 < b) {n : ℕ} (r : ℝ)
    {X : StationCutMode b} (hX : StationCutTest b n X) : StationCutTest b n (r • X) := by
  obtain ⟨f, p, hf, hp, hfCompact, hpCompact, hfSupport, hpSupport, rfl⟩ := hX
  have hSupport (k : ℝ → ℝ) : tsupport (r • k) ⊆ tsupport k :=
    tsupport_smul_subset_right (fun _ : ℝ => r) k
  have hF := (hSupport f).trans hfSupport
  have hP := (hSupport p).trans hpSupport
  refine ⟨r • f, r • p, hf.const_smul r, hp.const_smul r,
    hfCompact.smul_left (f := fun _ => r), hpCompact.smul_left (f := fun _ => r), hF, hP, ?_⟩
  exact stationCutMode_scale hb n r (compactCut_regular hf hp hfSupport)
    (compactCut_regular (hf.const_smul r) (hp.const_smul r) hF) (fun _ _ => ⟨rfl, rfl⟩)

theorem stationCauchySubmodule {b : ℝ} (hb : 0 < b) (a : Bool)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    ∃ Z : Submodule ℝ (StationCutList b S P), ∀ z, z ∈ Z ↔
      ∀ i, StationCutTest b (order a (stationCutIndex i)) (z i) := by
  let Z : Submodule ℝ (StationCutList b S P) :=
    { carrier := {z | ∀ i, StationCutTest b (order a (stationCutIndex i)) (z i)}
      zero_mem' := by
        intro i
        simpa only [PiLp.zero_apply] using compactRadial_zero hb (order a (stationCutIndex i))
      add_mem' := by
        intro z v hz hv i
        simpa only [PiLp.add_apply, neg_one_smul, sub_neg_eq_add] using
          compactRadial_sub hb (hz i) (compactRadial_smul hb (-1) (hv i))
      smul_mem' := by
        intro r z hz i
        simpa only [PiLp.smul_apply] using compactRadial_smul hb r (hz i) }
  exact ⟨Z, fun _ => Iff.rfl⟩

end QG.Scalar.Measurements.Stations
