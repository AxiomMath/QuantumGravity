import QG.Scalar.Scattering.LateTime.Groups.LateHardRestJet
import QG.Scalar.Scattering.LateTime.Groups.LateHardRestChart
import QG.Scalar.Scattering.Radial.RadialHardDilation

/-! A single physical box and two derivative prices on every rest line
through the external hard packets. Its size is independent of the date. -/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {c : Constants} {m : ℕ} {P : Set (Shell (2+m))} {F : Set (Sector (2+m))}

/-- Zeroth and first logarithmic derivatives on the unit-scale family.
The representative on each line vanishes identically outside the box. -/
theorem late_hard_box (ϑ : Cutoff) (hP : IsCompact P) (hp : ∀ p ∈ P, massShell p)
    (hF : SmoothPackets c F P) :
    ∃ R ≥ (1 : ℝ), ∀ u ∈ F, ∀ v : Space3, ∀ q : Shell (2+m), total q = (1,0) →
      (∀ l, q l ≠ 0) → ∀ i : Spins (2+m),
      let f := fun y => restWave ϑ v q u y i
      ContDiff ℝ 1 f ∧ ∀ y, (f y ≠ 0 → ‖v‖ ≤ R ∧ |y| ≤ R) ∧
        ‖f y‖ ≤ R ∧ ‖deriv f y‖ ≤ R := by
  obtain ⟨S,hS,hlegs,hzero⟩ := late_hard_rest_chart ϑ hP hp hF
  obtain ⟨C,hC,hjet⟩ := late_hard_rest_jet ϑ hF hS hlegs
  obtain ⟨D,hD⟩ := hS.bddAbove_image
    (continuous_norm.continuousOn : ContinuousOn (fun z => ‖z‖) S)
  let R := max 1 (max C D)
  have hCR : C ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hDR : D ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,le_max_left _ _,?_⟩
  intro u hu v q ht hn i f
  have hdiff := contDiff_restWave_of_nonzero_rest_legs ϑ v hn i
    (u := u) (fun j => contDiff_infty.mpr ((hF.1 u hu).2.2 j))
  refine ⟨hdiff.of_le (by simp),fun y => ?_⟩
  let z : OccupationLogMassSpace m := ((v,q),y)
  by_cases hz : z ∈ S
  · have hb : ‖z‖ ≤ R := (hD (mem_image_of_mem _ hz)).trans hDR
    obtain ⟨hv,hy⟩ := hjet u hu z hz i
    exact ⟨fun _ => ⟨(norm_fst_le z.1).trans ((norm_fst_le z).trans hb),
      (Real.norm_eq_abs y) ▸ (norm_snd_le z).trans hb⟩,hv.trans hCR,hy.trans hCR⟩
  have hnear : f =ᶠ[𝓝 y] fun _ => 0 := by
    have hcont : Continuous (fun r : ℝ => ((v,q),r)) := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.preimage_mem_nhds
      (hS.isClosed.isOpen_compl.mem_nhds hz)] with r hr
    exact hzero u hu ((v,q),r) ht hr i
  rw [hnear.eq_of_nhds,hnear.deriv_eq,deriv_const',norm_zero]
  exact ⟨fun h => (h rfl).elim,hC.trans hCR,hC.trans hCR⟩

end QG.Scalar.Scattering
