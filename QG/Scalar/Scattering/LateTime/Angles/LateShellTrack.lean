import QG.Scalar.Scattering.LateTime.Angles.LateLabPrices
import QG.Scalar.Scattering.LateTime.Angles.LateShellMap

/-! Motion of a point on the incident fibre as the laboratory output
changes. At fixed rest shape the same chart serves all output points. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lateShellMap_total_lipschitz lateShellMap_total_smooth
  from QG.Scalar.Scattering.LateTime.Angles.LateShellMap
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

variable {r s m l : ℕ} {B C δ : ℝ}

def lateMovingShell (u : Shell s → Shell r) (z : Shell s) : Shell r :=
  shellAt (u z) (invariantMass (total z)) (total z)

theorem late_one_le_price {b : ℕ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hC : 1 ≤ C) :
    1 ≤ C/δ^b := (one_le_div (pow_pos hδ.1 _)).mpr ((pow_le_one₀ hδ.1.le hδ.2).trans hC)

theorem LateMotion.pair_id {f : Shell s → Shell r} {z : Shell s}
    (hf : LateMotion f z B) (hB : 1 ≤ B) : LateMotion (fun y => (f y,y)) z B := by
  have h : LateMotion (id : Shell s → Shell s) z B :=
    ⟨contDiffAt_id,by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le.trans hB⟩
  exact hf.prod h

theorem late_shell_motion (r s : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (1 : ℝ), ∀ {δ e B : ℝ} {u : Shell s → Shell r} {z : Shell s},
      δ ∈ Ioc (0 : ℝ) 1 → e ≤ 1 → C/δ^b ≤ B → LateLabRegion δ e z →
      total (u z) = (1,0) → (∀ a, u z a ≠ 0) → LateMotion u z B →
      total (lateMovingShell u z) = total z ∧ LateMotion (lateMovingShell u) z (B^2) := by
  obtain ⟨b,C,hC,h⟩ := late_shell_map_jet r
  let H := 1+C+s
  have hH : 1 ≤ H := by unfold H; linarith [(Nat.cast_nonneg (α:=ℝ) s)]
  refine ⟨b,H,hH,?_⟩
  intro δ e B u z hδ he hB hz hu hn hm
  have hT := hz.future hδ.1
  have h₀ : ‖u z‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a => ?_
    exact (shell_leg_norm_le_total _ a).trans (by rw [hu])
  let F := fun x : Four × Shell r => shellAt x.2 (invariantMass x.1) x.1
  have hF : LateMotion F (total z,u z) (C/δ^b) :=
    h δ hδ _ _ hT (hz.energy.trans he) hz.mass h₀ hn
  have hC' : C/δ^b ≤ B := (late_lab_enlarge hδ hC
    (show C ≤ H by unfold H; linarith [(Nat.cast_nonneg (α:=ℝ) s)]) le_rfl).trans hB
  have hs : (s : ℝ) ≤ B := by
    have h₁ : (s : ℝ) ≤ H := by unfold H; linarith
    exact h₁.trans ((le_div_self (zero_le_one.trans hH) (pow_pos hδ.1 _)
      (pow_le_one₀ hδ.1.le hδ.2)).trans hB)
  have ht : LateMotion total z B :=
    ⟨lateShellMap_total_smooth (fun a => norm_pos_iff.mp (hδ.1.trans_le (hz.leg a))),
      (norm_fderiv_le_of_lipschitz ℝ (lateShellMap_total_lipschitz s)).trans
        (by simpa using hs)⟩
  exact ⟨total_shellAt _ hu _ hT,by rw [pow_two]; exact (ht.prod hm).comp (hF.mono hC')⟩

set_option maxHeartbeats 700000 in
theorem late_fixed_chart (m l : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (1 : ℝ), ∀ {δ e B G J : ℝ} {K : KernelRS (2+m) (2+l)},
      δ ∈ Ioc (0 : ℝ) 1 → e ≤ 1 → C/δ^b ≤ B → 0 ≤ G → B^2 ≤ J →
      (occupationRestMeasure m).real univ * G ≤ J →
      (∀ (u : Shell (2+m)) (q : Shell (2+l)), total u = (1,0) → (∀ a, u a ≠ 0) →
        LateLabRegion δ e q →
        let p := lateMovingShell (fun _ : Shell (2+l) => u)
        total (p q) = total q → LateMotion p q (B^2) → (∀ a, δ ≤ ‖p q a‖) →
        ∀ i j, LateLabJet (fun z => K (p z) z i j) q G) →
      LateLabChart K δ e J := by
  obtain ⟨b,C,hC,h⟩ := late_shell_motion (2+m) (2+l)
  refine ⟨b,C,hC,?_⟩
  intro δ e B G J K hδ he hB hG hJ hGJ hk q _
  let p (u : Shell (2+m)) := lateMovingShell (fun _ : Shell (2+l) => u)
  refine ⟨univ,univ_mem,p,fun z => measurable_shellAt_fixed _ _,?_,fun _ => G,
    integrable_const G,?_,?_⟩
  · intro z _ hz
    exact late_lab_measure (hz.future hδ.1) (MeasurePreserving.id _)
  · rwa [integral_const,smul_eq_mul]
  filter_upwards [ae_occupationRestMeasure_total m,ae_occupationRestMeasure_massShell m]
    with u hu hn
  refine ⟨hG,fun z _ hz => ?_⟩
  have hb := (late_one_le_price hδ hC).trans hB
  have hm : LateMotion (fun _ : Shell (2+l) => u) z B :=
    ⟨contDiffAt_const,by simpa only [fderiv_const_apply,norm_zero] using zero_le_one.trans hb⟩
  obtain ⟨hp,hd⟩ := h (u:=fun _ => u) hδ he hB hz hu hn.1 hm
  exact ⟨hp,(hd.pair_id (one_le_pow₀ hb)).mono hJ,hk u z hu hn.1 hz hp hd⟩

end QG.Scalar.Scattering
