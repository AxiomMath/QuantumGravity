import QG.Scalar.Scattering.LateTime.Angles.LateRestExtension

/-! From a local extension on the conserving rest shells to a Cartesian
chart for the moving laboratory kernel. This applies in either direction. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private late_massShell_shellAt from QG.Scalar.Scattering.LateTime.Angles.LateRestBoost

variable {r s m l : ℕ} {δ ρ e B : ℝ}

private theorem late_near_shell {q : Shell s} {u : Shell r} (hδ : 0 < δ)
    (hu : total u = (1,0)) (hn : ∀ a, u a ≠ 0) (hq : LateLabRegion δ e q) :
    ∀ᶠ z in 𝓝 q, let p := lateMovingShell (fun _ : Shell s => u) z
      massShell p ∧ massShell z ∧ total p = total z := by
  have ht : Continuous (total (n:=s)) := by unfold total nullVec; fun_prop
  have hnz : ∀ᶠ z in 𝓝 q, ∀ a, z a ≠ 0 := by
    apply eventually_all.mpr
    intro a
    exact (continuous_apply a).continuousAt.eventually_ne
      (norm_pos_iff.mp (hδ.trans_le (hq.leg a)))
  filter_upwards [ht.continuousAt.eventually (isOpen_futureCone.mem_nhds (hq.future hδ)),hnz]
    with z hz hl
  exact ⟨late_massShell_shellAt hz hu hn,⟨hl,invariantMass_pos_of_future _ hz⟩,total_shellAt _ hu _ hz⟩

private theorem late_extended_motion {p : Shell s → Shell r} {q : Shell s}
    {R : KernelRS r s} (h : LateRestExtension R ρ B)
    (hB : 1 ≤ B) (hρ : ρ ≤ δ^2/2) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hp : LateLabRegion δ 1 (p q)) (hq : LateLabRegion δ 1 q) (ht : total (p q) = total q)
    (hnear : ∀ᶠ z in 𝓝 q, massShell (p z) ∧ massShell z ∧ total (p z) = total z)
    (hm : LateMotion p q (B^2)) (hl : LateMotion latePhysicalRest (p q) B)
    (hr : LateMotion latePhysicalRest q B) (i : Spins r) (j : Spins s) :
    LateLabJet (fun z => R (latePhysicalRest (p z)) (latePhysicalRest z) i j) q (B^4) := by
  let F := fun z => (latePhysicalRest (p z),latePhysicalRest z)
  have hF : LateMotion F q (B^3) := by
    have h₁ : LateMotion (fun z => latePhysicalRest (p z)) q (B^3) :=
      (hm.comp hl).mono (le_of_eq (by ring))
    exact h₁.prod (hr.mono (le_self_pow₀ hB (by decide)))
  have hρδ : ρ ≤ δ := hρ.trans ((half_le_self (sq_nonneg _)).trans
    (pow_le_of_le_one hδ.1.le hδ.2 (by decide : 2 ≠ 0)))
  have hM := hq.future hδ.1
  obtain ⟨f,he,hf⟩ := h (latePhysicalRest (p q)) (latePhysicalRest q) (invariantMass (total q))
    (by rw [late_physical_total (hp.future hδ.1),ht])
    (late_physical_total hM) ⟨hρδ.trans hq.mass,(mass_le_lab_energy _ hM).trans hq.energy⟩
    (fun a => hρ.trans (late_physical_floor hδ.1 hp a))
    (fun a => hρ.trans (late_physical_floor hδ.1 hq a)) i j
  refine ((LateLabJet.comp hF hf (one_le_pow₀ hB)).mono (le_of_eq (by ring))).congr ?_
  filter_upwards [hnear,hF.1.continuousAt.eventually he] with y hy hy'
  have h₁ := late_physical_total (future_total_of_massShell hy.1)
  rw [hy.2.2] at h₁
  exact (hy' _ hy.2.1.2 h₁ (late_physical_total (future_total_of_massShell hy.2.1))).symm

set_option maxHeartbeats 800000 in
theorem late_extended_chart (m l : ℕ) :
    ∃ a : ℕ, ∃ C ≥ (1 : ℝ), ∀ {δ ρ e B : ℝ} {K R : KernelRS (2+m) (2+l)},
      δ ∈ Ioc (0 : ℝ) 1 → ρ ≤ δ^2/2 → e ≤ 1 → C/δ^a ≤ B →
      LateRestTransport K R → LateRestExtension R ρ B →
      LateLabChart K δ e ((1+(occupationRestMeasure m).real univ * latePullCost (2+m) (2+l))*B^8) := by
  obtain ⟨a,C,hC,hchart⟩ := late_fixed_chart m l
  obtain ⟨b,H,hH,hpull⟩ := late_lab_pull_jet (2+m) (2+l)
  obtain ⟨d,L,hL,hleft⟩ := late_physical_motion (2+m)
  obtain ⟨f,J,hJ,hright⟩ := late_physical_motion (2+l)
  let V := (occupationRestMeasure m).real univ
  let U := latePullCost (2+m) (2+l)
  let G := C+H+L+J
  let N := a+b+d+f
  have hG : 1 ≤ G := by unfold G; linarith
  refine ⟨N,G,hG,?_⟩
  intro δ ρ e B K R hδ hρ he hB ht h
  have hB₁ := (late_one_le_price hδ hG).trans hB
  have hB₀ := zero_le_one.trans hB₁
  have hV : 0 ≤ V := measureReal_nonneg
  have hU : 0 ≤ U := late_pull_cost_nonneg _ _
  have hbig {X : ℝ} {k : ℕ} (hx : 1 ≤ X) (hx' : X ≤ G) (hk : k ≤ N) : X/δ^k ≤ B :=
    (late_lab_enlarge hδ (zero_le_one.trans hx) hx' hk).trans hB
  have hC' := hbig hC (by unfold G; linarith) (show a ≤ N by unfold N; omega)
  have hH' := hbig hH (by unfold G; linarith) (show b ≤ N by unfold N; omega)
  have hL' := hbig hL (by unfold G; linarith) (show d ≤ N by unfold N; omega)
  have hJ' := hbig hJ (by unfold G; linarith) (show f ≤ N by unfold N; omega)
  refine hchart hδ he hC' (G:=U*B^8) (by positivity) ?_ ?_ ?_
  · exact (pow_le_pow_right₀ hB₁ (by decide : 2 ≤ 8)).trans (le_mul_of_one_le_left
      (by positivity) (le_add_of_nonneg_right (mul_nonneg hV hU)))
  · change V*(U*B^8) ≤ (1+V*U)*B^8
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  intro u q hu hn hq p hp hm hleg i j
  have hq' : LateLabRegion δ 1 q := ⟨hq.energy.trans he,hq.mass,hq.leg⟩
  have hp' : LateLabRegion δ 1 (p q) := ⟨hp.symm ▸ hq'.energy,hp.symm ▸ hq.mass,hleg⟩
  have hs := late_near_shell hδ.1 hu hn hq
  let F := fun z => R (latePhysicalRest (p z)) (latePhysicalRest z)
  have hj := late_extended_motion h hB₁ hρ hδ hp' hq' hp hs hm
    ((hleft _ hδ _ hp').mono hL') ((hright _ hδ _ hq').mono hJ')
  have hl := hpull hδ he hH' hq hp hm hleg F hj i j
  refine (hl.mono (show U * B^4 * B^4 ≤ U * B^8 from le_of_eq (by ring))).congr ?_
  filter_upwards [hs] with z hz
  exact ht _ _ hz.1 hz.2.1 hz.2.2 i j

end QG.Scalar.Scattering
