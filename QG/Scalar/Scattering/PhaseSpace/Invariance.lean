import QG.Canonical.Scattering
import QG.Boson.Sectors

/-! Permutation and reversal identities for the conserving coarea tests. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

theorem onShell_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    onShell (k ∘ σ) = onShell k :=
  Equiv.prod_comp σ (fun i => legMeasure (k i))

theorem total_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    total (k ∘ σ) = total k :=
  Equiv.sum_comp σ (fun i => nullVec (k i))

theorem massShell_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    massShell (k ∘ σ) ↔ massShell k := by
  unfold massShell
  rw [total_perm σ k]
  constructor
  · rintro ⟨hlegs, hm⟩
    refine ⟨fun i => ?_, hm⟩
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hlegs (σ.symm i)
  · exact fun h => ⟨fun i => h.1 (σ i), h.2⟩

private def coareaWeight {r s : ℕ} (ε : ℝ) (z : Shell r × Shell s) : ℝ :=
  (2 * Real.pi) ^ 4 * onShell z.1 * onShell z.2 *
    deltaApprox ε (total z.1 - total z.2)

private theorem conservation_changeVariables {r s a b : ℕ}
    {μ : Measure (Shell r × Shell s)} {ν : Measure (Shell a × Shell b)}
    (hμ : Conservation μ) (hν : Conservation ν)
    (e : (Shell a × Shell b) ≃ₜ (Shell r × Shell s))
    (he : MeasurePreserving e volume volume)
    (hm : ∀ z, (massShell (e z).1 ∧ massShell (e z).2) → massShell z.1 ∧ massShell z.2)
    (hw : ∀ ε z, coareaWeight ε (e z) = coareaWeight ε z)
    (f : Shell r × Shell s → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    (∫ z, f (e z) ∂ν) = ∫ z, f z ∂μ := by
  have ht' : ∀ z ∈ tsupport (f ∘ e), massShell z.1 ∧ massShell z.2 := by
    intro z hz
    exact hm z (ht (e z) (tsupport_comp_subset_preimage f e.continuous hz))
  have hL : Tendsto (fun ε => ∫ z, f (e z) * coareaWeight ε z) (𝓝[>] 0)
      (𝓝 (∫ z, f (e z) ∂ν)) := by
    simpa only [coareaWeight, Function.comp_apply, mul_assoc] using
      (hν.2 (f ∘ e) (hc.comp e.continuous) (hs.comp_homeomorph e) ht').2
  have hR : Tendsto (fun ε => ∫ z, f z * coareaWeight ε z) (𝓝[>] 0)
      (𝓝 (∫ z, f z ∂μ)) := by
    simpa only [coareaWeight, mul_assoc] using (hμ.2 f hc hs ht).2
  refine tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun ε => ?_))
  calc
    (∫ z, f z * coareaWeight ε z) = ∫ z, f (e z) * coareaWeight ε (e z) :=
      (he.integral_comp e.measurableEmbedding (fun z => f z * coareaWeight ε z)).symm
    _ = _ := by simp only [hw]

def shellPermHomeomorph {n : ℕ} (σ : Equiv.Perm (Fin n)) : Shell n ≃ₜ Shell n :=
  Homeomorph.piCongrLeft (Y := fun _ => Space3) σ.symm

theorem shellPermHomeomorph_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    shellPermHomeomorph σ k = k ∘ σ := by
  funext i
  change Equiv.piCongrLeft (fun _ : Fin n => Space3) σ.symm k i = k (σ i)
  simp [Equiv.piCongrLeft_apply_eq_cast]

theorem conservation_permute {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    (hμ : Conservation μ) (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s))
    (f : Shell r × Shell s → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    (∫ z, f (z.1 ∘ σ, z.2 ∘ τ) ∂μ) = ∫ z, f z ∂μ := by
  let e := (shellPermHomeomorph σ).prodCongr (shellPermHomeomorph τ)
  have heq (z : Shell r × Shell s) : e z = (z.1 ∘ σ, z.2 ∘ τ) := by
    change (shellPermHomeomorph σ z.1, shellPermHomeomorph τ z.2) = _
    rw [shellPermHomeomorph_apply, shellPermHomeomorph_apply]
  have he : MeasurePreserving e volume volume := by
    rw [funext heq]
    exact (Boson.shell_perm_preserving σ).prod (Boson.shell_perm_preserving τ)
  have hm (z : Shell r × Shell s) :
      (massShell (e z).1 ∧ massShell (e z).2) → massShell z.1 ∧ massShell z.2 := by
    simpa only [heq, massShell_perm] using
      (id : (massShell z.1 ∧ massShell z.2) → massShell z.1 ∧ massShell z.2)
  have hw (ε : ℝ) (z : Shell r × Shell s) : coareaWeight ε (e z) = coareaWeight ε z := by
    simp only [coareaWeight, heq, onShell_perm, total_perm]
  simpa only [heq] using conservation_changeVariables hμ hμ e he hm hw f hc hs ht

theorem conservation_swap {r s : ℕ} {μ : Measure (Shell r × Shell s)}
    {ν : Measure (Shell s × Shell r)} (hμ : Conservation μ) (hν : Conservation ν)
    (f : Shell r × Shell s → ℝ) (hc : Continuous f) (hs : HasCompactSupport f)
    (ht : ∀ z ∈ tsupport f, massShell z.1 ∧ massShell z.2) :
    (∫ z, f z.swap ∂ν) = ∫ z, f z ∂μ := by
  let e := Homeomorph.prodComm (Shell s) (Shell r)
  refine conservation_changeVariables hμ hν e Measure.measurePreserving_swap
    (fun z h => ⟨h.2, h.1⟩) ?_ f hc hs ht
  intro ε z
  change coareaWeight ε (z.2, z.1) = coareaWeight ε z
  simp only [coareaWeight, deltaApprox, norm_sub_rev (total z.2) (total z.1)]
  ring

end QG.Scalar.Scattering
