import QG.Scalar.Scattering.Transport.FieldMarkerTest
import QG.Scalar.Scattering.Transport.FieldCutRelabel

/-! A fixed marker profile times changing spectator and total-momentum coefficients. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Canonical.CellFrame

open private fieldMarkerChart fieldMarkerChart_measurePreserving
  from QG.Scalar.Scattering.Transport.FieldMarkerPhase
open private trialJacobian_pos from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private trialMemLp_section from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialFibreAdjoint

set_option autoImplicit false

private theorem fieldMarkerFactor_relabel_measurePreserving {k l : ℕ}
    (e : Fin k ≃ Fin l) : MeasurePreserving (fun q : Shell l => q ∘ e) volume volume := by
  have h : k = l := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst l
  exact Boson.shell_perm_preserving e

private theorem fieldMarkerFactor_unrelabel {c : Constants} {g k l : ℕ}
    {v : ℕ → Shell k → ℂ} (e : Fin k ≃ Fin l)
    (h : FieldCutTest c g (fun j (q : Shell l) => v j (q ∘ e))) : FieldCutTest c g v := by
  have hk : k = l := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst l
  have he (q : Shell k) : (q ∘ e.symm) ∘ e = q :=
    funext fun i => congrArg q (e.symm_apply_apply i)
  simpa only [he] using h.relabel e.symm

private theorem fieldMarkerFactor_span {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    (v : ℕ → Y → ℂ) (hv : ∀ j, MemLp (v j) 2 ρ)
    (w : Y → ℂ) (a : ℕ → ℂ) (hf : ∀ j, v j =ᵐ[ρ] fun y => w y * a j) :
    ∃ V : Submodule ℂ (Lp ℂ 2 ρ), FiniteDimensional ℂ V ∧
      ∀ j, ∃ z ∈ V, ∀ᵐ y ∂ρ, z y = v j y := by
  classical
  by_cases h : ∃ j, a j ≠ 0
  · obtain ⟨j, hj⟩ := h
    have hw : MemLp w 2 ρ := by
      refine MemLp.ae_eq ?_ ((hv j).const_smul (a j)⁻¹)
      filter_upwards [hf j] with y hy
      change (a j)⁻¹ * v j y = w y
      rw [hy, mul_comm (w y), ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
    let z := hw.toLp w
    let V := ℂ ∙ z
    refine ⟨V, inferInstance, fun j => ⟨a j • z, ?_, ?_⟩⟩
    · exact V.smul_mem (a j) (Submodule.subset_span (Set.mem_singleton z))
    · filter_upwards [Lp.coeFn_smul (a j) z, hw.coeFn_toLp, hf j] with y hs hz hy
      rw [hs, Pi.smul_apply, hz, hy, smul_eq_mul, mul_comm (a j)]
  · refine ⟨⊥, inferInstance, fun j => ⟨0, Submodule.zero_mem _, ?_⟩⟩
    have hj : a j = 0 := by by_contra hne; exact h ⟨j, hne⟩
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ρ), hf j] with y hz hy
    simp only [hz, hy, hj, mul_zero, Pi.zero_apply]

/-- When the last three legs carry a fixed multiplier, a moving coefficient
depending only on the spectators and marker total gives a cut test. -/
theorem FieldCutTest.of_marker_factor (c : Constants) (g n : ℕ) (v : ℕ → Shell (n+3) → ℂ)
    (hv : ∀ j, MemLp (v j) 2 volume)
    (hbound : ∃ C : ℝ, ∀ j, (∫ q, ‖v j q‖ ^ 2) ≤ C)
    (W : Shell (n+3) → ℂ)
    (hf : ∀ j, ∃ F : Shell n → Space3 → ℂ, ∀ᵐ q ∂volume,
      v j q = W q * F (q ∘ Fin.castAdd 3) (c.length • ∑ i : Fin 3, q (Fin.natAdd n i))) :
    FieldCutTest c g v := by
  classical
  let e : Fin (n+3) ≃ Fin (3+n) := finAddFlip
  let v' (j : ℕ) (q : Shell (3+n)) := v j (q ∘ e)
  let W' (q : Shell (3+n)) := W (q ∘ e)
  have hRelabel := fieldMarkerFactor_relabel_measurePreserving e
  have hv' (j : ℕ) : MemLp (v' j) 2 volume := (hv j).comp_measurePreserving hRelabel
  have hbound' : ∃ C : ℝ, ∀ j, (∫ q, ‖v' j q‖ ^ 2) ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    refine ⟨C, fun j => ?_⟩
    have hSq := (memLp_two_iff_integrable_sq_norm (hv j).aestronglyMeasurable).mp (hv j)
    have hMeas : AEStronglyMeasurable (fun q => ‖v j q‖ ^ 2)
        ((volume : Measure (Shell (3+n))).map (fun q => q ∘ e)) :=
      hRelabel.map_eq.symm ▸ hSq.aestronglyMeasurable
    change (∫ q, ‖v j (q ∘ e)‖ ^ 2) ≤ C
    rw [← integral_map hRelabel.measurable.aemeasurable hMeas, hRelabel.map_eq]
    exact hC j
  let σ := (volume : Measure (Shell n)).prod (volume : Measure Space3)
  let ρ := (volume : Measure (Shell 2))
  let μ := Real.toNNReal ((c.hbar ^ 3)⁻¹) • σ
  let A := fieldMarkerChart c 2 n
  have hA : MeasurePreserving A (μ.prod ρ) volume := by
    change MeasurePreserving A ((ENNReal.ofReal ((c.hbar ^ 3)⁻¹) • σ).prod ρ) volume
    rw [Measure.prod_smul_left]
    exact fieldMarkerChart_measurePreserving c 2 n
  have hσ : σ ≪ μ :=
    Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr (trialJacobian_pos c)).ne'
  have hSection : ∀ᵐ b ∂μ, ∀ j, MemLp (fun u => v' j (A (b,u))) 2 ρ :=
    ae_all_iff.mpr fun j => trialMemLp_section ((hv' j).comp_measurePreserving hA)
  choose F hF using hf
  let a (j : ℕ) (b : Shell n × Space3) := F j b.1 (c.length • (c.hbar⁻¹ • b.2))
  have hSpectators (p : Shell 3) (w : Shell n) :
      (Fin.append p w ∘ e) ∘ Fin.castAdd 3 = w := by
    funext i
    simp only [e, Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_right]
  have hMarker (p : Shell 3) (w : Shell n) (i : Fin 3) :
      (Fin.append p w ∘ e) (Fin.natAdd n i) = p i := by
    simp only [e, Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left]
  have hTotal (b : Shell n × Space3) (u : Shell 2) :
      (∑ i : Fin 3, atSpatial c b.2 u i) = c.hbar⁻¹ • b.2 := by
    have h := total_atSpatial c b.2 u
    simp only [total, Prod.snd_sum, nullVec, Pi.smul_apply, ← Finset.smul_sum] at h
    exact (inv_smul_smul₀ c.quantum.ne' _).symm.trans
      (congrArg (fun P : Space3 => c.hbar⁻¹ • P) h)
  have hFactor : ∀ᵐ b ∂μ, ∀ j, (fun u => v' j (A (b,u))) =ᵐ[ρ]
      (fun u => W' (A (b,u)) * a j b) := by
    refine ae_all_iff.mpr fun j => ?_
    have hProd : ∀ᵐ z ∂μ.prod ρ, v' j (A z) = W' (A z) * a j z.1 := by
      filter_upwards [hA.quasiMeasurePreserving.ae (hRelabel.quasiMeasurePreserving.ae (hF j))]
        with z hz
      simpa only [v', W', a, A, fieldMarkerChart, hSpectators, hMarker, hTotal] using hz
    exact Measure.ae_ae_of_ae_prod hProd
  have hfinite :
      ∀ᵐ b ∂σ, ∃ V : Submodule ℂ (Lp ℂ 2 ρ), FiniteDimensional ℂ V ∧
        ∀ j, ∃ z ∈ V, ∀ᵐ u ∂ρ, z u = v' j (A (b,u)) := by
    apply hσ.ae_le
    filter_upwards [hSection, hFactor] with b hb hfb
    exact fieldMarkerFactor_span _ hb (fun u => W' (A (b,u))) (fun j => a j b) hfb
  exact fieldMarkerFactor_unrelabel e
    (FieldCutTest.of_marker c g 2 n (by decide) v' hv' hbound' hfinite)

end QG.Scalar.Scattering
