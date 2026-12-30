import QG.Scalar.Scattering.Delay.DelayStarSchur
import QG.Canonical.RadialForms

/-! The cut conserving quartic as a bounded sesquilinear form on the
finite Cartesian product of spectator and active spin columns. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

open private leftCartesian rightCartesian shellEnergySet from QG.Scalar.Scattering.LowerClock.LiftIntegrability
open private ActiveColumn pairSlotTerm pairSlotTerm_integrable_bound from QG.Scalar.Scattering.Delay.DelayStarSchur

private def pairSlotMeasure (p : Packets x) (D : ℝ) (n : ℕ) :
    Measure (Shell n × (Shell 2 × Shell 2)) :=
  (volume : Measure (Shell n)).prod ((p.measure 2 2).restrict (shellEnergySet 2 2 D))

private theorem pairSlot_coords_quasi (p : Packets x) (D : ℝ) (n : ℕ) :
    QuasiMeasurePreserving (fun z : Shell n × (Shell 2 × Shell 2) =>
      (z.1, leftCartesian c z.2)) (pairSlotMeasure p D n)
      ((volume : Measure (Shell n)).prod (volume : Measure (Shell 2))) ∧
    QuasiMeasurePreserving (fun z : Shell n × (Shell 2 × Shell 2) =>
      (z.1, rightCartesian c z.2)) (pairSlotMeasure p D n)
      ((volume : Measure (Shell n)).prod (volume : Measure (Shell 2))) := by
  let ν : Measure (Shell n) := volume
  have hμ := p.coarea 2 2 (by decide) (by decide)
  let := conservation_sigmaFinite hμ
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  let h := quasiMeasurePreserving_smul (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')
  have hm : pairSlotMeasure p D n ≤ ν.prod (p.measure 2 2) :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  exact ⟨(QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id ν) (h.comp hL)).mono_left hm.absolutelyContinuous,
    (QuasiMeasurePreserving.prodMap (QuasiMeasurePreserving.id ν) (h.comp hR)).mono_left hm.absolutelyContinuous⟩

private def pairSlotForm (p : Packets x) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (D : ℝ) (n : ℕ) (i j : Spins 2) {C L : ℝ} (hCL : ShellWeightedMarginalAt p K D i j C L) :
    ActiveColumn n →L[ℂ] ActiveColumn n →L⋆[ℂ] ℂ := by
  let μ := pairSlotMeasure p D n
  let F := pairSlotTerm c (n := n) K i j
  have hI (u v : ActiveColumn n) : Integrable (F u v) μ :=
    (pairSlotTerm_integrable_bound p K hK D n i j hCL u v).1
  obtain ⟨hL, hR⟩ := pairSlot_coords_quasi p D n
  refine LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun u v => ∫ z, F u v z ∂μ) ?_ ?_ ?_ ?_)
    (Real.sqrt C * Real.sqrt L) ?_
  · intro u u' v
    rw [← integral_add (hI u v) (hI u' v)]
    apply integral_congr_ae
    filter_upwards [hL.ae (Lp.coeFn_add u u')] with z hz
    simp only [F, pairSlotTerm, hz, Pi.add_apply, mul_add]
  · intro a u v
    simp only [RingHom.id_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [hL.ae (Lp.coeFn_smul a u)] with z hz
    simp only [F, pairSlotTerm, hz, Pi.smul_apply, smul_eq_mul]
    ring
  · intro u v v'
    rw [← integral_add (hI u v) (hI u v')]
    apply integral_congr_ae
    filter_upwards [hR.ae (Lp.coeFn_add v v')] with z hz
    simp only [F, pairSlotTerm, hz, Pi.add_apply, mul_add, map_add, add_mul]
  · intro a u v
    simp only [← integral_smul]
    apply integral_congr_ae
    filter_upwards [hR.ae (Lp.coeFn_smul a v)] with z hz
    simp only [F, pairSlotTerm, hz, Pi.smul_apply, smul_eq_mul, map_mul, starRingEnd_apply]
    ring
  · intro u v
    exact (pairSlotTerm_integrable_bound p K hK D n i j hCL u v).2

private theorem pairSlotForm_apply (p : Packets x) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (D : ℝ) (n : ℕ) (i j : Spins 2) {C L : ℝ} (hCL : ShellWeightedMarginalAt p K D i j C L)
    (u v : ActiveColumn n) :
    pairSlotForm p K hK D n i j hCL u v =
      ∫ z, pairSlotTerm c K i j u v z ∂pairSlotMeasure p D n := rfl

private abbrev AllActiveColumns (n : ℕ) := Spins n → Spins 2 → ActiveColumn n

private def activeColumnAt (n : ℕ) (a : Spins n) (i : Spins 2) :
    AllActiveColumns n →L[ℂ] ActiveColumn n :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Spins 2 => ActiveColumn n) i).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Spins n => Spins 2 → ActiveColumn n) a)

private def activeCutQuartic (p : Packets x) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (D : ℝ) (hW : ShellWeightedMarginals p K D) (n : ℕ) :
    AllActiveColumns n →L[ℂ] AllActiveColumns n →L⋆[ℂ] ℂ :=
  (Canonical.RadialForms.coefficient 2 2 n : ℂ) •
    ∑ a : Spins n, ∑ i : Spins 2, ∑ j : Spins 2,
      (((ContinuousLinearMap.compSL (AllActiveColumns n) (ActiveColumn n) ℂ
        (RingHom.id ℂ) (starRingEnd ℂ)).flip (activeColumnAt n a j)).comp
        ((pairSlotForm p K hK D n i j (hW i j).choose_spec.choose_spec).comp (activeColumnAt n a i)))

private theorem activeCutQuartic_apply (p : Packets x) (K : KernelRS 2 2)
    (hK : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => K z.1 z.2 i j))
    (D : ℝ) (hW : ShellWeightedMarginals p K D) (n : ℕ) (u v : AllActiveColumns n) :
    activeCutQuartic p K hK D hW n u v = (Canonical.RadialForms.coefficient 2 2 n : ℂ) *
      ∑ a : Spins n, ∑ i : Spins 2, ∑ j : Spins 2,
        ∫ z, pairSlotTerm c K i j (u a i) (v a j) z ∂pairSlotMeasure p D n := by
  simp [activeCutQuartic, pairSlotForm_apply, activeColumnAt]

end QG.Scalar.Scattering
