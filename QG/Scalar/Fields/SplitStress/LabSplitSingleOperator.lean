import QG.Scalar.Fields.Reconstruction.ProbeRemovalLinear

/-! An ordinary one-leg operator for a coefficient in any fixed component. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private dm_zero_probability modeProd_zero cost_zero from QG.Boson.Removal.Linear

set_option autoImplicit false

private def singleMode {E : Type*} [Zero E] (i : Component) (F : Space3 → E)
    (p : Modes 1) : E :=
  if p.2 0 = i then F (p.1 0) else 0

private theorem singleMomentum_preserving :
    MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 => Space3)) volume volume :=
  volume_preserving_piUnique _

private theorem singleMode_integrable {𝕜 : Type*} [RCLike 𝕜] (i : Component)
    {F : Space3 → 𝕜} (hF : Integrable F) : Integrable (singleMode i F) (dm 1) := by
  let spin (a : Spins 1) : 𝕜 := if a 0 = i then 1 else 0
  have hspin : Integrable spin Measure.count := .of_finite
  have h := (singleMomentum_preserving.integrable_comp_of_integrable hF).mul_prod hspin
  change Integrable (fun p : Modes 1 => F (p.1 0) * spin p.2) (dm 1) at h
  unfold singleMode
  simpa only [spin, mul_ite, mul_one, mul_zero] using h

private theorem integral_singleMode {𝕜 : Type*} [RCLike 𝕜] (i : Component)
    {F : Space3 → 𝕜} (hF : Integrable F) :
    (∫ p, singleMode i F p ∂dm 1) = ∫ k, F k := by
  rw [dm, integral_prod _ (singleMode_integrable i hF)]
  have hspin (k : Shell 1) :
      (∑ a : Spins 1, if a 0 = i then F (k 0) else 0) = F (k 0) := by
    calc
      _ = ∑ j : Component, if j = i then F (k 0) else 0 :=
        Fintype.sum_equiv (Equiv.piUnique (fun _ : Fin 1 => Component)) _ _ (fun _ => rfl)
      _ = _ := by simp
  simp only [singleMode, integral_count, hspin]
  exact singleMomentum_preserving.integral_comp' F

private theorem singleMode_norm_sq (i : Component) (F : Space3 → ℂ) :
    (fun p => ‖singleMode i F p‖ ^ 2) = singleMode i (fun k => ‖F k‖ ^ 2) := by
  funext p
  by_cases hp : p.2 0 = i <;> simp [singleMode, hp]

private theorem singleMode_memLp (i : Component) {F : Space3 → ℂ}
    (hF : MemLp F 2 volume) : MemLp (singleMode i F) 2 (dm 1) := by
  let spin (a : Spins 1) : ℂ := if a 0 = i then 1 else 0
  have hspin : AEStronglyMeasurable spin Measure.count :=
    (measurable_of_finite spin).aestronglyMeasurable
  have hm := (hF.comp_measurePreserving singleMomentum_preserving).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (singleMode i F) (dm 1) := by
    have h := hm.comp_fst.mul hspin.comp_snd
    change AEStronglyMeasurable (fun p : Modes 1 => F (p.1 0) * spin p.2) (dm 1) at h
    unfold singleMode
    simpa only [spin, mul_ite, mul_one, mul_zero] using h
  rw [memLp_two_iff_integrable_sq_norm hmeas, singleMode_norm_sq]
  exact singleMode_integrable i (hF.integrable_norm_pow (by decide))

private theorem sqrt_integral_singleMode (i : Component) {F : Space3 → ℂ}
    (hF : MemLp F 2 volume) :
    Real.sqrt (∫ p, ‖singleMode i F p‖ ^ 2 ∂dm 1) = ‖hF.toLp F‖ := by
  rw [singleMode_norm_sq, integral_singleMode i (hF.integrable_norm_pow (by decide))]
  rw [Lp.norm_toLp, hF.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  norm_num [Real.rpow_natCast, ← Real.sqrt_eq_rpow]

/-- The regularized ordinary one-leg operator has the exact coherent entry
at its chosen component and a bound in the weighted scalar L² norm. -/
theorem labSplitSingle_operator {H : Hilbert} (S : Sectors H) {h s : ℝ}
    (hh : 0 < h) (hs : 0 ≤ s) (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m))
    (hw : InverseWaves S (leg h s) G) :
    ∃ C > (0 : ℝ), ∀ (i : Component) (e : Bool) {F : Space3 → ℂ}, MemLp F 2 volume →
      ∀ hW : MemLp (fun k => (probeRemovalWeight 1 k : ℂ) * F k) 2 volume,
      ∃ T : Op H, ‖T‖ ≤ C * ‖hW.toLp _‖ ∧
        ∀ f g : Amp, Amplitude f → Amplitude g → ∀ w, G 1 w = S.expVec g →
          ⟪S.expVec f,T w⟫_ℂ =
            (∫ k, F k * (if e then conj (f k i) else g k i)) * Complex.exp (pairAmp f g) := by
  obtain ⟨C, hC, hnormal⟩ := normal_bounds S hh hs G hG hw 0
  refine ⟨C, hC, ?_⟩
  intro i e F hF hW
  let _ := dm_zero_probability
  let W (k : Space3) : ℂ := (probeRemovalWeight 1 k : ℂ) * F k
  have hmode := singleMode_memLp i hF
  have hweighted := singleMode_memLp i hW
  have hnorm := sqrt_integral_singleMode i hW
  have hcost (p : Modes 1) : cost 1 p = probeRemovalWeight 1 (p.1 0) := by
    simp only [cost, Fin.prod_univ_one, probeRemovalWeight]
  cases e
  · let K : Modes 0 × Modes 1 → ℂ := singleMode i F ∘ Prod.snd
    have hproj : MeasurePreserving (Prod.snd : Modes 0 × Modes 1 → Modes 1)
        ((dm 0).prod (dm 1)) (dm 1) := measurePreserving_snd
    have hK : MemLp K 2 ((dm 0).prod (dm 1)) := hmode.comp_measurePreserving hproj
    have hweight : costly 1 K = singleMode i W ∘ Prod.snd := by
      funext p
      simp [costly, K, singleMode, hcost, W, mul_comm]
    have hcostK : MemLp (costly 1 K) 2 ((dm 0).prod (dm 1)) :=
      hweight.symm ▸ (hweighted.comp_measurePreserving hproj)
    obtain ⟨T, _, _, hT, _, _, hentry, _, _⟩ :=
      hnormal (by decide : 0 + 1 ≤ 2) K hcostK
    refine ⟨T, hT.trans_eq ?_, ?_⟩
    · simp only [hweight, Function.comp_apply]
      rw [integral_fun_snd (fun p : Modes 1 => ‖singleMode i W p‖ ^ 2),
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hnorm]
    · intro f g hf hg w hwg
      rw [hentry, hwg, normal_coherent S hK hf hg]
      congr 1
      simp only [K, Function.comp_apply, modeProd_zero, map_one, mul_one,
        Bool.false_eq_true, ite_false]
      simp only [modeProd, Fin.prod_univ_one]
      rw [integral_fun_snd (fun p : Modes 1 => singleMode i F p * g (p.1 0) (p.2 0)),
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      calc
        _ = ∫ p, singleMode i (fun k => F k * g k i) p ∂dm 1 := by
          apply integral_congr_ae
          exact ae_of_all _ fun p => by
            by_cases hp : p.2 0 = i <;> simp [singleMode, hp]
        _ = _ := integral_singleMode i (hF.integrable_mul (hg.1 i))
  · let K : Modes 1 × Modes 0 → ℂ := singleMode i F ∘ Prod.fst
    have hproj : MeasurePreserving (Prod.fst : Modes 1 × Modes 0 → Modes 1)
        ((dm 1).prod (dm 0)) (dm 1) := measurePreserving_fst
    have hK : MemLp K 2 ((dm 1).prod (dm 0)) := hmode.comp_measurePreserving hproj
    have hweight : costly 1 K = singleMode i W ∘ Prod.fst := by
      funext p
      simp [costly, K, singleMode, hcost, W, mul_comm]
    have hcostK : MemLp (costly 1 K) 2 ((dm 1).prod (dm 0)) :=
      hweight.symm ▸ (hweighted.comp_measurePreserving hproj)
    obtain ⟨T, _, _, hT, _, _, hentry, _, _⟩ :=
      hnormal (by decide : 1 + 0 ≤ 2) K hcostK
    refine ⟨T, hT.trans_eq ?_, ?_⟩
    · simp only [hweight, Function.comp_apply]
      rw [integral_fun_fst (fun p : Modes 1 => ‖singleMode i W p‖ ^ 2),
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hnorm]
    · intro f g hf hg w hwg
      rw [hentry, hwg, normal_coherent S hK hf hg]
      congr 1
      simp only [K, Function.comp_apply, modeProd_zero, mul_one, ite_true]
      simp only [modeProd, Fin.prod_univ_one]
      rw [integral_fun_fst (fun p : Modes 1 => singleMode i F p * conj (f (p.1 0) (p.2 0))),
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      calc
        _ = ∫ p, singleMode i (fun k => F k * conj (f k i)) p ∂dm 1 := by
          apply integral_congr_ae
          exact ae_of_all _ fun p => by
            by_cases hp : p.2 0 = i <;> simp [singleMode, hp]
        _ = _ := integral_singleMode i (hF.integrable_mul (hf.1 i).star)

end QG.Scalar.Fields
