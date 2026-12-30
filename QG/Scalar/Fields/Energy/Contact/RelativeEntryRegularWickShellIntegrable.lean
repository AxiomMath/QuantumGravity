import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellMeasure

/-! Joint integrability of the Cartesian contact kernel, including spectators. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

open private count_raw_memLp from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private wickShellPairChart wickShellPairChart_preserving wickShellFibreChart wickShellFibreChart_preserving
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellMeasure

set_option maxHeartbeats 700000 in
private theorem wickShell_fibreIntegrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {K U : X × Y → ℂ} {V : X → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hK : AEStronglyMeasurable K (μ.prod ν)) (hU : MemLp U 2 (μ.prod ν)) (hV : MemLp V 2 μ)
    (hRow : ∀ᵐ x ∂μ, MemLp (fun y => K (x,y)) 2 ν ∧ (∫ y, ‖K (x,y)‖ ^ 2 ∂ν) ≤ C^2) :
    Integrable (fun p : X × Y => conj (K p * U p) * V p.1) (μ.prod ν) := by
  let N (p : X × Y) := ‖K p‖ * ‖U p‖
  have hN := regularPairFibre_contract
    (K := fun p : X × Y => (‖K p‖ : ℂ)) (u := fun p : X × Y => (‖U p‖ : ℂ))
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hK.norm) (Complex.ofRealCLM.comp_memLp' hU.norm) hC
    (hRow.mono fun _ hk => ⟨Complex.ofRealCLM.comp_memLp' hk.1.norm,
      by simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hk.2⟩)
  have hNI : MemLp (fun p : X => ∫ z, N (p,z) ∂ν) 2 μ := by
    refine hN.1.norm.ae_eq (ae_of_all _ fun p => ?_)
    simp only [N, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hUrows : ∀ᵐ p ∂μ, MemLp (fun z => U (p,z)) 2 ν := by
    filter_upwards [hU.aestronglyMeasurable.prodMk_left,
      (hU.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with p hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  have hW : Integrable (fun p : X × Y => ‖V p.1‖ * N p) (μ.prod ν) := by
    refine (integrable_prod_iff (hV.norm.aestronglyMeasurable.comp_fst.mul
      (hK.norm.mul hU.aestronglyMeasurable.norm))).mpr ⟨?_, ?_⟩
    · filter_upwards [hUrows, hRow] with p hp hk
      change Integrable (fun y : Y => ‖V p‖ * (‖K (p,y)‖ * ‖U (p,y)‖)) ν
      exact (hk.1.norm.integrable_mul hp.norm).const_mul ‖V p‖
    · refine (hV.norm.integrable_mul hNI).congr (ae_of_all _ fun p => ?_)
      change ‖V p‖ * (∫ z : Y, N (p,z) ∂ν) = ∫ z : Y, ‖‖V p‖ * N (p,z)‖ ∂ν
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      exact (Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).symm
  refine hW.mono' ((hK.mul hU.aestronglyMeasurable).star.mul hV.aestronglyMeasurable.comp_fst) ?_
  exact ae_of_all _ fun p => by simp [N, mul_comm]

set_option maxHeartbeats 700000 in
/-- Square-integrable incoming profiles and the uniform fibre bound on the
left probes give joint integrability in the total momentum, the pair
fibre and every spectator. -/
theorem relativeEntry_wickShellKernel_integrable {H : Hilbert} (S : Sectors H) (m : ℕ)
    {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h)
    (hfMeas : ∀ a, Measurable fun q => f q a) (hgMeas : ∀ a, Measurable fun q => g q a)
    {M : ℝ} (hF : ∀ q a, ‖f q a‖ ≤ M) (hH : ∀ q a, ‖h q a‖ ≤ M) (u v : H.E) :
    Integrable (relativeEntry_wickShellKernel f g h (S.wave (2+m) u) (S.wave (1+m) v))
      (relativeEntry_wickShellMeasure m) := by
  let X := Modes m × Space3
  let Y := RegularPairFibre
  let μ : Measure X := (dm m).prod volume
  let ν : Measure Y := regularPairFibreMeasure
  let K (p : X × Y) := regularPairProbe f g (regularPairChart (p.1.2,p.2))
  let U (p : X × Y) := raw (S.wave (2+m) u) (regularPairChart (p.1.2,p.2)) p.1.1
  let V := relativeEntry_wickSingleProfile h (S.wave (1+m) v)
  let C := M * Real.sqrt (∑ p : Spins 2, ∫ q, ‖g q (p 1)‖ ^ 2)
  have hC : 0 ≤ C := mul_nonneg ((norm_nonneg (f 0 sc)).trans (hF 0 sc)) (Real.sqrt_nonneg _)
  have hRaw := count_raw_memLp (d := 2) (n := m) (S.valid (2+m) u)
  have hFibre := (wickShellFibreChart_preserving m).symm (wickShellFibreChart m)
  have hChart := (wickShellPairChart_preserving m).comp hFibre
  have hMapped := hRaw.comp_measurePreserving hChart
  have hU : MemLp U 2 (μ.prod ν) := hMapped
  have hV : MemLp V 2 μ :=
    (relativeEntry_wickSingleProfile_spec S m hh (fun a => ae_of_all _ fun q => hH q a) v).2.1
  have hK : AEStronglyMeasurable K (μ.prod ν) := by
    have h := (regularPairProbe_memLp f g hfMeas hgMeas hf.1 hg.1).aestronglyMeasurable
    exact h.comp_quasiMeasurePreserving ((regularPairChart_preserving.quasiMeasurePreserving.comp
      Measure.quasiMeasurePreserving_snd).comp hFibre.quasiMeasurePreserving)
  have hRow := ae_of_all μ fun p => regularPairProbe_fibreSq f g hfMeas hgMeas hg.1 hF p.2
  have hG := wickShell_fibreIntegrable hC hK hU hV hRow
  exact (wickShellFibreChart_preserving m).integrable_comp_of_integrable hG

end QG.Scalar.Fields
