import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGapBound
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealGapFlightPhase
import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlanePolar
import QG.Scalar.Scattering.Trees.Expansion.FastTreeGap

/-! The ordered gap flight on the entire splitting plane. Its price is
uniform through collinearity and proportional to the signed duration
in absolute value. -/

noncomputable section
open MeasureTheory Filter Set
open scoped ComplexConjugate Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open private planeTriple_ne_zero_ae rareSplitGap_continuous from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private fastTreeGap_vertex_aemeasurable from QG.Scalar.Scattering.Trees.Expansion.FastTreeGap

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private def pulseGapLeg (b : Spins 2 × Component) (i : Fin 3) (p : Space3 × Space3) (f : Amp) : ℂ :=
  ![conj (f p.1 (b.1 0)), conj (f p.2 (b.1 1)), f (p.1 + p.2) b.2] i

theorem pulsePlaneExpansion_gap (c : Constants) : PulsePlaneExpansion (pulseGapVertex c) := by
  let K (b : Spins 2 × Component) (p : Space3 × Space3) :=
    relativeEntry_wickShell_physicalVertex c (b.1 0) (b.1 1) b.2 (wickVertexPlane p)
  obtain ⟨C,hC,h⟩ := pulseGapVertex_bound c
  refine ⟨Spins 2 × Component,inferInstance,C,K,pulseGapLeg,hC,?_⟩
  filter_upwards [planeTriple_ne_zero_ae] with p hp
  refine ⟨fun u => ?_,fun _ => h _ _ _ p hp,fun b i u v => ?_,fun b i u => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [pulseGapVertex,K,pulseGapLeg,Fin.prod_univ_three,Matrix.cons_val_zero,
      Matrix.cons_val_one,map_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    simp
    ring
  · fin_cases i <;> simp [pulseGapLeg]
  · fin_cases i
    · simpa only [pulseGapLeg,planeTriple,Fin.zero_eta,Matrix.cons_val_zero,Complex.norm_conj] using
        (norm_le_pi_norm (u p.1) (b.1 0)).trans (le_add_of_nonneg_right (norm_nonneg (u (-p.1))))
    · simpa [pulseGapLeg,planeTriple] using
        (norm_le_pi_norm (u p.2) (b.1 1)).trans (le_add_of_nonneg_right (norm_nonneg (u (-p.2))))
    · change ‖u (p.1+p.2) b.2‖ ≤ ‖u (-p.1-p.2)‖ + ‖u (-(-p.1-p.2))‖
      rw [show -(-p.1-p.2) = p.1+p.2 by abel]
      exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left (norm_nonneg _))

private def pulseGapPhase (s : ℝ) (p : Space3 × Space3) : ℂ :=
  Complex.exp ((s:ℂ) * (Complex.I * rareSplitGap p))

private theorem pulseGapPhase_unit (s : ℝ) (p : Space3 × Space3) :
    ‖pulseGapPhase s p‖ = 1 := by
  simp [pulseGapPhase,Complex.norm_exp,Complex.mul_re]

theorem pulsePlaneExpansion_gapFlight (c : Constants) (T : ℝ) :
    PulsePlaneExpansion (pulseGapFlight c T) := by
  let A (p : Space3 × Space3) := ∫ s in (0:ℝ)..T, pulseGapPhase s p
  have hb (p : Space3 × Space3) : ‖A p‖ ≤ |T| := by
    simpa only [sub_zero,one_mul,A] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
        (f := fun s => pulseGapPhase s p) fun s _ => (pulseGapPhase_unit s p).le)
  have hA (p : Space3 × Space3) (f : Amp) :
      pulseGapFlight c T f p = A p * pulseGapVertex c f p := by
    simp only [pulseGapFlight,pulseGapVertex_freeFlight,A,pulseGapPhase,intervalIntegral.integral_mul_const]
  obtain ⟨ι,fin,C,K,F,hC,h⟩ := pulsePlaneExpansion_gap c
  let _ := fin
  refine ⟨ι,fin,|T| * C, (fun b p => A p * K b p),F,by positivity,?_⟩
  filter_upwards [h] with p hp
  refine ⟨fun f => ?_,fun b => ?_,hp.2.2⟩
  · rw [hA,hp.1,Finset.mul_sum]
    simp only [mul_assoc]
  · rw [norm_mul,mul_assoc,div_eq_mul_inv,mul_assoc]
    simpa only [div_eq_mul_inv,mul_assoc] using
      mul_le_mul (hb p) (hp.2.1 b) (norm_nonneg _) (abs_nonneg _)

theorem pulseGapVertex_integrable (c : Constants) {f : Amp} (hf : Annular f) :
    Integrable (pulseGapVertex c f) := by
  refine pulsePlaneExpansion_integrable (pulsePlaneExpansion_gap c) hf ?_
  have hm (i : Component) : Measurable (fun k => f k i) := (hf.2.1 i 0).continuous.measurable
  apply AEMeasurable.aestronglyMeasurable
  refine Finset.aemeasurable_fun_sum _ fun b _ => ?_
  have hA : Measurable (fun p : Space3 × Space3 => conj (f p.1 (b 0) * f p.2 (b 1))) :=
    Complex.continuous_conj.measurable.comp
      (((hm (b 0)).comp measurable_fst).mul ((hm (b 1)).comp measurable_snd))
  exact hA.aemeasurable.mul (Finset.aemeasurable_fun_sum _ fun j _ =>
    (fastTreeGap_vertex_aemeasurable c _ _ _).mul
      (((hm j).comp (measurable_fst.add measurable_snd)).aemeasurable))

/-- Moving the time integral past the ordered projection, including
negative signed flights. -/
theorem pulseGapFlight_integral (c : Constants) {f : Amp} (hf : Annular f) (T : ℝ) :
    Integrable (pulseGapFlight c T f) ∧
      IntervalIntegrable (fun s => ∫ p, pulseGapVertex c (freeFlight s f) p) volume 0 T ∧
      (∫ s in (0:ℝ)..T, ∫ p, pulseGapVertex c (freeFlight s f) p) =
        ∫ p, pulseGapFlight c T f p := by
  let G (s : ℝ) (p : Space3 × Space3) := pulseGapVertex c (freeFlight s f) p
  have hi := pulseGapVertex_integrable c hf
  have h (a b : ℝ) : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc a b)).prod volume) := by
    let μ := volume.restrict (Ioc a b)
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    have hm : Continuous (Function.uncurry pulseGapPhase) := by
      unfold Function.uncurry pulseGapPhase
      have hg := rareSplitGap_continuous
      fun_prop
    have h0 : Integrable (fun z : ℝ × Space3 × Space3 => pulseGapVertex c f z.2)
        (μ.prod volume) := hi.comp_snd μ
    have he : Function.uncurry G = fun z : ℝ × Space3 × Space3 =>
        pulseGapPhase z.1 z.2 * pulseGapVertex c f z.2 :=
      funext fun z => pulseGapVertex_freeFlight c z.1 f z.2
    rw [he]
    exact h0.bdd_mul hm.aestronglyMeasurable
      (ae_of_all _ fun z => (pulseGapPhase_unit z.1 z.2).le)
  have h₀ := h 0 T
  have h₁ := h T 0
  have hF : pulseGapFlight c T f = fun p =>
      (∫ s in Ioc 0 T, G s p) - (∫ s in Ioc T 0, G s p) := rfl
  rw [hF]
  exact ⟨h₀.integral_prod_right.sub h₁.integral_prod_right,
    ⟨h₀.integral_prod_left,h₁.integral_prod_left⟩, by
    change (∫ s in (0:ℝ)..T, ∫ p, G s p) =
      ∫ p, (∫ s in Ioc 0 T, Function.uncurry G (s,p)) -
        (∫ s in Ioc T 0, Function.uncurry G (s,p))
    rw [integral_sub h₀.integral_prod_right h₁.integral_prod_right]
    simp only [Function.uncurry]
    rw [← integral_integral_swap h₀,← integral_integral_swap h₁]
    rfl⟩

end QG.Scalar.Dynamics.Radiation
