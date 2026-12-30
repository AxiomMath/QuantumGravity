import QG.Scalar.Fields.Transfers.MovingAdditiveGraph
import QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Fields.Probes.Moments.ResponseLiteralStone

/-! Transport of the first shifted clipped moment through the ordinary
displacement factor of the literal fixed response probe. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Boson Recognition QG.Spectral
open private response_moment_graph_spectral
  responseMomentMultiplier_measurable from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy

variable {H : Hilbert} {c : Constants}

private theorem response_moment_two_operator (S : Sectors H) (v y : H.E) :
    ResponseMomentGraph S 2 v y ↔ Graph ((responseMomentObservable.spectral S).mult freq) v (y - v) := by
  have hWeight {n : ℕ} (k : Shell n) :
      (responseMomentSector 2 k : ℂ) = 1 + freq (responseMomentObservable.value n k) := by
    change ((Real.sqrt ((1 + responseMomentObservable.value n k) ^ 2) : ℝ) : ℂ) =
      1 + (responseMomentObservable.value n k : ℂ)
    have hn : 0 ≤ responseMomentObservable.value n k := by
      change 0 ≤ ∑ i : Fin n, responseRemovalLeg (k i)
      exact Finset.sum_nonneg fun _ _ => responseRemovalLeg_nonneg _
    rw [Real.sqrt_sq (by positivity), Complex.ofReal_add, Complex.ofReal_one]
  rw [responseMomentObservable.spectral_graph S freqMeas v (y - v)]
  have hAdd (n : ℕ) : S.wave n y =ᵐ[volume] S.wave n (y - v) + S.wave n v := by
    simpa only [sub_add_cancel] using S.wave_add n (y - v) v
  constructor
  · intro hy n
    filter_upwards [hy n, hAdd n] with k hk hs
    rw [Pi.add_apply, hk, hWeight, add_smul, one_smul] at hs
    exact add_right_cancel (hs.symm.trans (add_comm _ _))
  · intro hy n
    filter_upwards [hy n, hAdd n] with k hk hs
    rw [hs, Pi.add_apply, hk, hWeight, add_smul, one_smul, add_comm]

private theorem response_moment_two_displacement_on_first (S : Sectors H)
    {f : Amp} (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight 1) f))
    (hfq : Amplitude (weightAmp responseRemovalLeg f))
    (hfq₁ : Amplitude (weightAmp responseRemovalLeg (weightAmp (labelWeight 1) f)))
    {X : Spectrum H} (hX : Stone X (fun t => S.displacement
      (t • (Complex.I • weightAmp responseRemovalLeg f))))
    {v w y l : H.E} (hw : Graph ((S.fock c.hbar).energy.power 1) v w)
    (hy : ResponseMomentGraph S 2 v y) (hl : Graph X.operator v l) :
    ResponseMomentGraph S 2 (S.displacement f v)
      (S.displacement f (y + l + (pairAmp f (weightAmp responseRemovalLeg f)).re • v)) := by
  have hd := sharpAdditiveObservable_graph_displacement c.quantum S
    responseRemovalLeg_measurable hf hf₁ hfq hfq₁ hX hw ((response_moment_two_operator S v y).mp hy) hl
  apply (response_moment_two_operator S _ _).mpr
  rw [← map_sub]
  convert hd using 2 <;> abel

private theorem response_clipped_weight_valid {f : Amp} (hf : Amplitude f) :
    Amplitude (weightAmp responseRemovalLeg f) := by
  let B : ℝ := (2 : ℝ) ^ (23 / 15 : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq (k : Space3) : responseRemovalLeg k ≤ B := by
    unfold responseRemovalLeg
    split
    · exact Real.rpow_le_rpow (norm_nonneg _) ‹‖k‖ ≤ 2› (by norm_num)
    · exact hB
  have hRef := amplitude_smul (B : ℂ) hf
  refine ⟨fun i => (hRef.1 i).mono ?_ ?_, ?_⟩
  · exact responseRemovalLeg_measurable.complex_ofReal.aestronglyMeasurable.smul
      (hf.1 i).aestronglyMeasurable
  · exact ae_of_all _ fun k => by
      change ‖(responseRemovalLeg k : ℂ) • f k i‖ ≤ ‖(B : ℂ) • f k i‖
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (responseRemovalLeg_nonneg k), Real.norm_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right (hq k) (norm_nonneg _)
  · exact hf.2.mono fun k hk => screen_smul _ hk

/-- The ordinary displacement preserves the maximal clipped-moment graph
with a correction bounded by the entering half-energy graph. -/
theorem response_moment_displacement (S : Sectors H)
    {f : Amp} (hf : Amplitude f) (hf₁ : Amplitude (weightAmp (labelWeight 1) f))
    (hf₀ : Amplitude (weightAmp (labelWeight 0) f)) :
    ∃ B ≥ (0 : ℝ), ∀ {v z y : H.E},
      Graph ((S.fock c.hbar).energy.power (1 / 2)) v z → ResponseMomentGraph S 2 v y →
      ∃ q, ResponseMomentGraph S 2 (S.displacement f v) q ∧ ‖q‖ ≤ ‖y‖ + B * ‖z‖ := by
  let E := (S.fock c.hbar).energy
  let J := inversePower E halfOrder
  let g := Complex.I • weightAmp responseRemovalLeg f
  let a := (pairAmp f (weightAmp responseRemovalLeg f)).re
  have hfq := response_clipped_weight_valid hf
  have hfq₁ := response_clipped_weight_valid hf₁
  have hg : Amplitude g := amplitude_smul _ hfq
  have hgw : Amplitude (weightAmp (labelWeight 0) g) := by
    have he : weightAmp (labelWeight 0) g =
        Complex.I • weightAmp responseRemovalLeg (weightAmp (labelWeight 0) f) := by
      funext k i
      simp only [g, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact amplitude_smul _ (response_clipped_weight_valid hf₀)
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  obtain ⟨C, hC, hLinear⟩ := response_ordinary_half_energy_lift (c := c) S 0
  let D := C * normAmp (weightAmp (labelWeight 0) g)
  have hD : 0 ≤ D := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hE := (S.energyScale c.quantum).nonnegative
  have hp : 0 ≤ halfOrder := by norm_num [halfOrder]
  have hex (w : H.E) : ∃ l, Graph X.operator (J w) l ∧ ‖l‖ ≤ D * ‖w‖ := by
    have hw : Graph (E.power halfOrder) (J w) w := (inversePowerGraph hE hp _ _).mpr rfl
    obtain ⟨l, hl, b, hb, hbn⟩ := hLinear 0 le_rfl (by norm_num) hg hgw hX
      (by simpa only [zero_add] using hw)
    rw [← (powerZero E _ _).mp hb] at hbn
    exact ⟨l, hl, hbn⟩
  choose l hl hln using hex
  let T₀ : H.E →ₗ[ℂ] H.E :=
    { toFun := l
      map_add' := fun u v => by
        apply graphUnique (hl (u + v))
        rw [map_add]
        exact graphMem.mpr (X.operator.graph.add_mem (graphMem.mp (hl u)) (graphMem.mp (hl v)))
      map_smul' := fun t u => by
        apply graphUnique (hl (t • u))
        rw [map_smul]
        exact graphMem.mpr (X.operator.graph.smul_mem t (graphMem.mp (hl u))) }
  let T := T₀.mkContinuous D hln
  have hT {u w : H.E} (hw : Graph (E.power halfOrder) u w) : Graph X.operator u (T w) := by
    exact ((inversePowerGraph hE hp _ _).mp hw).symm ▸ hl w
  refine ⟨D + |a|, add_nonneg hD (abs_nonneg _), ?_⟩
  intro v z y hz hy
  let U := S.displacement f
  refine ⟨U (y + T z + a • v), ?_, ?_⟩
  · let P (n : ℕ) := E.P (band (powerSymbol 1) n)
    have hP (u : H.E) : Tendsto (fun n => P n u) atTop (𝓝 u) := bandLimit E (powerMeas 1) u
    have hOut : Tendsto (fun n => U (P n y + T (P n z) + a • P n v))
        atTop (𝓝 (U (y + T z + a • v))) :=
      (U.continuous.tendsto _).comp (((hP y).add ((T.continuous.tendsto _).comp (hP z))).add
        ((hP v).const_smul a))
    apply (response_moment_graph_spectral S 2 _ _).mpr
    apply graphLimit (multClosed _ (responseMomentMultiplier_measurable 2))
      ((U.continuous.tendsto _).comp (hP v)) hOut
    exact Eventually.of_forall fun n => (response_moment_graph_spectral S 2 _ _).mp
      (response_moment_two_displacement_on_first S (c := c) hf hf₁ hfq hfq₁ hX
        (cutGraph E (powerMeas 1) v n)
        (response_moment_energy_projection S (bandMeas (powerMeas 1) n) hy)
        (hT (projectionGraph (bandMeas (powerMeas 1) n) (powerMeas halfOrder) hz)))
  · rw [U.norm_map]
    calc
      _ ≤ ‖y‖ + ‖T z‖ + ‖a • v‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖y‖ + D * ‖z‖ + |a| * ‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (add_le_add le_rfl (hln z))
          (mul_le_mul_of_nonneg_left (powerExpansive hE hp hz) (abs_nonneg _))
      _ = _ := by ring

/-- The ordinary factor of the actual fixed probe has a uniform
clipped-moment price for every vector entering that factor. -/
theorem response_literal_probe_displacement_moment (S : Sectors H)
    (b : Label) {L : ℝ} (hL : 0 < L) :
    let f := responseProbe L (amplitude c.hbar b)
    ∃ B ≥ (0 : ℝ), ∀ {v z y : H.E},
      Graph ((S.fock c.hbar).energy.power (1 / 2)) v z → ResponseMomentGraph S 2 v y →
      ∃ q, ResponseMomentGraph S 2 (S.displacement f v) q ∧ ‖q‖ ≤ ‖y‖ + B * ‖z‖ := by
  exact response_moment_displacement S
    (response_scaled_label_weight (c := c) b hL L⁻¹ 0).1
    (response_scaled_label_weight (c := c) b hL L⁻¹ 1).2.1
    (response_scaled_label_weight (c := c) b hL L⁻¹ 0).2.1

end QG.Scalar.Fields
