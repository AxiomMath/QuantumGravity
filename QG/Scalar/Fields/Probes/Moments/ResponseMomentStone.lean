import QG.Scalar.Fields.Probes.Moments.ResponseIncomingShear
import QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut
import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Fields.Probes.Moments.ResponseCutStonePrice

/-! The literal cut Stone column at half energy and one clipped moment. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel QG.Boson QG.Boson.Removal Recognition QG.Spectral
open private half_kernel_bounded half_kernel_zero_pair halfOrder
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy

open private response_moment_graph_spectral from QG.Scalar.Fields.Probes.Moments.ResponseMomentGraphCut

variable {H : Hilbert} {c : Constants}

private theorem response_linear_incoming_symbol (S : Sectors H) :
    ∃ C > (0 : ℝ), ∀ {f : Amp}, Amplitude f → Amplitude (weightAmp (labelWeight 0) f) →
      ∃ T : Op H, ‖T‖ ≤ C * normAmp (weightAmp (labelWeight 0) f) ∧
        ∀ (u v : realFrameSpace) (z : H.E),
          inversePower (S.fock c.hbar).energy halfOrder z = S.expVec (configuration v) →
          ⟪S.expVec (configuration u), T z⟫_ℂ =
            (-Complex.I * (pairAmp (configuration u) f - pairAmp f (configuration v))) *
              Complex.exp (pairAmp (configuration u) (configuration v)) := by
  let D : ℝ := (1 + c.hbar)^0 / min 1 (Real.sqrt c.hbar)
  have hD : 0 < D := by dsimp [D]; positivity [c.quantum]
  obtain ⟨B, hB, hlin⟩ := linear_symbols 0
  let C : ℝ := 2 * (9 * D) * Real.sqrt B
  refine ⟨C, by dsimp [C]; positivity, fun {f} hf hw => ?_⟩
  obtain ⟨K₁, K₂, ⟨h₁, hc₁, hn₁⟩, ⟨h₂, hc₂, hn₂⟩, hSymbol⟩ := hlin f hf hw
  obtain ⟨T₁, hT₁, hP₁⟩ := half_kernel_bounded S c.quantum
    (rfl : 1 + 0 = 1) 0 le_rfl (by norm_num : (0 : ℝ) ≤ (0 : ℕ)) hc₁
  obtain ⟨T₂, hT₂, hP₂⟩ := half_kernel_bounded S c.quantum
    (rfl : 0 + 1 = 1) 0 le_rfl (by norm_num : (0 : ℝ) ≤ (0 : ℕ)) hc₂
  let T : Op H := (-Complex.I) • T₁ + Complex.I • T₂
  have hroot {R : ℝ} (h : R ≤ B * normAmp (weightAmp (labelWeight 0) f)^2) :
      Real.sqrt R ≤ Real.sqrt B * normAmp (weightAmp (labelWeight 0) f) := by
    refine (Real.sqrt_le_sqrt h).trans_eq ?_
    rw [Real.sqrt_mul hB.le, Real.sqrt_sq (show 0 ≤ normAmp (weightAmp (labelWeight 0) f) from Real.sqrt_nonneg _)]
  refine ⟨T, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, norm_neg, Complex.norm_I, one_mul]
    have hn {R Z : ℝ} (h : Z ≤ 9 * D * Real.sqrt R)
        (hr : R ≤ B * normAmp (weightAmp (labelWeight 0) f)^2) :
        Z ≤ 9 * D * (Real.sqrt B * normAmp (weightAmp (labelWeight 0) f)) :=
      h.trans (mul_le_mul_of_nonneg_left (hroot hr) (by positivity))
    exact (add_le_add (hn hT₁ hn₁) (hn hT₂ hn₂)).trans_eq (by unfold C; ring)
  · intro u v z hz
    obtain ⟨hp, hq⟩ := hSymbol (configuration u) (configuration v) (config_valid u) (config_valid v)
    have hN₁ : normal S K₁ (S.expVec (configuration u)) (S.expVec (configuration v)) =
        pairAmp (configuration u) f * Complex.exp (pairAmp (configuration u) (configuration v)) :=
      (normal_coherent S h₁ (config_valid u) (config_valid v)).trans
        (congrArg (· * Complex.exp (pairAmp (configuration u) (configuration v))) hp)
    have hN₂ : normal S K₂ (S.expVec (configuration u)) (S.expVec (configuration v)) =
        pairAmp f (configuration v) * Complex.exp (pairAmp (configuration u) (configuration v)) :=
      (normal_coherent S h₂ (config_valid u) (config_valid v)).trans
        (congrArg (· * Complex.exp (pairAmp (configuration u) (configuration v))) hq)
    simp only [T, add_apply, smul_apply, inner_add_right, inner_smul_right,
      hP₁, hP₂, half_kernel_zero_pair, hz, hN₁, hN₂]
    ring

set_option maxHeartbeats 800000 in
/-- The maximal literal cut Stone graph is defined on the simultaneous
    half-energy and first clipped-moment domain. Its two summands have the
    corresponding separate input norms and coefficient weights. -/
theorem response_cut_stone_incoming_moment (S : Sectors H) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ (a : Shear c) (b : WhiteBasis) {f : Amp},
      Amplitude f → Amplitude (weightAmp (labelWeight 1) f) →
      Amplitude (weightAmp (labelWeight 0) f) → Amplitude (weightAmp responseContractedWeight f) →
      ∀ {v z y : H.E}, Graph ((S.fock c.hbar).energy.power (1 / 2)) v z →
        ResponseMomentGraph S 2 v y →
        ∃ d, Graph (generators a S b f).1.operator v d ∧
          ‖d‖ ≤ C₁ * normAmp (weightAmp (labelWeight 0) f) * ‖z‖ +
            C₂ * normAmp (weightAmp responseContractedWeight f) * ‖y‖ := by
  obtain ⟨C₁, hC₁, hLinear⟩ := response_linear_incoming_symbol (c := c) S
  obtain ⟨C₂, hC₂, hQuadratic⟩ := response_shear_incoming_symbol c
  refine ⟨C₁, hC₁, C₂, hC₂, fun a b {f} hf hf₁ hf₀ hfw => ?_⟩
  let E := (S.fock c.hbar).energy
  let G := graphInverse E 1
  let J := inversePower E halfOrder
  let X := (generators a S b f).1
  have hh : 0 ≤ halfOrder := by norm_num [halfOrder]
  have hE := S.energyScale c.quantum
  obtain ⟨T, hT, hL⟩ := hLinear hf hf₀
  obtain ⟨Q, hQ, hS⟩ := hQuadratic a S hf hfw
  obtain ⟨M, hM⟩ := response_moment_after_energy_inverse S c.quantum
  obtain ⟨r, hr, hwaves⟩ := hE.inverse
  obtain ⟨_, _, _, _, hReal⟩ := a.realizes_symbol S hr (graphInverse E)
    (graphInverse_self hE.nonnegative) hwaves 0
  have hCut := cut_graph a S b hf (generators_spec a S b hf).1
  obtain ⟨R, _, _, _, _, _, hR, _, _⟩ := extend_realization c.quantum hE.nonnegative
    (hE.core zero_le_one) (hReal f hf hf₁ hf₀) hCut
  have hComp (w : H.E) : J (J w) = G w := by
    have ha (x : H.E) : Graph (E.power halfOrder) (J x) x :=
      (inversePowerGraph hE.nonnegative hh _ _).mpr rfl
    have hb := (powerAdd hE.nonnegative halfOrder hh (J (J w)) w).mpr ⟨J w, ha (J w), ha w⟩
    rw [show halfOrder + halfOrder = ((1 : ℕ) : ℝ) by norm_num [halfOrder]] at hb
    exact (graphInverse_iff hE.nonnegative 1 _ _).mp hb
  have hOp : T.comp J + Q.comp M = R := by
    apply coherent_ext c.quantum hE.nonnegative (hE.core zero_le_one)
    intro u v w h
    obtain ⟨d, hd, hPair⟩ := hCut v
    have hGraph := hR w
    change Graph X.operator (G w) (R w) at hGraph
    rw [show G w = S.expVec (configuration v) from h] at hGraph
    have hEq := graphUnique hGraph hd
    have hOrd := hL u v (J w) ((hComp w).trans h)
    have hm := hM w
    rw [show G w = S.expVec (configuration v) from h] at hm
    simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right, hOrd,
      hS u v (M w) hm, hEq, hPair, Shear.symbol, add_mul]
  have hFirst {v z y w' : H.E} (hv : Graph (E.power 1) v w')
      (hz : Graph (E.power halfOrder) v z) (hy : ResponseMomentGraph S 2 v y) :
      Graph X.operator v (T z + Q y) := by
    have hv' : v = G w' := (graphInverse_iff hE.nonnegative 1 _ _).mp (by exact_mod_cast hv)
    have hz' : z = J w' := by
      apply graphUnique hz
      exact (inversePowerGraph hE.nonnegative hh _ _).mpr ((hComp w').trans hv'.symm)
    have hy' : y = M w' := by
      apply graphUnique ((response_moment_graph_spectral S 2 _ _).mp hy)
      rw [hv']
      exact (response_moment_graph_spectral S 2 _ _).mp (hM w')
    rw [hz', hy', hv']
    have hval := DFunLike.congr_fun hOp w'
    change T (J w') + Q (M w') = R w' at hval
    rw [hval]
    exact hR w'
  intro v z y hz hy
  refine ⟨T z + Q y, ?_, (norm_add_le _ _).trans ?_⟩
  · let P (n : ℕ) := E.P (band (powerSymbol 1) n)
    have hP (u : H.E) : Tendsto (fun n => P n u) atTop (𝓝 u) := bandLimit E (powerMeas 1) u
    have hOut : Tendsto (fun n => T (P n z) + Q (P n y)) atTop (𝓝 (T z + Q y)) :=
      (((T.continuous.tendsto _).comp (hP z)).add ((Q.continuous.tendsto _).comp (hP y)))
    apply graphLimit (multClosed X freqMeas) (hP v) hOut
    exact Eventually.of_forall fun n => hFirst
      (cutGraph E (powerMeas 1) v n) (projectionGraph (bandMeas (powerMeas 1) n) (powerMeas halfOrder) hz)
      (response_moment_energy_projection S (bandMeas (powerMeas 1) n) hy)
  · exact add_le_add ((T.le_opNorm z).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg z)))
      ((Q.le_opNorm y).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg y)))

/-- The same maximal graph on the physical column, measured after the
    installed inverse cut identification. -/
theorem response_physical_stone_incoming_moment {x : Realized c} (w : Field x)
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {f : Amp},
      Amplitude f → Amplitude (weightAmp (labelWeight 1) f) →
      Amplitude (weightAmp (labelWeight 0) f) → Amplitude (weightAmp responseContractedWeight f) →
      ∀ {v z y : x.H.E}, Graph ((S.fock c.hbar).energy.power (1 / 2)) (x.J.symm v) z →
        ResponseMomentGraph S 2 (x.J.symm v) y →
        ∃ d, Graph (w.Φ f).operator v d ∧
          ‖d‖ ≤ C₁ * normAmp (weightAmp (labelWeight 0) f) * ‖z‖ +
            C₂ * normAmp (weightAmp responseContractedWeight f) * ‖y‖ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hCut⟩ := response_cut_stone_incoming_moment (c := c) S
  refine ⟨C₁, hC₁, C₂, hC₂, fun {f} hf hf₁ hf₀ hfw {v z y} hz hy => ?_⟩
  obtain ⟨d, hd, hNorm⟩ := hCut a b hf hf₁ hf₀ hfw hz hy
  refine ⟨x.J d, ?_, by simpa only [x.J.norm_map] using hNorm⟩
  change Graph ((w.Φ f).mult freq) v (x.J d)
  simpa only [x.J.apply_symm_apply] using (field_graph x a S b hx w hf freqMeas _ _).mp hd

end QG.Scalar.Fields
