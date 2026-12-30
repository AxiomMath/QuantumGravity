import QG.Scalar.Fields.Operators.InfraredGenerator

/-! Match ordinary-amplitude and energy coordinates by bounded multipliers. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow Boson

private def energyScale (c : Constants) (k : Space3) : ℝ := Real.sqrt (c.hbar * ‖k‖)

private theorem energyScale_nonneg (c : Constants) (k : Space3) :
    0 ≤ energyScale c k := Real.sqrt_nonneg _

private theorem energyScale_pos (c : Constants) {k : Space3} (hk : k ≠ 0) :
    0 < energyScale c k := Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hk))

private def phaseSymbol {s : Space3 → ℝ} (hm : Measurable s) (hb : ∀ k, ‖s k‖ ≤ 1) :
    Phase →L[ℝ] Phase :=
  let h : MemLp s ∞ volume := memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb)
  let M := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).holderL volume ∞ 2 2 (h.toLp s)
  ContinuousLinearMap.pi (fun i : Component => M ∘L ContinuousLinearMap.proj i)

private theorem phaseSymbol_ae {s : Space3 → ℝ} (hm : Measurable s) (hb : ∀ k, ‖s k‖ ≤ 1)
    (p : Phase) : (fun k i => phaseSymbol hm hb p i k) =ᵐ[volume] fun k i => s k • p i k := by
  let h : MemLp s ∞ volume := memLp_top_of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall hb)
  have he (i : Component) : ⇑(phaseSymbol hm hb p i) =ᵐ[volume] fun k => s k • p i k :=
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).coeFn_holder (h.toLp s) (p i)).trans
      (h.coeFn_toLp.mono fun k hk => by simp only [ContinuousLinearMap.lsmul_apply, hk])
  exact (ae_all_iff.mpr he).mono fun _ hk => funext hk

/-- The multiplier (s/(1+s)) on ordinary coordinates, with (s=sqrt{hbar|k|}). -/
def ordinaryEnergyBridge (c : Constants) : Phase →L[ℝ] Phase :=
  phaseSymbol (s := fun k => energyScale c k / (1 + energyScale c k))
    (by unfold energyScale; fun_prop) (fun k => by
      have hn := energyScale_nonneg c k
      have hp : 0 < 1 + energyScale c k := by linarith
      rw [Real.norm_of_nonneg (div_nonneg hn hp.le)]
      apply (div_le_one hp).mpr
      exact le_add_of_nonneg_left zero_le_one)

/-- The multiplier (1/(1+s)) on physical energy coordinates. -/
def regularEnergyBridge (c : Constants) : Phase →L[ℝ] Phase :=
  phaseSymbol (s := fun k => (1 + energyScale c k)⁻¹)
    (by unfold energyScale; fun_prop) (fun k => by
      have hp : 0 ≤ 1 + energyScale c k := by linarith [energyScale_nonneg c k]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hp)]
      exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (energyScale_nonneg c k)))

private theorem ordinary_bridge_ae (c : Constants) (p : Phase) :
    (fun k i => ordinaryEnergyBridge c p i k) =ᵐ[volume]
      fun k i => (energyScale c k / (1 + energyScale c k)) • p i k :=
  phaseSymbol_ae _ _ p

private theorem regular_bridge_ae (c : Constants) (p : Phase) :
    (fun k i => regularEnergyBridge c p i k) =ᵐ[volume]
      fun k i => (1 + energyScale c k)⁻¹ • p i k :=
  phaseSymbol_ae _ _ p

theorem ordinaryEnergyBridge_injective (c : Constants) : Function.Injective (ordinaryEnergyBridge c) := by
  intro p q hp
  funext i
  apply Lp.ext
  filter_upwards [ordinary_bridge_ae c p, ordinary_bridge_ae c q,
    Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hpk hqk hk
  have h := congrFun (hpk.symm.trans ((congrArg (fun r : Phase => fun i => r i k) hp).trans hqk)) i
  have hs := energyScale_pos c hk
  exact smul_right_injective ℂ (div_ne_zero hs.ne' (by positivity)) h

private theorem coordinates_zero_ae {y : Amp} (hy : Amplitude y) :
    (fun k i => coordinates 0 y i k) =ᵐ[volume] y := by
  have hw : xWeight 0 y = y := by
    funext k
    simp [xWeight, weightedAmp]
  have h (i : Component) : ⇑(coordinates 0 y i) =ᵐ[volume] fun k => y k i := by
    rw [coordinates, hw, dite_eq_left (hy.1 i)]
    exact (hy.1 i).coeFn_toLp
  exact (ae_all_iff.mpr h).mono fun _ hk => funext hk

/-- The two bounded multipliers agree on the ordinary and energy versions
of any one admissible amplitude. -/
theorem ordinaryEnergyBridge_eq {c : Constants} {y : Amp} (hy : Amplitude y)
    (hy' : Amplitude (toAmp c y)) :
    ordinaryEnergyBridge c (coordinates 0 (toAmp c y)) =
      regularEnergyBridge c (coordinates 0 y) := by
  funext i
  apply Lp.ext
  filter_upwards [ordinary_bridge_ae c (coordinates 0 (toAmp c y)), regular_bridge_ae c (coordinates 0 y),
    coordinates_zero_ae hy, coordinates_zero_ae hy', Measure.ae_ne (volume : Measure Space3) (0 : Space3)]
    with k ha hb hc hd hk
  rw [congrFun ha i, congrFun hb i, congrFun hc i, congrFun hd i]
  change (energyScale c k / (1 + energyScale c k)) • ((energyScale c k)⁻¹ • y k i) =
    (1 + energyScale c k)⁻¹ • y k i
  rw [smul_smul, div_eq_mul_inv, mul_comm (energyScale c k), mul_assoc,
    mul_inv_cancel₀ (energyScale_pos c hk).ne', mul_one]

/-- An ordinary coordinate candidate satisfying the bounded bridge
represents the actual ordinary amplitude, including its integrability. -/
theorem ordinaryEnergyBridge_realize {c : Constants} {y : Amp} (hy : Amplitude y) {p : Phase}
    (h : ordinaryEnergyBridge c p = regularEnergyBridge c (coordinates 0 y)) :
    Amplitude (toAmp c y) ∧ coordinates 0 (toAmp c y) = p := by
  have he : (fun k i => p i k) =ᵐ[volume] toAmp c y := by
    filter_upwards [ordinary_bridge_ae c p, regular_bridge_ae c (coordinates 0 y),
      coordinates_zero_ae hy, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k ha hb hc hk
    have hb' : (fun i => regularEnergyBridge c (coordinates 0 y) i k) = (1 + energyScale c k)⁻¹ • y k := by
      rw [hb]
      exact congrArg ((1 + energyScale c k)⁻¹ • ·) hc
    have hd := ha.symm.trans ((congrArg (fun r : Phase => fun i => r i k) h).trans hb')
    change (energyScale c k / (1 + energyScale c k)) • (fun i => p i k) =
      (1 + energyScale c k)⁻¹ • y k at hd
    have hscale := energyScale_pos c hk
    have hden : 1 + energyScale c k ≠ 0 := by positivity
    apply smul_right_injective Fibre (div_ne_zero hscale.ne' hden)
    change (energyScale c k / (1 + energyScale c k)) • (fun i => p i k) =
      (energyScale c k / (1 + energyScale c k)) • ((energyScale c k)⁻¹ • y k)
    rw [hd, smul_smul, div_eq_mul_inv, mul_comm (energyScale c k), mul_assoc,
      mul_inv_cancel₀ hscale.ne', mul_one]
  have ha : Amplitude (toAmp c y) := by
    refine ⟨fun i => (Lp.memLp (p i)).ae_eq (he.fun_comp fun v => v i), ?_⟩
    filter_upwards [hy.2] with k hk
    exact screen_smul (((energyScale c k)⁻¹ : ℝ) : ℂ) hk
  exact ⟨ha, funext fun i => Lp.ext (((coordinates_zero_ae ha).trans he.symm).fun_comp fun v => v i)⟩

end QG.Scalar.Fields
