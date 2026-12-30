import QG.Scalar.Fields.Returns.Sharp.SharpReturnNormalizedGraphFailure

/-! Fixed dilations preserve the free power domains in both directions.
The outgoing comparison additionally transports the actual energy resolution. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

private theorem scaling_inverse_power_iff (c : Constants) (S : Sectors H)
    {L : ℝ} (hL : 0 < L) (p : ℝ) (v w : H.E) :
    Graph ((S.fock c.hbar).energy.power p) ((S.scaling L).symm v) ((S.scaling L).symm w) ↔
      Graph ((S.fock c.hbar).charge.mult fun a => powerSymbol p (L * a.1)) v w := by
  let q : Four → ℝ := fun a => L * a.1
  have hq : Measurable q := by dsimp [q]; fun_prop
  let A := (S.fock c.hbar).charge
  let B := (marginal A hq).spectral
  let C := (marginal A measurable_fst).spectral
  have hLaw (u : H.E) : C.law ((S.scaling L).symm u) = B.law u := by
    change (A.law ((S.scaling L).symm u)).map Prod.fst = (A.law u).map q
    rw [← scaled_charge_law c S hL, Measure.map_map measurable_fst (by fun_prop)]
    rfl
  exact (charge_power (S.fock c.hbar) p _ _).trans
    ((marginalGraph A measurable_fst (powerMeas p) _ _).symm.trans
      ((transferGraph hLaw (powerMeas p) v w).symm.trans
        (marginalGraph A hq (powerMeas p) _ _)))

private theorem scaled_power_le {L e p : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e) (hp : 0 ≤ p) :
    (1 + L * e) ^ p ≤ (max 1 L) ^ p * (1 + e) ^ p := by
  rw [← Real.mul_rpow (zero_le_one.trans (le_max_left _ _)) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hp
  calc
    1 + L * e ≤ max 1 L + max 1 L * e :=
      add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
    _ = max 1 L * (1 + e) := by ring

private theorem charge_energy_nonnegative (c : Constants) (S : Sectors H) (v : H.E) :
    ∀ᵐ a ∂(S.fock c.hbar).charge.law v, 0 ≤ a.1 := by
  let A := (S.fock c.hbar).charge
  have hc : ∀ᵐ a ∂A.law v, a ∈ cone := by
    rw [ae_iff]
    exact (lawZero _ measurableCone.compl v).mpr (by rw [charge_future _ c.quantum.le, zero_apply])
  exact hc.mono fun a ha => norm_nonneg a.2 |>.trans ha

theorem sharpReturn_inverseScaling_power (c : Constants) (S : Sectors H)
    {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p) {v w : H.E}
    (hw : Graph ((S.fock c.hbar).energy.power p) v w) :
    (S.fock c.hbar).energy.graphBound p ((S.scaling L).symm v) ((max 1 L)^p * ‖w‖) := by
  have hm : Measurable (fun a : Four => powerSymbol p (L * a.1)) :=
    (powerMeas _).comp (by fun_prop)
  obtain ⟨y,hy,hn⟩ := graphOfDomination hm ((powerMeas _).comp measurable_fst)
    ((charge_power (S.fock c.hbar) p v w).mp hw)
    (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    ((charge_energy_nonnegative c S v).mono fun a ha => by
      simp only [Function.comp_apply, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1 + L * a.1 by positivity) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1 + a.1 by positivity) _)]
      exact scaled_power_le hL.le ha hp)
  exact ⟨(S.scaling L).symm y, (scaling_inverse_power_iff c S hL p _ _).mpr hy,
    by simpa only [LinearIsometryEquiv.norm_map] using hn⟩

theorem sharpReturn_scaling_power (c : Constants) (S : Sectors H)
    {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p) {v w : H.E}
    (hw : Graph ((S.fock c.hbar).energy.power p) v w) :
    (S.fock c.hbar).energy.graphBound p (S.scaling L v) ((max 1 L⁻¹)^p * ‖w‖) := by
  let U := S.scaling L
  have hScaled := (scaling_inverse_power_iff c S hL p (U v) (U w)).mp (by simpa [U] using hw)
  have hm : Measurable (fun a : Four => powerSymbol p (L * a.1)) :=
    (powerMeas _).comp (by fun_prop)
  obtain ⟨y,hy,hn⟩ := graphOfDomination ((powerMeas _).comp measurable_fst) hm hScaled
    (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    ((charge_energy_nonnegative c S (U v)).mono fun a ha => by
      simp only [Function.comp_apply, powerSymbol, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1 + L * a.1 by positivity) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (show 0 ≤ 1 + a.1 by positivity) _)]
      have h := scaled_power_le (inv_nonneg.mpr hL.le) (mul_nonneg hL.le ha) hp
      rwa [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at h)
  exact ⟨y, (charge_power (S.fock c.hbar) p _ _).mpr hy,
    by simpa only [U, LinearIsometryEquiv.norm_map] using hn⟩

variable {c : Constants} {x : Realized c}

theorem sharpReturn_energy_transport (x : Realized c) :
    Transported x.D.energy x.F.energy x.energyMap := by
  intro X hX u
  rw [x.C.energy X hX, x.F.totalEnergy X hX]
  exact x.Q.charges _ (measurable_fst hX) u

theorem sharpReturn_trueEnergy_nonnegative (x : Realized c) : x.D.energy.nonnegative := by
  apply ContinuousLinearMap.ext
  intro v
  apply x.energyMap.injective
  rw [sharpReturn_energy_transport x _ measurableSet_Iio]
  have hF := (freeOrbit x.F c.quantum).positive
  rw [hF, zero_apply, zero_apply, map_zero]

theorem sharpReturn_outgoing_of_energyMap (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hMap : SmallGraphLoss x.F.energy x.energyMap) : SharpOutgoingComparison x := by
  intro n p hp ε hε
  obtain ⟨C,hC,hCompare⟩ := hMap p hp ε hε
  let L := sharpScale n
  have hL : 0 < L := by dsimp [L,sharpScale]; positivity
  let K := (max 1 L⁻¹)^(p+ε)
  have hK : 0 ≤ K := Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  refine ⟨C*K,mul_nonneg hC hK,fun v w hw => ?_⟩
  have hScale : x.F.energy.graphBound (p+ε) (x.F.scaling L v) (K*‖w‖) := by
    rw [hF] at hw ⊢
    exact sharpReturn_scaling_power c S hL (add_nonneg hp hε.le) hw
  obtain ⟨y,hy,hny⟩ := hScale
  obtain ⟨z,hz,hnz⟩ := hCompare _ _ hy
  refine ⟨x.energyMap.symm z, ?_, ?_⟩
  · apply (transportPower (sharpReturn_energy_transport x) p _ _).mpr
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hz
  · rw [LinearIsometryEquiv.norm_map,mul_assoc]
    exact hnz.trans (mul_le_mul_of_nonneg_left hny hC)

end QG.Scalar.Fields
