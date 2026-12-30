import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration
import QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalCollision
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialTransfer

/-! Joint incident graphs on the original symmetric Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration
open private response_uniform_cuts_graph from QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison
open private joint_price_of_caps
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalCollision

variable {H : Hilbert} {c : Constants} {x : Realized c}

/-- The two marginal order-`m` graphs on the same vector give its
maximal joint graph. No bound on the number of soft particles is used. -/
theorem rareReturn_incident_joint_of_marginal_graphs (S : Sectors H)
    {h : ℝ} (hh : 0 < h) (m : ℕ) {v e n : H.E}
    (he : Graph ((S.fock h).energy.power m) v e)
    (hn : Graph ((S.fock h).number.power m) v n) :
    (S.jointEnergy h 1).graphBound m v (2^m * (‖e‖ + ‖n‖)) := by
  let A := registrationShell h hh.le
  let f (a : RegistrationShell) := powerSymbol m a.1.1
  let g (a : RegistrationShell) := powerSymbol m a.1.2
  let j (a : RegistrationShell) := powerSymbol m (a.1.1 + a.1.2)
  have hf : Measurable f := (powerMeas m).comp (by fun_prop)
  have hg : Measurable g := (powerMeas m).comp (by fun_prop)
  have hj : Measurable j := (powerMeas m).comp (by fun_prop)
  have he' : Graph ((A.spectral S).mult f) v e :=
    (A.spectral_graph S hf v e).mpr fun k => (S.energy_graph (powerMeas m) v e).mp he k
  have hn' : Graph ((A.spectral S).mult g) v n :=
    (A.spectral_graph S hg v n).mpr fun k => (S.number_graph (powerMeas m) v n).mp hn k
  have hDom (a : RegistrationShell) : ‖j a‖ ≤ 2^m * ‖(f+g) a‖ := by
    rcases a with ⟨⟨a,b⟩,ha,hb⟩
    dsimp only [f,g,j,Pi.add_apply,powerSymbol]
    rw [← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _))]
    simp only [Real.rpow_natCast]
    rcases le_total a b with hab | hba
    · calc
        _ ≤ (2*(1+b))^m := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_left (by positivity)
    · calc
        _ ≤ (2*(1+a))^m := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by rw [mul_pow]; gcongr; exact le_add_of_nonneg_right (by positivity)
  obtain ⟨w,hw,hwN⟩ := graphOfDomination hj (hf.add hg) (graphAdd hf hg he' hn')
    (show 0 ≤ (2:ℝ)^m by positivity) (ae_of_all _ hDom)
  refine ⟨w, ((shellEnergy h 1).spectral_graph S (powerMeas m) v w).mpr ?_,
    hwN.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))⟩
  intro k
  simpa only [A,j,registrationShell,shellEnergy_value,mul_one] using
    (A.spectral_graph S hj v w).mp hw k

/-- Uniform estimates on approximating columns pass to the original maximal
graph. Only convergence of the input in Hilbert norm is needed. -/
theorem rareReturn_incident_graph_of_finite_bounds (E : Spectrum H) (p : ℝ)
    {v : H.E} {u : ℕ → H.E} (hu : Tendsto u atTop (𝓝 v))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, E.graphBound p (u k) C) :
    E.graphBound p v C := by
  apply response_uniform_cuts_graph E (powerMeas p) v hC
  intro j
  apply le_of_tendsto (((E.bounded (cut (powerSymbol p) j)).continuous.tendsto v).comp hu).norm
  refine Eventually.of_forall fun k => ?_
  obtain ⟨z,hz,hzN⟩ := h k
  change ‖E.bounded (cut (powerSymbol p) j) (u k)‖ ≤ C
  rw [(graphBandIff E (powerMeas p)).mp hz j, ← boundedInd E (bandMeas (powerMeas p) j)]
  have hNorm := boundedNorm E (indBB (bandMeas (powerMeas p) j)) zero_le_one
    (fun e => by by_cases he : e ∈ band (powerSymbol p) j <;> simp [ind,he])
  exact ((E.bounded _).le_of_opNorm_le hNorm z).trans (by simpa only [one_mul] using hzN)

/-- An energy transfer for the physical row and an independent ordinary
number transfer propagate the two input caps on the same column. The free
energy ceiling is expressed in comoving units. -/
theorem rareReturn_incident_joint_of_transfer (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L R N e n : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hN : 0 ≤ N)
    (he : 0 ≤ e) (hn : 0 ≤ n) (m : ℕ) {T : Op x.H}
    (hTE : TrialTransferUp x.F.energy T e) (hTN : TrialTransferUp x.F.number T n)
    {v : x.H.E} (hvE : x.F.energy.P (Iic (R/L)) v = v)
    (hvN : x.F.number.P (Iic N) v = v) :
    (S.jointEnergy c.hbar 1).graphBound m ((x.F.scaling L).symm (T v))
      ((1+(R+L*e)+(N+n))^m * (‖T‖*‖v‖)) := by
  have hCutE : x.F.energy.P (Iic (R/L+e)) (T v) = T v := by
    simpa only [mul_apply_eq_comp, hvE] using
      DFunLike.congr_fun (hTE (R/L)) v
  have hCutN : x.F.number.P (Iic (N+n)) (T v) = T v := by
    simpa only [mul_apply_eq_comp, hvN] using
      DFunLike.congr_fun (hTN N) v
  let V := x.F.scaling L
  have hE : x.F.energy.P (Iic (R+L*e)) (V.symm (T v)) = V.symm (T v) := by
    apply V.injective
    change V (x.F.energy.P (Iic (R+L*e)) ((x.F.scaling L).symm (T v))) = _
    rw [rareReturn_reached_comoving_cap S hF hL, V.apply_symm_apply]
    convert hCutE using 2
    field_simp [hL.ne']
  have hN' : x.F.number.P (Iic (N+n)) (V.symm (T v)) = V.symm (T v) := by
    apply V.injective
    change x.F.scaling L (x.F.number.P (Iic (N+n)) ((x.F.scaling L).symm (T v))) = _
    rw [← QG.Scalar.Integration.fock_number_scaling x.F hL measurableSet_Iic, V.apply_symm_apply, hCutN]
  obtain ⟨z,hz,hzN⟩ := joint_price_of_caps S hF
    (add_nonneg hR (mul_nonneg hL.le he)) (add_nonneg hN hn) m hE hN'
  refine ⟨z,hz,hzN.trans ?_⟩
  rw [V.symm.norm_map]
  exact mul_le_mul_of_nonneg_left (T.le_opNorm v) (by positivity)

end QG.Scalar.Fields
