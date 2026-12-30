import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitGraph
import QG.Scalar.Fields.Transfers.MovingOrderedWaitReduce
import QG.Scalar.Fields.Probes.Moments.ResponseSignedPlacement

/-! The physical generator readback and its exact low-energy comparison. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private registrationShell RegistrationShell
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberRegistration
open private Sectors.energy_bounded_wave from QG.Boson.JointFlight
open private boundedAdd from QG.Spectral.Continuous

variable {c : Constants} {x : Realized c} {H : Hilbert}

/-- A generator registration on the free domain identifies the actual
cut-coordinate wait with the trial Stone group at every signed date. -/
theorem rareReturn_incident_registered_wait_of_graph
    {X : Spectrum x.H} {A : ℕ → Op x.H} {a ζ : ℝ}
    (D : TrialShellBounds x.F.energy A a ζ) (hX : X.operator = D.operator)
    (hRead : ∀ u : x.F.energy.operator.domain,
      let U := x.J.trans x.energyMap
      Graph x.F.energy.operator (U u) (U (D.operator u))) :
    ∀ t v, (x.J.trans x.energyMap).symm
      (x.F.free t ((x.J.trans x.energyMap) v)) =
        (movingOrderedFreeGroup X).U (-t/c.hbar) v := by
  let U := x.J.trans x.energyMap
  have hPull (v w : x.H.E) (hv : Graph X.operator v w) :
      Graph x.F.energy.operator (U v) (U w) := by
    rw [hX] at hv
    obtain ⟨hv,hw⟩ := hv
    have h := hRead ⟨v,hv⟩
    change Graph x.F.energy.operator (U v) (U (D.operator ⟨v,hv⟩)) at h
    rwa [hw] at h
  intro t v
  have hFlight := stone_group_intertwines (movingOrderedFreeGroup_stone X)
    (movingOrderedFreeGroup_stone x.F.energy) (unitaryOp U) 1
    (fun v w hv => by
      change Graph x.F.energy.operator (U v) ((1 : ℝ) • U w)
      rw [one_smul]
      exact hPull v w hv) (-t/c.hbar) v
  apply U.injective
  rw [U.apply_symm_apply]
  change x.F.free t (U v) = U ((movingOrderedFreeGroup X).U (-t/c.hbar) v)
  rw [one_mul, movingOrderedFreeGroup_physical c.quantum,
    show -(-t/c.hbar)*c.hbar = t by field_simp [c.quantum.ne']] at hFlight
  exact hFlight.symm

private theorem incident_wait_high_projection (S : Sectors H) {h L : ℝ}
    (hh : 0 < h) (hL : 0 < L) {R : ℝ} (hR : 0 ≤ R)
    (m d : ℕ) {v z : H.E} (hv : Graph ((S.jointEnergy (L*h) 1).power ((m+d : ℕ) : ℝ)) v z) :
    (S.jointEnergy (L*h) 1).graphBound m ((S.fock h).energy.P (Ici R) v)
      (((1+L*R)^d)⁻¹*‖z‖) := by
  let C := registrationShell h hh.le
  let A := shellEnergy (L*h) 1
  let Q := (S.fock h).energy.P (Ici R)
  let j (a : RegistrationShell) := L*a.1.1+a.1.2
  let V : Set RegistrationShell := (fun a => a.1.1) ⁻¹' Ici R
  let F := ind V * (fun a => powerSymbol m (j a))
  let G (a : RegistrationShell) := powerSymbol ((m+d : ℕ) : ℝ) (j a)
  have hj : Measurable j := by dsimp only [j]; fun_prop
  have hV : MeasurableSet V := measurable_fst.comp measurable_subtype_coe measurableSet_Ici
  have hF : Measurable F := (indBB hV).1.mul ((powerMeas m).comp hj)
  have hG : Measurable G := (powerMeas _).comp hj
  have hJ {n : ℕ} (k : Shell n) : j (C.value n k) = A.value n k := by
    simp only [j,C,registrationShell,A,shellEnergy_value,mul_one,freeTotal_time,
      mul_assoc,Finset.mul_sum]
  have hz : Graph ((C.spectral S).mult G) v z := by
    apply (C.spectral_graph S hG _ _).mpr
    intro n
    filter_upwards [(A.spectral_graph S (powerMeas _) _ _).mp hv n] with k hk
    simpa only [G,hJ] using hk
  have hB : 0 ≤ ((1+L*R)^d)⁻¹ := by positivity
  have hDom (a : RegistrationShell) : ‖F a‖ ≤ ((1+L*R)^d)⁻¹*‖G a‖ := by
    by_cases ha : a ∈ V
    · have ha' : R ≤ a.1.1 := ha
      have h₁ : 0 < 1+j a := by dsimp only [j]; positivity [a.2.1,a.2.2]
      have h₂ : 0 < 1+L*R := by positivity
      have h₃ : 1+L*R ≤ 1+j a := by
        dsimp only [j]
        linarith only [mul_le_mul_of_nonneg_left ha' hL.le,a.2.2]
      simp only [F,Pi.mul_apply,ind,indicator_of_mem ha,Pi.one_apply,one_mul,
        G,powerSymbol,Complex.norm_real,Real.rpow_natCast,pow_add,norm_mul,
        Real.norm_of_nonneg (pow_nonneg h₁.le m),Real.norm_of_nonneg (pow_nonneg h₁.le d)]
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ (pow_pos h₂ _)).mpr
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂.le h₃ _) (pow_nonneg h₁.le _)
    · simpa only [F,Pi.mul_apply,ind,indicator_of_notMem ha,zero_mul,norm_zero] using
        mul_nonneg hB (norm_nonneg (G a))
  obtain ⟨y,hy,hyN⟩ := graphOfDomination hF hG hz hB (ae_of_all _ hDom)
  refine ⟨y, (A.spectral_graph S (powerMeas m) _ _).mpr ?_, hyN⟩
  intro n
  have hCut := (S.fock h).particles (Prod.fst ⁻¹' Ici R)
    (measurable_fst measurableSet_Ici) n v
  rw [← (S.fock h).totalEnergy (Ici R) measurableSet_Ici] at hCut
  filter_upwards [(C.spectral_graph S hF _ _).mp hy n,hCut] with k hy hk
  change S.wave n (Q v) k =
    (if (freeTotal h k).1 ∈ Ici R then S.wave n v k else 0) at hk
  rw [hy,hk]
  by_cases hmem : (freeTotal h k).1 ∈ Ici R
  · have hmem' : C.value n k ∈ V := hmem
    simp only [F,Pi.mul_apply,ind,indicator_of_mem hmem',Pi.one_apply,one_mul,hJ,hmem,
      ite_true]
  · have hmem' : C.value n k ∉ V := hmem
    simp only [F,Pi.mul_apply,ind,indicator_of_notMem hmem',zero_mul,zero_smul,hmem,
      ite_false,smul_zero]

/-- Only the laboratory high-energy tail contributes to the exact
wait-minus-free error. The loss of extra joint powers gains inverse
powers of the scaled lower shell edge. -/
theorem rareReturn_incident_wait_difference_graph (S : Sectors H)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    {X : Spectrum H} {A : ℕ → Op H} {a ζ : ℝ}
    (D : TrialShellBounds (S.fock h).energy A a ζ) (hX : X.operator = D.operator)
    (m d : ℕ) (t : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hWait : ∀ v z, Graph ((S.jointEnergy (L*h) 1).power m) v z →
      (S.jointEnergy (L*h) 1).graphBound m ((movingOrderedFreeGroup X).U t v) (B*‖z‖))
    {v z : H.E} (hv : Graph ((S.jointEnergy (L*h) 1).power ((m+d : ℕ) : ℝ)) v z) :
    (S.jointEnergy (L*h) 1).graphBound m
      ((movingOrderedFreeGroup X).U t v - (movingOrderedFreeGroup (S.fock h).energy).U t v)
      ((B+1)*(((1+L*(a/2))^d)⁻¹*‖z‖)) := by
  let E := (S.fock h).energy
  let J := S.jointEnergy (L*h) 1
  let P := E.P (Iio (a/2))
  let Q := E.P (Ici (a/2))
  let U := (movingOrderedFreeGroup X).U t
  let V := (movingOrderedFreeGroup E).U t
  have hPV : P v+Q v = v := by
    have he : ind (Iio (a/2)) + ind (Ici (a/2)) = (1 : ℝ → ℂ) := by
      funext e
      by_cases he : e < a/2
      · have he' : ¬ a/2 ≤ e := not_le.mpr he
        simp [ind,he,he']
      · simp [ind,he,le_of_not_gt he]
    rw [show P = E.bounded (ind (Iio (a/2))) from (boundedInd _ measurableSet_Iio).symm,
      show Q = E.bounded (ind (Ici (a/2))) from (boundedInd _ measurableSet_Ici).symm,
      ← boundedAdd E (indBB measurableSet_Iio) (indBB measurableSet_Ici),
      he,boundedOne]
  have hFree : U (P v) = V (P v) := movingOrderedWait_free_below D hX t v
  have hDiff : U v-V v = U (Q v)-V (Q v) := by
    conv_lhs => rw [← hPV, map_add, map_add, hFree, add_sub_add_left_eq_sub]
  obtain ⟨y,hy,hyN⟩ := incident_wait_high_projection S hh hL
    (show 0 ≤ a/2 by positivity [D.scale_pos]) m d hv
  obtain ⟨w,hw,hwN⟩ := hWait _ _ hy
  have hV (v y : H.E) (hyGraph : Graph (J.power m) v y) : Graph (J.power m) (V v) (V y) := by
    let A := shellEnergy (L*h) 1
    apply (A.spectral_graph S (powerMeas m) _ _).mpr
    intro n
    filter_upwards [(A.spectral_graph S (powerMeas m) _ _).mp hyGraph n,
      Sectors.energy_bounded_wave S (h := h) (waveBB t) n v,
      Sectors.energy_bounded_wave S (h := h) (waveBB t) n y] with k hy hv hw
    change S.wave n (V v) k = _ at hv
    change S.wave n (V y) k = _ at hw
    rw [hw,hv,hy,smul_comm]
  refine ⟨w-V y, ?_, ?_⟩
  · rw [hDiff]
    exact graphSub hw (hV _ _ hy)
  · calc
      _ ≤ ‖w‖ + ‖V y‖ := norm_sub_le _ _
      _ ≤ (B+1)*‖y‖ := by rw [V.norm_map,add_mul,one_mul]; exact add_le_add_left hwN _
      _ ≤ _ := mul_le_mul_of_nonneg_left hyN (by positivity)

end QG.Scalar.Fields
