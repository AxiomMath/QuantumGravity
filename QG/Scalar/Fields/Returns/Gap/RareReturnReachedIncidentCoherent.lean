import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentWaitIdentification
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentOpening

/-! A strength-relative joint moment for the coherent part entering the wait. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering

variable {H : Hilbert}

/-- Extract one factor of the coherent amplitude on the entire
nonvacuum graph by a bounded ordinary-number multiplier. -/
theorem rareReturn_incident_coherent_centred_joint (S : Sectors H)
    (h : ℝ) (m : ℕ) {f : Amp} (hf : Amplitude f)
    {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) {z : H.E}
    (hz : Graph ((S.jointEnergy h 1).power m) (S.expVec f) z) :
    let a := Complex.exp (-pairAmp (ξ • f) (ξ • f)/2)
    (S.jointEnergy h 1).graphBound m (S.displacement (ξ • f) S.vac-a • S.vac)
      (‖ξ‖*‖z‖) := by
  intro a
  let J := S.jointEnergy h 1
  let D := ShellObservable.number
  let q (n : ℕ) := if n = 0 then (0 : ℂ) else ξ^(n-1)
  let p (s : ℝ) := q ⌊s⌋₊
  have hp : IsBoundedBorel p := by
    refine ⟨(measurable_of_countable q).comp Nat.measurable_floor, 1, fun s => ?_⟩
    dsimp only [p,q]
    split
    · rw [norm_zero]; exact zero_le_one
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hξ
  let C := (D.spectral S).bounded p
  have hξf := amplitude_smul ξ hf
  have hE : S.expVec (ξ • f) - S.vac = ξ • C (S.expVec f) := by
    apply S.ext
    intro n
    have hVac : S.wave n S.vac =ᵐ[volume] exponentialSector (0 : Amp) n :=
      S.exponential zero_amplitude n
    filter_upwards [S.wave_add n (S.expVec (ξ • f)) ((-1 : ℂ) • S.vac),
      S.wave_smul n (-1 : ℂ) S.vac, S.wave_smul n ξ (C (S.expVec f)),
      S.exponential hf n, S.exponential hξf n, hVac,
      D.spectral_bounded S hp n (S.expVec f)] with k ha hv hξC hfW hξW h0 hC
    change S.wave n (C (S.expVec f)) k = p (D.value n k) • S.wave n (S.expVec f) k at hC
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, ha, Pi.add_apply, hv, hξC]
    simp only [Pi.smul_apply,hC,hfW,hξW,exponential_scale,h0,
      p,D,ShellObservable.number,Nat.floor_natCast]
    cases n with
    | zero =>
        rw [pow_zero,one_smul]
        have hZero : exponentialSector (0 : Amp) 0 k = exponentialSector f 0 k := by
          funext σ
          simp [exponentialSector]
        rw [hZero]
        simp [q]
    | succ n =>
        have hZero : exponentialSector (0 : Amp) (n+1) k = 0 := by
          rw [← zero_smul ℂ f, exponential_scale, zero_pow (Nat.succ_ne_zero _),zero_smul]
          rfl
        simp only [hZero, smul_zero, add_zero, q, Nat.succ_ne_zero, ite_false,
          Nat.add_sub_cancel, smul_smul, pow_succ']
  have hGraph : Graph (J.power m) (C (S.expVec f)) (C z) := by
    let A := shellEnergy h 1
    apply (A.spectral_graph S (powerMeas m) _ _).mpr
    intro n
    filter_upwards [(A.spectral_graph S (powerMeas m) _ _).mp hz n,
      D.spectral_bounded S hp n (S.expVec f), D.spectral_bounded S hp n z] with k hz hv hw
    rw [hw,hv,hz,smul_comm]
  have hPhase : ‖a‖ ≤ 1 := by
    rw [show a = Complex.exp (-pairAmp (ξ • f) (ξ • f)/2) from rfl, pair_norm_sq hξf]
    have he : -((normAmp (ξ • f) : ℝ) : ℂ)^2/2 =
        ((-(normAmp (ξ • f))^2/2 : ℝ) : ℂ) := by push_cast; ring
    rw [he, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hVec : S.displacement (ξ • f) S.vac-a • S.vac = (a*ξ) • C (S.expVec f) := by
    rw [show S.displacement (ξ • f) S.vac = a • S.expVec (ξ • f) from S.displacement_vac hξf,
      ← smul_sub, hE,smul_smul]
  refine ⟨(a*ξ) • C z, ?_, ?_⟩
  · rw [hVec]
    exact graphMem.mpr ((J.power m).graph.smul_mem _ (graphMem.mp hGraph))
  · have hC : ‖C‖ ≤ 1 := boundedNorm _ hp zero_le_one (fun s => by
      dsimp only [p,q]
      split
      · rw [norm_zero]; exact zero_le_one
      · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hξ)
    have hc : ‖C z‖ ≤ ‖z‖ := (C.le_of_opNorm_le hC _).trans_eq (one_mul _)
    rw [norm_smul,norm_mul]
    calc
      _ ≤ (1*‖ξ‖)*‖z‖ := by gcongr
      _ = _ := by rw [one_mul]

private theorem incident_wait_vacuum_low (S : Sectors H) (h : ℝ) {R : ℝ} (hR : 0 < R) :
    (S.fock h).energy.P (Iio R) S.vac = S.vac := by
  apply S.ext
  intro n
  have hCut := (S.fock h).particles (Prod.fst ⁻¹' Iio R)
    (measurable_fst measurableSet_Iio) n S.vac
  rw [← (S.fock h).totalEnergy (Iio R) measurableSet_Iio] at hCut
  by_cases hn : n = 0
  · subst n
    filter_upwards [hCut] with k hk
    change S.wave 0 ((S.fock h).energy.P (Iio R) S.vac) k =
      (if (freeTotal h k).1 < R then S.wave 0 S.vac k else 0) at hk
    simpa only [freeTotal_time,Finset.univ_eq_empty,Finset.sum_empty,ite_eq_left hR] using hk
  · filter_upwards [hCut, vacuum_positive (S.fock h) hn] with k hk hv
    change S.wave n ((S.fock h).energy.P (Iio R) S.vac) k =
      (if (freeTotal h k).1 < R then S.wave n S.vac k else 0) at hk
    rw [hk,show S.wave n S.vac k = 0 from hv,ite_self]

/-- At unit scaled strength the bare trial wait differs from free
flight on the coherent vacuum input by order `|b|`. The first shell's
fixed lower edge trades one joint power against the factor `L`. -/
theorem rareReturn_incident_wait_coherent_difference (S : Sectors H)
    {h L : ℝ} (hh : 0 < h) (hL : 0 < L)
    {X : Spectrum H} {A : ℕ → Op H} {a ζ : ℝ}
    (D : TrialShellBounds (S.fock h).energy A a ζ) (hX : X.operator = D.operator)
    (m : ℕ) (t : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hWait : ∀ v z, Graph ((S.jointEnergy (L*h) 1).power m) v z →
      (S.jointEnergy (L*h) 1).graphBound m ((movingOrderedFreeGroup X).U t v) (B*‖z‖))
    {f : Amp} (hf : Amplitude f) {b : ℝ} (hb : |L*b| ≤ 1) {z : H.E}
    (hz : Graph ((S.jointEnergy h 1).power ((m+1 : ℕ) : ℝ)) (S.expVec f) z) :
    let v := S.scaling L (S.displacement (((L*b : ℝ) : ℂ) • f) S.vac)
    (S.jointEnergy h 1).graphBound m
      ((S.scaling L).symm ((movingOrderedFreeGroup X).U t v -
        (movingOrderedFreeGroup (S.fock h).energy).U t v))
      ((B+1)*(2/a)*‖z‖*|b|) := by
  intro v
  let U := (movingOrderedFreeGroup X).U t
  let V := (movingOrderedFreeGroup (S.fock h).energy).U t
  let ξ := ((L*b : ℝ) : ℂ)
  let α := Complex.exp (-pairAmp (ξ • f) (ξ • f)/2)
  let u := S.displacement (ξ • f) S.vac
  have hξ : ‖ξ‖ ≤ 1 := by simpa only [ξ,Complex.norm_real,Real.norm_eq_abs] using hb
  obtain ⟨y,hy,hyN⟩ := rareReturn_incident_coherent_centred_joint S h (m+1) hf hξ hz
  let w := S.scaling L (u-α • S.vac)
  have hw : Graph ((S.jointEnergy (L*h) 1).power ((m+1 : ℕ) : ℝ)) w (S.scaling L y) :=
    (rareReturn_incident_joint_dilation S hL (m+1) _ _).mpr hy
  obtain ⟨e,he,heN⟩ := rareReturn_incident_wait_difference_graph S hh hL D hX m 1 t hB hWait hw
  have hVac : U S.vac = V S.vac := by
    have hLow := incident_wait_vacuum_low S h (show 0 < a/2 by positivity [D.scale_pos])
    have h := movingOrderedWait_free_below D hX t S.vac
    rwa [hLow] at h
  have hDiff : U w-V w = U v-V v := by
    dsimp only [w,u,v,ξ]
    rw [map_sub,map_smul,S.scaling_vac hL,map_sub,map_sub,map_smul,map_smul,hVac]
    abel
  refine ⟨(S.scaling L).symm e, ?_, ?_⟩
  · apply (rareReturn_incident_joint_dilation S hL m _ _).mp
    rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,← hDiff]
    exact he
  · rw [LinearIsometryEquiv.norm_map]
    have hprice : (1+L*(a/2))⁻¹ * L ≤ 2/a := by
      rw [inv_mul_eq_div]
      apply (div_le_div_iff₀ (by positivity [D.scale_pos]) D.scale_pos).mpr
      linarith only [D.scale_pos]
    calc
      ‖e‖ ≤ (B+1)*((1+L*(a/2))⁻¹*‖y‖) := by
        simpa only [pow_one,LinearIsometryEquiv.norm_map] using heN
      _ ≤ (B+1)*((1+L*(a/2))⁻¹*(‖ξ‖*‖z‖)) := by gcongr; positivity [D.scale_pos]
      _ = (B+1)*((1+L*(a/2))⁻¹*L)*‖z‖*|b| := by
        rw [show ‖ξ‖ = L*|b| by simp [ξ,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]]
        ring
      _ ≤ (B+1)*(2/a)*‖z‖*|b| := by gcongr

end QG.Scalar.Fields
