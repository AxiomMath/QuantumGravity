import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerWord
import QG.Scalar.Scattering.RegisteredLowIdentity
import QG.Scalar.Fields.Returns.Gap.RareReturnBareSector
import QG.Scalar.Fields.Returns.Gap.RareReturnGapSector
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairColumn
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
import QG.Scalar.Fields.Returns.Closing.RareReturnMatchedClosingInputs
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation

/-! Signed end comparison in the comoving spectral coordinates. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation
open ScalarModel Boson Recognition Scattering Canonical QG.Spectral Fields

open private inner_inverse_cut from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerEnds

variable {c : Constants} {x : Realized c} {f : Factors x}

private theorem softReadout_end (Z : Unitary x.H x.H) {L K : ℝ} {v z : x.H.E}
    (hEnd : ‖x.J.symm (x.F.scaling L v) - Z.symm (x.F.scaling L v)‖ ≤
      K * L^(-(2 : ℝ)) * ‖z‖) :
    ‖innerIdentification x Z (x.J.trans x.energyMap) L v - v‖ ≤
      ‖x.energyMap.symm (x.F.scaling L v) - x.F.scaling L v‖ +
        K * L^(-(2 : ℝ)) * ‖z‖ := by
  rw [innerIdentification_difference]
  let w := x.F.scaling L v
  change ‖x.J.symm (x.energyMap.symm w) - Z.symm w‖ ≤ _
  calc
    _ ≤ ‖x.J.symm (x.energyMap.symm w) - x.J.symm w‖ +
        ‖x.J.symm w - Z.symm w‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (x.J.symm (x.energyMap.symm w)) (x.J.symm w) (Z.symm w)
    _ ≤ _ := by rw [← map_sub, x.J.symm.norm_map]; exact add_le_add le_rfl hEnd

private theorem softReadout_inverse_norm (U : Unitary x.H x.H) (v : x.H.E) :
    ‖U.symm v - v‖ = ‖U v - v‖ := by
  rw [← U.norm_map, map_sub, U.apply_symm_apply, norm_sub_rev]

/-- The single survives the signed end comparison at the second graph rate. -/
theorem softReadout_single {p : Packets x} {A : CollisionData} {full : Bool}
    (hAssigned : Assigned x f) (g : GeneratorLaw p A full) (hR : RadialGroup.RadialEnds f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (Z : Unitary x.H x.H)
    (hEnds : InnerEnds x Z)
    (hPart : ∀ v, boundedEnergy x 1 v → f.particle v = v) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E}, finiteCount x 1 v →
      Graph (x.F.energy.power 2) v z →
      ‖innerIdentification x Z (x.J.trans x.energyMap) L v - v‖ ≤
        C * L^(-(2 : ℝ)) * ‖z‖ := by
  obtain ⟨K,hK,hEnd⟩ := hEnds
  refine ⟨2+K,by positivity,?_⟩
  intro L hL v z hv hz
  let w := x.F.scaling L v
  have hLp := zero_lt_one.trans_le hL
  have hw : finiteCount x 1 w := by
    unfold finiteCount at hv ⊢
    dsimp only [w]
    rw [QG.Scalar.Integration.fock_number_scaling x.F hLp measurableSet_Iic, hv]
  have hRad : f.radial.symm w = w := f.radial.symm_apply_eq.mpr (radial_low g hR hw).symm
  have hPower : Graph (x.F.energy.power 2) ((x.F.scaling L).symm w) z := by
    simpa only [w,LinearIsometryEquiv.symm_apply_apply] using hz
  have hParticle := inner_inverse_cut S hF f.particle one_pos hLp hPart hPower
  rw [Real.one_rpow, mul_one, softReadout_inverse_norm] at hParticle
  have hMap : x.energyMap.symm w = f.particle w := by
    rw [hAssigned.1,LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_symm,hRad]
  have h := softReadout_end Z (hEnd hL hz)
  rw [hMap] at h
  calc
    _ ≤ ‖f.particle w - w‖ + K * L^(-(2 : ℝ)) * ‖z‖ := h
    _ ≤ 2 * L^(-(2 : ℝ)) * ‖z‖ + K * L^(-(2 : ℝ)) * ‖z‖ :=
      add_le_add hParticle le_rfl
    _ = _ := by ring

open private tensorScalarSector tensorScalarValue tensorScalar_weighted_integral
  single_pair_energy_graph weightedPairSlot weightedShell from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private pairWeight_majorant_integrable pairWeight_combo_le norm_sub_le_two pairWeight
  angularRarePair filteredRarePair_decompose
  from QG.Scalar.Fields.Returns.Laws.RareFilters
open QG.Scalar.Binding.PressureFillingDilation (dilation_wave)
open private momentumDilation_eq_scaling_inv from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDilation
open private dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation
open private radial_shear_ceiling_subpower radial_gap_ceiling_subpower
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening
open private radialSubpower_const radialSubpower_mul radialSubpower_rpow
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private gapFirstColumn_lab_annular from QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn
open private closing_pair_power_of_cap from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairColumn
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices

private theorem softReadout_scaledOpening (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) {v : x.H.E} {K J : Space3 × Space3 → Axis → Axis → ℂ}
    (hv : S.wave 2 v =ᵐ[volume] tensorScalarSector K)
    (hv₀ : ∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0)
    (hK : ∀ k i j, J k i j = ((L^3 : ℝ) : ℂ) * K (L • k) i j) :
    (S.wave 2 (x.F.scaling L v) =ᵐ[volume] tensorScalarSector J) ∧
      ∀ n, n ≠ 2 → S.wave n (x.F.scaling L v) =ᵐ[volume] 0 := by
  have hw (n : ℕ) : x.F.wave n = S.wave n := by rw [hF]; rfl
  have hs (n : ℕ) : S.wave n (x.F.scaling L v) =ᵐ[volume] dilatedSector L (S.wave n v) := by
    have h := dilation_wave x (inv_pos.mpr hL) n v
    rw [momentumDilation_eq_scaling_inv x (inv_pos.mpr hL) v, inv_inv] at h
    have hd : L ^ (3/2 : ℝ) = L * Real.sqrt L := by
      rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hL,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    filter_upwards [h] with k hk
    funext i
    simpa only [hw,dilatedSector,hd,← Complex.ofReal_pow,smul_eq_mul] using hk i
  have hPow : (L * Real.sqrt L)^2 = L^3 := by
    rw [mul_pow,Real.sq_sqrt hL.le]; ring
  refine ⟨?_,?_⟩
  · filter_upwards [hs 2,(Measure.quasiMeasurePreserving_smul
      (volume : Measure (Shell 2)) hL.ne').ae hv] with k hk hk'
    rw [hk]
    funext s
    change (((L * Real.sqrt L)^2 : ℝ) : ℂ) * S.wave 2 v (L • k) s =
      tensorScalarSector J k s
    rw [hk',hPow]
    unfold tensorScalarSector
    rcases s 0 with ⟨i,j⟩ | a <;> rcases s 1 with ⟨m,n⟩ | b <;>
      simp [tensorScalarValue,hK,mul_div_assoc,Pi.smul_apply]
  · intro n hn
    filter_upwards [hs n,(Measure.quasiMeasurePreserving_smul
      (volume : Measure (Shell n)) hL.ne').ae (hv₀ n hn)] with k hk hk'
    rw [hk]
    funext s
    simp [dilatedSector,hk']

private theorem softReadout_opening_cap (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (D : RareGapCut) (J : ℕ → ℝ)
    (h₃ : 2 ≤ J 3) (hGrow : ∀ j ≥ 3, J j ^ 4 ≤ J (j+1))
    (hStage : ∀ t, 3 < D.stage t → J (D.stage t) ≤ t)
    {L r R : ℝ} (hL : 0 < L) (hr : 0 < r) (hR : 0 < R) (g : Amp)
    (hg : Amplitude g) (hAnn : ∀ᵐ k ∂volume, g k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R) :
    ∃ v : x.H.E, (S.wave 2 v =ᵐ[volume]
        rareReturn_openingPairSector c (rareShearFilter A.cut L) (rareGapFilter A.cut D L) g) ∧
      (∀ n, n ≠ 2 → S.wave n v =ᵐ[volume] 0) ∧
      boundedEnergy x (max (4*c.hbar*(1+R)*rareReturn_annularLog r L)
        (8*c.hbar*R*(5 + Real.log (L/r)/Real.log 2))) v := by
  obtain ⟨a,ha,ha₀⟩ := single_sector S (rareReturn_bare_opening_sector_valid c A.cut hL hg)
  obtain ⟨b,hb,hb₀⟩ := rareReturn_exists_gap_opening S c A.cut D hL hr hR hg hAnn
  obtain ⟨haL,haL₀⟩ := softReadout_scaledOpening S hF hL ha ha₀
    (rareReturn_bare_opening_scale c A.cut hL g)
  obtain ⟨hbL,hbL₀⟩ := softReadout_scaledOpening S hF hL hb hb₀
    (rareReturn_gapFirstColumn_scale c A.cut D hL g)
  have hAnnL := gapFirstColumn_lab_annular hL hAnn
  have hA := (rareReturn_radial_shear_pair_ceiling S hF A.cut hL hr hR.le hAnnL haL haL₀).1
  have hB := (rareReturn_radial_gap_pair_ceiling S hF A.cut D J h₃ hGrow hStage
    hL hr hR hAnnL hbL hbL₀).1
  let P := 4*c.hbar*(1+R)*rareReturn_annularLog r L
  let Q := 8*c.hbar*R*(5 + Real.log (L/r)/Real.log 2)
  have hLift {v : x.H.E} {d : ℝ} (hd : boundedEnergy x (d/L) (x.F.scaling L v)) :
      boundedEnergy x d v := by
    have hh := rareReturn_reached_comoving_cap S hF hL d (x.F.scaling L v)
    rw [LinearIsometryEquiv.symm_apply_apply,hd] at hh
    exact (x.F.scaling L).injective hh
  refine ⟨a+b,?_,?_,?_⟩
  · filter_upwards [S.wave_add 2 a b,ha,hb] with k hk hka hkb
    rw [hk,Pi.add_apply,hka,hkb]
    funext s
    rcases h₀ : s 0 with ⟨i,j⟩ | i <;> rcases h₁ : s 1 with ⟨m,n⟩ | m <;>
      simp [rareReturn_openingPairSector,tensorScalarSector,tensorScalarValue,h₀,h₁,
        rareReturn_openingPairKernel,mul_add,add_div,add_assoc]
  · intro n hn
    filter_upwards [S.wave_add n a b,ha₀ n hn,hb₀ n hn] with k hk hka hkb
    simp [hk,hka,hkb]
  · have h₁ := boundedEnergy_mono (le_max_left P Q) (hLift hA)
    have h₂ := boundedEnergy_mono (le_max_right P Q) (hLift hB)
    change x.F.energy.P (Iic (max P Q)) (a+b) = a+b
    rw [map_add,h₁,h₂]

private theorem softReadout_pair_norm (S : Sectors x.H) (d : History) (hd : closing c d)
    (D : RareGapCut) :
    ∃ C ≥ (0 : ℝ), ∀ L : ℝ, ‖rareReturn_filteredPairColumn S d hd D L‖ ≤ C := by
  let G (i j : Axis) (k : Space3 × Space3) :=
    8 * (pairWeight c 0 k * ‖angularRarePair c d k i j‖^2 +
      pairWeight c 0 k * ‖rarePair c d k i j‖^2)
  let C := ∑ i : Axis, ∑ j : Axis, ∫ k, G i j k
  have hC : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    apply integral_nonneg
    intro k
    simp [G,pairWeight]
    positivity
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,fun L => ?_⟩
  let A := rareShearFilter x.θ.boundary.cut.cut L
  let B := rareGapFilter x.θ.boundary.cut.cut D L
  have hA := ae_of_all volume (rareShearFilter_contract x.θ.boundary.cut.cut L)
  have hB := ae_of_all volume (rareGapFilter_contract x.θ.boundary.cut.cut D L)
  have h₀ : (0 : ℝ) ∈ Ico 0 1 := by norm_num
  obtain ⟨hv,hv₀⟩ := rareReturn_filteredPairColumn_spec S d hd D L
  let K := filteredRarePair c d A B
  have hK (i j : Axis) : Integrable (weightedPairSlot c 0 K i j) :=
    filteredRarePair_weighted_integrable c d hd h₀ (rareShearFilter_measurable _ _)
      (rareGapFilter_measurable _ _ _) hA hB i j
  obtain ⟨hint,hEq⟩ := tensorScalar_weighted_integral c 0 K hK
  obtain ⟨w,hw,hwSq⟩ := single_pair_energy_graph S c 0 hv hv₀ hint
  rw [zero_div] at hw
  change ‖w‖^2 = ∫ k, weightedShell c 0 (tensorScalarSector K) k at hwSq
  rw [← (powerZero _ _ _).mp hw,hEq] at hwSq
  have hSq : ‖rareReturn_filteredPairColumn S d hd D L‖^2 ≤ C := by
    rw [hwSq]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply integral_mono_ae (hK i j) (pairWeight_majorant_integrable c d hd h₀ i j)
    filter_upwards [hA,hB] with k hkA hkB
    change pairWeight c 0 k * ‖K k i j‖^2 ≤ _
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs,show K k i j = _ from filteredRarePair_decompose c d A B k i j]
    apply pairWeight_combo_le (norm_sub_le_two hkA hkB) _ (by simp [pairWeight])
    rw [Complex.norm_real]
    exact hkB.trans (by norm_num)
  nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C, norm_nonneg (rareReturn_filteredPairColumn S d hd D L)]


open private radialSubpower_one_add_of_one_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option maxHeartbeats 1700000 in
/-- The inverse identification on the actual filtered closing pair. The
cutoff stage gives a subpower second graph and the installed lower clock
gives a subpower-over-scale radial difference on the same vector. -/
theorem softReadout_pair {p : Packets x} {A₀ : CollisionData}
    {W : RadialDelay.Windows} {start : ℝ}
    (hAssigned : Assigned x f) (hCal : RadialRegistration.Calibrated p A₀ f W start)
    (radial : RadialProduct.Data p A₀ f) (hLower : LowerClockPrescription radial.low)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (Z : Unitary x.H x.H) (hEnds : InnerEnds x Z)
    (D : RareGapCut) (J : ℕ → ℝ)
    (h₃ : 2 ≤ J 3) (hGrow : ∀ j ≥ 3, J j ^ 4 ≤ J (j+1))
    (hStage : ∀ t, 3 < D.stage t → J (D.stage t) ≤ t)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (hScalar : ScalarOnly (amplitude c.hbar z)) :
    ∀ᶠ L : ℝ in atTop,
      let u := rareReturn_filteredPairColumn (x := x) S (closingPulse c T z hz)
        (closingPulse_closing c T z hz) D L
      ‖(innerIdentification x Z (x.J.trans x.energyMap) L).symm u - u‖ ≤ L^(-(1/2) : ℝ) := by
  let d := closingPulse c T z hz
  let hd := closingPulse_closing c T z hz
  let u L := rareReturn_filteredPairColumn (x := x) S d hd D L
  have hxCut : x.θ.boundary.cut.cut = A.cut := by rw [hx]; rfl
  obtain ⟨r,R,hr,hrR,hSupp⟩ := hz.2.2
  have hR := hr.trans hrR
  have hAnn : ∀ᵐ k ∂volume, amplitude c.hbar z k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R :=
    ae_of_all _ fun k hk => by
      by_contra hn
      exact hk (congrFun (hSupp k hn) sc)
  obtain ⟨hg,hgScalar,hgAnn⟩ := rareReturn_matchedClosing_signedInput hz.1 hScalar hAnn T
  let P L := max 1 (4*c.hbar*(1+R)*rareReturn_annularLog r L)
  let Q L := max 1 (8*c.hbar*R*(5 + Real.log (L/r)/Real.log 2))
  let U L := P L + Q L
  have hP : subpower atTop id P 0 := radial_shear_ceiling_subpower (by positivity [c.quantum]) hr
  have hQ : subpower atTop id Q 0 := radial_gap_ceiling_subpower (by positivity [c.quantum]) hr
  have hU : subpower atTop id U 0 := freePrice_add hP hQ
  have hU₁ (L : ℝ) : 1 ≤ U L :=
    (le_max_left 1 _).trans (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 _)))
  have hData : ∀ᶠ L : ℝ in atTop, boundedEnergy x (U L) (u L) ∧ finiteCount x 2 (u L) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    obtain ⟨v₁,hv₁,hv₁₀,hv₁E⟩ := softReadout_opening_cap A S hF D J h₃ hGrow hStage
      hL hr hR (amplitude c.hbar z) hz.1 hAnn
    obtain ⟨v₂,hv₂,hv₂₀,hv₂E⟩ := softReadout_opening_cap A S hF D J h₃ hGrow hStage
      hL hr hR (-freeFlight T (amplitude c.hbar z)) hg hgAnn
    obtain ⟨hu,hu₀⟩ := rareReturn_filteredPairColumn_spec (x := x) S d hd D L
    obtain ⟨hClose,hClose₀⟩ := rareReturn_openingPairSector_close S c T z hz
      (rareShearFilter A.cut L) (rareGapFilter A.cut D L) hv₁ hv₂ hv₁₀ hv₂₀
    have he : x.F.free T v₁ + v₂ = u L := by
      rw [hF]
      apply S.ext
      intro n
      by_cases hn : n = 2
      · subst n
        rw [hxCut] at hu
        exact hClose.trans hu.symm
      · exact (hClose₀ n hn).trans (hu₀ n hn).symm
    refine ⟨?_,(finiteCount_iff 2 _).mpr fun n hn => by rw [hF]; exact hu₀ n (by omega)⟩
    have hCapLe : max (4*c.hbar*(1+R)*rareReturn_annularLog r L)
        (8*c.hbar*R*(5 + Real.log (L/r)/Real.log 2)) ≤ U L :=
      max_le ((le_max_right 1 _).trans
        (le_add_of_nonneg_right (zero_le_one.trans (le_max_left 1 _))))
        ((le_max_right 1 _).trans
          (le_add_of_nonneg_left (zero_le_one.trans (le_max_left 1 _))))
    have h₁ := response_free_boundedEnergy T (boundedEnergy_mono hCapLe hv₁E)
    have h₂ := boundedEnergy_mono hCapLe hv₂E
    rw [← he]
    change x.F.energy.P (Iic (U L)) (x.F.free T v₁ + v₂) = _
    rw [map_add,h₁,h₂]
  let w L := x.F.scaling L (u L)
  have hLab : ∀ᶠ L in atTop, boundedEnergy x (U L/L) (w L) ∧ finiteCount x 2 (w L) := by
    filter_upwards [hData,eventually_gt_atTop (0 : ℝ)] with L hD hL
    constructor
    · have h := rareReturn_reached_comoving_cap S hF hL (U L) (w L)
      change x.F.scaling L (x.F.energy.P (Iic (U L)) ((x.F.scaling L).symm
        (x.F.scaling L (u L)))) = _ at h
      rw [LinearIsometryEquiv.symm_apply_apply,hD.1] at h
      exact h.symm
    · unfold finiteCount
      dsimp only [w]
      rw [QG.Scalar.Integration.fock_number_scaling x.F hL measurableSet_Iic,hD.2]
  obtain ⟨Cn,hCn,hNorm⟩ := softReadout_pair_norm (x := x) S d hd D
  have hwNorm : subpower atTop id (fun L => ‖w L‖) 0 := by
    intro ε hε
    filter_upwards [radialSubpower_const Cn ε hε] with L hC
    change |‖x.F.scaling L (u L)‖| ≤ _
    rw [abs_norm,LinearIsometryEquiv.norm_map]
    exact (hNorm L).trans (by simpa only [abs_of_nonneg hCn] using hC)
  obtain ⟨G⟩ := hLower.gated
  obtain ⟨η,hη,C,hC,hRate⟩ := QG.Scalar.Integration.rareReturn_radial_fixedCount_of_installed_lower
    hCal.core hCal.generator radial G hLower.rows hLower.ordinary radial.low.shifts.small.1
    hLower.half hLower.shifts (le_refl (0 : ℝ)) 2
  obtain ⟨M,hM,hRad⟩ := rareReturn_radial_fixedCount_rate radial S hF (le_refl (0 : ℝ))
    hη.1 hC hη.2 hRate U w (Eventually.of_forall hU₁) hU hwNorm hLab
  let H L := (1+U L)^(2 : ℝ) * Cn
  have hU₀ (L : ℝ) : 0 ≤ U L := zero_le_one.trans (hU₁ L)
  have hU1 := radialSubpower_one_add_of_one_le hU (Eventually.of_forall hU₁)
  have hH : subpower atTop id H 0 :=
    radialSubpower_mul (radialSubpower_rpow (by norm_num) hU1
      (Eventually.of_forall fun L => by positivity [hU₀ L]))
      (radialSubpower_const Cn)
  obtain ⟨K,hK,hEnd⟩ := hEnds
  have hQuarter : 0 < (1/4 : ℝ) := by norm_num
  filter_upwards [hData,hLab,hRad,hH _ hQuarter,hM _ hQuarter,
    rareReturn_closingSurrounding_eventual_floor one_pos hU,eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hQuarter).eventually_ge_atTop (max K 2)]
    with L hData' hLab' hRad' hH' hM' hFloor hL hGrow'
  have hLp := zero_lt_one.trans_le hL
  obtain ⟨y,hy,hyN⟩ := closing_pair_power_of_cap S hF (by norm_num : (0 : ℝ) ≤ 2)
    (zero_le_one.trans (hU₁ L)) hData'.1
  have hyH : ‖y‖ ≤ H L := hyN.trans (mul_le_mul_of_nonneg_left (hNorm L) (by positivity [hU₀ L]))
  have hNormRad : ‖f.radial.symm (w L) - w L‖ ≤ M L/L := by
    obtain ⟨a,ha,haN⟩ := hRad' true
    rw [← (powerZero _ _ _).mp ha,LinearIsometryEquiv.norm_map] at haN
    exact haN
  have hFix := (hCal.fixed (w L) (Or.inr (Or.inl (boundedEnergy_mono hFloor hLab'.1)))).1
  have hEM : x.energyMap.symm (w L) = f.particle (f.radial.symm (w L)) := by
    rw [hAssigned.1,LinearIsometryEquiv.symm_trans,
      LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_symm]
  have hDiff : ‖x.energyMap.symm (w L) - w L‖ ≤ M L/L := by
    rw [hEM]
    conv_lhs => arg 1; arg 2; rw [← hFix]
    rw [← map_sub,f.particle.norm_map]
    exact hNormRad
  have hMup : M L ≤ L^(1/4 : ℝ) := (le_abs_self _).trans (by
    simpa only [id_eq,zero_add] using hM')
  have hYup : ‖y‖ ≤ L^(1/4 : ℝ) := hyH.trans ((le_abs_self _).trans (by
    simpa only [id_eq,zero_add] using hH'))
  have hKup : K ≤ L^(1/4 : ℝ) := (le_max_left _ _).trans hGrow'
  change ‖(innerIdentification x Z (x.J.trans x.energyMap) L).symm (u L) - u L‖ ≤ _
  rw [softReadout_inverse_norm]
  calc
    _ ≤ ‖x.energyMap.symm (w L) - w L‖ + K*L^(-(2 : ℝ))*‖y‖ :=
      softReadout_end Z (hEnd hL hy)
    _ ≤ M L/L + K*L^(-(2 : ℝ))*‖y‖ := add_le_add hDiff le_rfl
    _ ≤ L^(1/4 : ℝ)/L + L^(1/4 : ℝ)*L^(-(2 : ℝ))*L^(1/4 : ℝ) := by
      exact add_le_add (div_le_div_of_nonneg_right hMup hLp.le)
        (mul_le_mul (mul_le_mul_of_nonneg_right hKup (by positivity)) hYup
          (norm_nonneg _) (by positivity))
    _ ≤ 2*L^(-(3/4) : ℝ) := by
      rw [← Real.rpow_sub_one hLp.ne',← Real.rpow_add hLp,← Real.rpow_add hLp]
      norm_num
      rw [two_mul]
      exact add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
    _ ≤ L^(-(1/2) : ℝ) := by
      have hTwo := (le_max_right K 2).trans hGrow'
      calc
        _ ≤ L^(1/4 : ℝ)*L^(-(3/4) : ℝ) := mul_le_mul_of_nonneg_right hTwo (by positivity)
        _ = _ := by rw [← Real.rpow_add hLp]; norm_num


section Registration

open ScalarModel.BH Witness QG.Approximation
open RadialRegistration

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected cut supplies the assignment and lower prescription used
in the inverse readout estimate, with its original particle calibration. -/
theorem softReadout_pair_of_registration {collision : CollisionData}
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (rb : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hRadial : F.radial = factor selection.core rb)
    {axes : WeightedAxes} {orders : ℕ → ℕ} (plan : CutPlan F.finalLaws axes orders)
    (o : OperatingData completedHilbert)
    (hCal : Calibrated (atCut F plan (operating selection.core o) selection.core.fullSignedPackets)
      collision (QG.Scalar.Integration.registeredFactors F plan (operating selection.core o))
      selection.design.windows selection.fit.region.carrierStart)
    (Z : Unitary completedHilbert completedHilbert)
    (hEnds : InnerEnds (QG.Scalar.Integration.finalCut F plan (operating selection.core o)) Z)
    (D : RareGapCut) (J₀ : ℕ → ℝ)
    (h₃ : 2 ≤ J₀ 3) (hGrow : ∀ j ≥ 3, J₀ j ^ 4 ≤ J₀ (j+1))
    (hStage : ∀ t, 3 < D.stage t → J₀ (D.stage t) ≤ t)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (hScalar : ScalarOnly (amplitude c.hbar z)) :
    let x := QG.Scalar.Integration.finalCut F plan (operating selection.core o)
    ∀ᶠ L : ℝ in atTop,
      let u := rareReturn_filteredPairColumn (x := x) completedSectors (closingPulse c T z hz)
        (closingPulse_closing c T z hz) D L
      ‖(innerIdentification x Z (x.J.trans x.energyMap) L).symm u - u‖ ≤ L^(-(1/2) : ℝ) := by
  let ops := operating selection.core o
  let x := QG.Scalar.Integration.finalCut F plan ops
  let f := QG.Scalar.Integration.registeredFactors F plan ops
  let radial := rareReturnRegisteredRadial selection rb F hRadial plan o
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plan ops f rfl rfl).1.2.2
  have hLower : LowerClockPrescription radial.low :=
    (rareReturn_registered_radial_lowerGain selection rb F hRadial plan o).2.1
  exact softReadout_pair hAssigned hCal radial hLower (lateShear c) completedSectors
    whiteBasis rfl rfl Z hEnds D J₀ h₃ hGrow hStage T z hz hScalar

end Registration

end QG.Scalar.Dynamics.Radiation
