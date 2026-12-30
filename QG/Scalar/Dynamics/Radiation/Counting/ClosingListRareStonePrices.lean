import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareStoneWord
import QG.Scalar.Fields.Probes.Moments.ResponseLiteralStone
import QG.Scalar.Fields.Returns.Closing.RareReturnMatchedClosingInputs
import QG.Scalar.Fields.Returns.Gap.RareReturnScheduledClosingBoundary
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingSurroundingRadial

/-! Literal Stone prices and the laboratory cap of each scalar vacuum column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields
open QG.Approximation QG.Scalar.Scattering
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freeTotal_one from QG.Scalar.Fields.Returns.Laws.RareSingle

variable {c : Constants} {x : Realized c}

private theorem closingList_cutStone_weighted (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) :
    ∃ C ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight 1) g) → Amplitude (weightAmp (labelWeight 0) g) →
      ∀ {v z : x.H.E}, Graph ((S.fock c.hbar).energy.power 1) v z →
        ∃ y, Graph (generators A S B g).1.operator v y ∧
          ‖y‖ ≤ (C*normAmp (weightAmp (labelWeight 1) g)+D*normAmp (weightAmp (labelWeight 0) g))*‖z‖ := by
  let E := (S.fock c.hbar).energy
  have hE := S.energyScale c.quantum
  obtain ⟨s, hs, hWaves⟩ := hE.inverse
  obtain ⟨C, hC, D, hD, hSymbol⟩ :=
    A.realizes_symbol S hs (Removal.graphInverse E) (Removal.graphInverse_self hE.nonnegative) hWaves 0
  refine ⟨C, hC.le, D, hD.le, fun {g} hg h₁ h₀ {v z} hz => ?_⟩
  obtain ⟨T, _, _, hT, _, _, hGraph, _, _⟩ :=
    Removal.extend_realization c.quantum hE.nonnegative (hE.core zero_le_one)
      (hSymbol g hg h₁ h₀) (cut_graph A S B hg (generators_spec A S B hg).1)
  refine ⟨T z, ?_, (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))⟩
  have he := (Removal.graphInverse_iff hE.nonnegative 1 v z).mp (by exact_mod_cast hz)
  rw [he]
  exact hGraph z

/-- One scaled annular-label generator costs at most a fixed multiple
of L^(7/4) on the first graph in cut coordinates. -/
theorem closingList_scaledStone_price (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (z : Label) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {u y : x.H.E},
      Graph (x.F.energy.power 1) (x.J.symm u) y →
      ∃ v, Graph (w.Φ (closingListStoneAmplitude c L z)).operator u v ∧
        ‖v‖ ≤ K*L^(7/4 : ℝ)*‖y‖ := by
  obtain ⟨C, hC, D, hD, hWeighted⟩ := closingList_cutStone_weighted A S B
  let K₁ := normAmp (weightAmp (labelWeight 1) (amplitude c.hbar z))
  let K₀ := normAmp (weightAmp (labelWeight 0) (amplitude c.hbar z))
  refine ⟨C*K₁+D*K₀, add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))
    (mul_nonneg hD (Real.sqrt_nonneg _)), fun {L} hL {u y} hy => ?_⟩
  have hLp := zero_lt_one.trans_le hL
  obtain ⟨hg, hg₁, h₁⟩ := response_scaled_label_weight (c := c) z hLp L 1
  obtain ⟨_, hg₀, h₀⟩ := response_scaled_label_weight (c := c) z hLp L 0
  rw [max_eq_left (inv_le_one_of_one_le₀ hL), max_eq_right hL, abs_of_pos hLp] at h₁ h₀
  simp only [one_pow, one_mul] at h₁ h₀
  rw [hF] at hy
  obtain ⟨v, hv, hvN⟩ := hWeighted hg hg₁ hg₀ hy
  refine ⟨x.J v, ?_, ?_⟩
  · change Graph ((w.Φ (closingListStoneAmplitude c L z)).mult freq) u (x.J v)
    simpa only [closingListStoneAmplitude, LinearIsometryEquiv.apply_symm_apply] using
      (field_graph x A S B hx w hg freqMeas _ _).mp hv
  · rw [x.J.norm_map]
    refine hvN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc
      _ ≤ C*(L*L^(3/4 : ℝ)*K₁) + D*(L*L^(3/4 : ℝ)*K₀) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ hC) (mul_le_mul_of_nonneg_left h₀ hD)
      _ = (C*K₁+D*K₀)*(L*L^(3/4 : ℝ)) := by ring
      _ = _ := by
        have he : L*L^(3/4 : ℝ) = L^(7/4 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLp]
          norm_num
        rw [he]

/-- Both cut occupations of the true scalar vacuum generator column lie
below the fixed laboratory energy cap for all sufficiently large dilations. -/
theorem closingList_scalarVacuumStone_cap (w : Field x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) {factors : Factors x} (hAssigned : Assigned x factors)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hScalar : ScalarOnly (amplitude c.hbar z)) :
    ∀ᶠ L : ℝ in atTop, ∃ y, Graph (w.Φ (closingListStoneAmplitude c L z)).operator x.o y ∧
      boundedEnergy x 1 (x.J.symm y) := by
  obtain ⟨r, R, hr, hrR, hAnn⟩ := hz.2.2
  have hR := hr.trans hrR
  have hInc : ∀ᵐ k ∂volume, amplitude c.hbar z k sc ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R := by
    apply Eventually.of_forall
    intro k hk
    exact not_not.mp fun h => hk (congrFun (hAnn k h) sc)
  have hFloor := rareReturn_closingSurrounding_eventual_floor one_pos (radialSubpower_mul
    (radialSubpower_const (4*c.hbar*(1+R))) (rareReturn_scheduledClosing_annularLog_subpower hr))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (c.hbar*R), hFloor]
    with L hL hR₀ hFloor
  let g := closingListStoneAmplitude c L z
  have hg : Amplitude g := line_valid (dilate_valid hL hz.1) L
  obtain ⟨a, q, ha, ha₀, hq, _, hy⟩ := rareReturn_opening_stone_column hAssigned w A S B hx hg
  let β : ℂ := ((-1 / c.hbar : ℝ) : ℂ)
  let b := (β*Complex.I) • q
  obtain ⟨hLab, hb, hb₀⟩ := rareReturn_matchedClosing_shearInput A S B hL hz.1 hScalar hInc hq
  obtain ⟨hbE, _⟩ := rareReturn_radial_shear_pair_ceiling S hF A.cut hL hr hR.le hLab hb hb₀
  have hB : boundedEnergy x 1 b := boundedEnergy_mono hFloor hbE
  have hNorm := rareReturn_matchedClosing_singleInput S c hL hR.le hz.1 hScalar hInc ha ha₀
  obtain ⟨hScale, hOther, _, hSupp, _, _, _⟩ := hNorm
  let a₀ := (L : ℂ)⁻¹ • a
  have hA₀ : boundedEnergy x 1 a₀ := by
    apply (boundedEnergy_iff 1 a₀).mpr
    intro n
    rw [hF]
    change ∀ᵐ k ∂volume, 1 < (freeTotal c.hbar k).1 → S.wave n a₀ k = 0
    by_cases hn : n = 1
    · subst n
      filter_upwards [hSupp] with k hk he
      by_contra hnz
      have hcap : c.hbar*(R/L) ≤ 1 := by
        rw [← mul_div_assoc]
        exact (div_le_one₀ hL).mpr hR₀
      have hEnergy := (mul_le_mul_of_nonneg_left (hk hnz).2 c.quantum.le).trans hcap
      rw [freeTotal_one] at he
      exact he.not_ge hEnergy
    · exact (hOther n hn).mono fun _ h _ => h
  have hA : boundedEnergy x 1 a := by
    change (L : ℂ) • a₀ = a at hScale
    unfold boundedEnergy at hA₀ ⊢
    rw [← hScale, map_smul, hA₀]
  refine ⟨x.J ((-Complex.I) • a + β • q), hy, ?_⟩
  have hEq : (-Complex.I) • a + β • q = (-Complex.I) • (a+b) := by
    rw [smul_add, show (-Complex.I) • b = β • q by
      dsimp only [b]
      rw [smul_smul]
      have he : -Complex.I*(β*Complex.I) = β := by
        rw [mul_left_comm, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
      rw [he]]
  unfold boundedEnergy at hA hB ⊢
  rw [x.J.symm_apply_apply, hEq, map_smul, map_add, hA, hB]

end QG.Scalar.Dynamics.Radiation
