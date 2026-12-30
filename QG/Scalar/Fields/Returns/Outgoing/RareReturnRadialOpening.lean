import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

/-! Applying the radial transfer to the actual two filtered opening columns. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Scalar.Scattering QG.Canonical
open private radialSubpower_mono radialSubpower_mul radialSubpower_const
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private affineLog_subpower from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule

private theorem radial_max_one_subpower {f g : ℝ → ℝ}
    (hg : subpower atTop id g 0)
    (h : ∀ᶠ L in atTop, f L ≤ g L ∧ 1 ≤ g L) : subpower atTop id (fun L => max 1 (f L)) 0 := by
  apply radialSubpower_mono hg
  filter_upwards [h] with L hL
  rw [abs_of_nonneg (zero_le_one.trans (le_max_left _ _)), abs_of_nonneg (zero_le_one.trans hL.2)]
  exact max_le hL.2 hL.1

private theorem radial_shear_ceiling_subpower {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) :
    subpower atTop id (fun L => max 1 (B * rareReturn_annularLog r L)) 0 := by
  let t := 1 + 2/r
  have ht : 0 < t := by dsimp [t]; positivity
  let a := 1 + Real.log (2+t)
  have ha : 1 ≤ a := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have h := affineLog_subpower (show 0 ≤ 1+B*a by positivity) (show 0 ≤ B by exact hB)
  apply radial_max_one_subpower h
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hL₀ : 0 < L := by linarith
  have harg : 2 + t*L ≤ (2+t)*L := by nlinarith only [hL]
  have hl := Real.log_le_log (by positivity : 0 < 2+t*L) harg
  rw [Real.log_mul (by positivity) hL₀.ne'] at hl
  have hl₀ : 0 ≤ Real.log (2+t*L) := Real.log_nonneg (by linarith [mul_nonneg ht.le hL₀.le])
  have hsqrt : Real.sqrt (Real.log (2+t*L)) ≤ 1 + Real.log (2+t*L) := by
    have hs := Real.sq_sqrt hl₀
    nlinarith [sq_nonneg (Real.sqrt (Real.log (2+t*L)) - 1)]
  have hlog : rareReturn_annularLog r L ≤ a + Real.log L := by
    apply max_le
    · exact ha.trans (le_add_of_nonneg_right (Real.log_nonneg hL))
    · refine hsqrt.trans ?_
      dsimp only [a]
      linarith only [hl]
  constructor
  · have hh := mul_le_mul_of_nonneg_left hlog hB
    linarith only [hh]
  · linarith only [mul_nonneg hB (zero_le_one.trans ha), mul_nonneg hB (Real.log_nonneg hL)]

private theorem radial_gap_ceiling_subpower {B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) :
    subpower atTop id (fun L => max 1 (B*(5 + Real.log (L/r)/Real.log 2))) 0 := by
  let a := B * (5 + |Real.log r| / Real.log 2)
  let b := B / Real.log 2
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  apply radial_max_one_subpower (affineLog_subpower (by positivity : 0 ≤ 1+a) hb)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hL₀ : 0 < L := by linarith
  have hlog : Real.log (L/r) ≤ Real.log L + |Real.log r| := by
    rw [Real.log_div hL₀.ne' hr.ne']
    linarith only [neg_abs_le (Real.log r)]
  constructor
  · have hd := div_le_div_of_nonneg_right hlog hl₂.le
    have hh := mul_le_mul_of_nonneg_left (add_le_add_right hd 5) hB
    calc
      _ ≤ B*(5 + (Real.log L + |Real.log r|)/Real.log 2) := hh
      _ = a + b*Real.log L := by dsimp [a,b]; ring
      _ ≤ _ := by linarith
  · linarith only [ha, mul_nonneg hb (Real.log_nonneg hL)]

variable {c : Constants} {x : Realized c}

/-- Both physical opening kernels admit the same inverse-scale conclusion,
using their own annular energy support and using the installed lower clock
on both. The graph price is uniform in the sign of the radial map. -/
theorem rareReturn_radial_opening_rate {p : Packets x} {A : CollisionData} {f : Factors x}
    (R : RadialProduct.Data p A f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (cut : ShearCut) (D : RareGapCut) (T : ℕ → ℝ)
    (h₃ : 2 ≤ T 3) (hGrow : ∀ j ≥ 3, T j ^ 4 ≤ T (j+1))
    (hStage : ∀ t, 3 < D.stage t → T (D.stage t) ≤ t)
    {b : ℕ} {a h₀ C r W : ℝ} (ha : 0 ≤ a) (h₀pos : 0 < h₀) (hC : 0 ≤ C)
    (h₀B : h₀ < c.mass * R.M.B) (hRate : RareReturnLowerFixedCount R 2 a h₀ C b)
    (hr : 0 < r) (hW : 0 < W) (g : ℝ → Amp) (shear gap : ℝ → x.H.E)
    (hAnn : ∀ᶠ L in atTop, ∀ᵐ k ∂volume, g L k sc ≠ 0 → r/L ≤ ‖k‖ ∧ ‖k‖ ≤ W/L)
    (hShear : ∀ᶠ L in atTop, (S.wave 2 (shear L) =ᵐ[volume]
      rareReturn_openingPairSector c (rareShearFilter cut 1) 0 (g L)) ∧
      ∀ n, n ≠ 2 → S.wave n (shear L) =ᵐ[volume] 0)
    (hGap : ∀ᶠ L in atTop, (S.wave 2 (gap L) =ᵐ[volume]
      rareReturn_openingPairSector c 0 (rareGapFilter cut D 1) (g L)) ∧
      ∀ n, n ≠ 2 → S.wave n (gap L) =ᵐ[volume] 0)
    (hNormA : subpower atTop id (fun L => ‖shear L‖) 0)
    (hNormG : subpower atTop id (fun L => ‖gap L‖) 0) :
    ∃ M₁ M₂ : ℝ → ℝ, subpower atTop id M₁ 0 ∧ subpower atTop id M₂ 0 ∧
      ∀ᶠ L in atTop, ∀ inv : Bool,
        let U := if inv then f.radial.symm else f.radial
        x.F.energy.graphBound a ((x.F.scaling L).symm (U (shear L) - shear L)) (M₁ L/L) ∧
        x.F.energy.graphBound a ((x.F.scaling L).symm (U (gap L) - gap L)) (M₂ L/L) := by
  let P (L : ℝ) := 4*c.hbar*(1+W)*rareReturn_annularLog r L
  let Q (L : ℝ) := 8*c.hbar*W*(5 + Real.log (L/r)/Real.log 2)
  have hA : ∀ᶠ L in atTop, boundedEnergy x ((max 1 (P L))/L) (shear L) ∧ finiteCount x 2 (shear L) := by
    filter_upwards [hAnn, hShear, eventually_gt_atTop (0 : ℝ)] with L hann hwave hL
    obtain ⟨hcut, hcount⟩ := rareReturn_radial_shear_pair_ceiling S hF cut hL hr hW.le hann hwave.1 hwave.2
    exact ⟨boundedEnergy_mono (div_le_div_of_nonneg_right (le_max_right 1 (P L)) hL.le) hcut, hcount⟩
  have hG : ∀ᶠ L in atTop, boundedEnergy x ((max 1 (Q L))/L) (gap L) ∧ finiteCount x 2 (gap L) := by
    filter_upwards [hAnn, hGap, eventually_gt_atTop (0 : ℝ)] with L hann hwave hL
    obtain ⟨hcut, hcount⟩ := rareReturn_radial_gap_pair_ceiling S hF cut D T h₃ hGrow hStage hL hr hW hann hwave.1 hwave.2
    exact ⟨boundedEnergy_mono (div_le_div_of_nonneg_right (le_max_right 1 (Q L)) hL.le) hcut, hcount⟩
  have hSubA : subpower atTop id (fun L => max 1 (P L)) 0 :=
    radial_shear_ceiling_subpower (by positivity [c.quantum]) hr
  have hSubG : subpower atTop id (fun L => max 1 (Q L)) 0 :=
    radial_gap_ceiling_subpower (by positivity [c.quantum]) hr
  obtain ⟨M₁,hM₁,h₁⟩ := rareReturn_radial_fixedCount_rate R S hF ha h₀pos hC h₀B hRate
    _ shear (Eventually.of_forall fun _ => le_max_left _ _) hSubA hNormA hA
  obtain ⟨M₂,hM₂,h₂⟩ := rareReturn_radial_fixedCount_rate R S hF ha h₀pos hC h₀B hRate
    _ gap (Eventually.of_forall fun _ => le_max_left _ _) hSubG hNormG hG
  exact ⟨M₁,M₂,hM₁,hM₂,(h₁.and h₂).mono fun _ h inv => ⟨h.1 inv,h.2 inv⟩⟩

end QG.Scalar.Fields
