import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourSoftTail
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourJoin
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourScales
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourIncident

/-! Rapid cap leakage of the literal signed first-kick remainder. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private radial_shear_ceiling_subpower from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialOpening

variable {H : Hilbert} {c : Constants}

local instance closingColourLeakageRat : NormedAlgebra ℚ (Op H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem closingColour_incident_upper_eventually {δ M : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, 2*(1+M)*rareReturn_annularLog δ L/L ≤ 6/L^(1/4 : ℝ) := by
  have h₁ (L : ℝ) : 1 ≤ rareReturn_annularLog δ L := le_max_left _ _
  have hLog : subpower atTop id (rareReturn_annularLog δ) 0 := by
    simpa only [one_mul,max_eq_right (h₁ _)] using
      (radial_shear_ceiling_subpower (B := 1) (by norm_num) hδ)
  have hGrow : Tendsto (fun L : ℝ => L^(1/4 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hLog (1/2) (by norm_num),
    hGrow.eventually_ge_atTop (2*(1+M))] with L hL hlog hM'
  have hr : 0 < L^(1/4 : ℝ) := Real.rpow_pos_of_pos hL _
  have hl : 0 ≤ rareReturn_annularLog δ L := zero_le_one.trans (h₁ L)
  simp only [id_eq,zero_add,abs_of_nonneg hl] at hlog
  have hProduct : L^(1/4 : ℝ) * L^(1/2 : ℝ) = L^(3/4 : ℝ) := by
    rw [← Real.rpow_add hL]
    norm_num
  have he : L^(3/4 : ℝ)/L = (L^(1/4 : ℝ))⁻¹ := by
    conv_lhs => arg 2; rw [← Real.rpow_one L]
    rw [← Real.rpow_sub hL, ← Real.rpow_neg hL.le]
    congr 1
    norm_num
  calc
    _ ≤ (L^(1/4 : ℝ)*L^(1/2 : ℝ))/L :=
      div_le_div_of_nonneg_right (mul_le_mul hM' hlog hl hr.le) hL.le
    _ ≤ _ := by rw [hProduct,he,← one_div]; exact div_le_div_of_nonneg_right (by norm_num) hr.le

/-- Exponentially small leakage in Hilbert norm after the actual
chronological splitting rotation. The laboratory input floor is
fixed before the scale and the signed orbit date is arbitrary. -/
theorem rareReturn_closing_colour_incident_leakage_norm {N : ℕ} (C : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (hd : 25 ≤ w.d)
    (hcap : ∀ n, w.cap n ≤ 2*⌊((2 : ℝ)^(w.d+n))^2*(w.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors H) (Z : Unitary H H) (hZ : w.Rotation C R ρ S Z)
    (A : Shear c) {δ M b₀ dMax : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hb₀ : 0 < b₀) (hMax : 0 < dMax) :
    ∃ d > (0 : ℝ), d < b₀ ∧ d ≤ dMax ∧ ∃ γ > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      ∀ (B : WhiteBasis) {g : Amp}, Amplitude g →
      (∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0) →
      ∀ {opening : H.E},
      HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0 →
      ∀ b σ : ℝ,
      let E := (S.fock c.hbar).energy
      let r := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
      let v := E.P (Iic d) ((S.fock c.hbar).free σ r)
      ‖E.P (Ioi b₀) (Z v)‖ ≤ 2*Real.exp (-γ*L^(1/16 : ℝ))*‖v‖ := by
  obtain ⟨U,W,V,hU,hW,hV,rfl⟩ := hZ
  obtain ⟨P,hP,hPrice⟩ := rareReturn_closing_colour_uniform_price w hd hcap
  obtain ⟨Q,hQ,hTail⟩ := rareReturn_closing_colour_soft_tail (H := H) C R hρ hρ₀ hρ₁ w
  let q := Real.exp (-(1/c.hbar*(Q*P)))
  let a := q*b₀/2
  let d := min dMax (q*a/2)
  let γ := d/(4*w.C₁)
  have hq : 0 < q := Real.exp_pos _
  have hħ : 0 < c.hbar := c.quantum
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hd₀ : 0 < d := lt_min hMax (by positivity)
  have hdHalf : d ≤ q*a/2 := min_le_right _ _
  have hda : d ≤ a := by
    linarith [hdHalf, mul_le_of_le_one_left ha.le hq₁]
  have hab : a < b₀ := by
    dsimp only [a]
    linarith [mul_le_of_le_one_left hb₀.le hq₁]
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  refine ⟨d,hd₀,hda.trans_lt hab,min_le_left _ _,γ,by dsimp only [γ]; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),rareReturn_closing_colour_choose_blocks,
    closingColour_incident_upper_eventually (M := M) hδ] with L hL hK hSoft
  intro B g hg hBand opening hOpening b σ E r v
  obtain ⟨K₀,K₁,hK₀,hK₁,hNest,hLower,hUpper⟩ := hK
  let h (K : ℕ) := 6/(2 : ℝ)^(K*K)
  let θ (K : ℕ) := (2 : ℝ)^(K*K)/(4*w.C₁)
  let P₀ := ((relativeEntry_countBandNumber {k : Space3 | ‖k‖ ∈ Ioi (h K₀)}
    (measurableSet_Ioi.preimage continuous_norm.measurable)).spectral S).P (Iio 1)
  let P₁ := ((relativeEntry_countBandNumber {k : Space3 | ‖k‖ ∈ Ioi (h K₁)}
    (measurableSet_Ioi.preimage continuous_norm.measurable)).spectral S).P (Iio 1)
  have hθ (K : ℕ) : 0 ≤ θ K := by dsimp only [θ]; positivity
  have hStep (K : ℕ) : 2*θ K*(2*w.C₁/(2 : ℝ)^(K*K)) ≤ 1 := by
    dsimp only [θ]
    have hPow : 0 < (2 : ℝ)^(K*K) := by positivity
    apply le_of_eq
    (field_simp; ring)
  have hGap₀ := rareReturn_closing_colour_radial_gap w hd 0 K₀ hK₀
  have hGap₁ := rareReturn_closing_colour_radial_gap w hd 1 K₁ hK₁
  have hP₀ : P₀ v = v ∧ E.P (Iic d) v = v := rareReturn_closing_colour_incident_vacuum
    A S B hδ hM hL hg hBand hOpening (hSoft.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hUpper)) b σ d
  have hSub : {k : Space3 | ‖k‖ ∈ Ioi (h K₁)} ⊆ {k : Space3 | ‖k‖ ∈ Ioi (h K₀)} := by
    intro k hk
    have hRadius : h K₀ ≤ h K₁ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hNest hNest))
    exact hRadius.trans_lt hk
  have hPres : ∀ v : H.E, P₀ (V 0 1 v) = V 0 1 (P₀ v) := fun v =>
    (rareReturn_closing_colour_soft_window C R ρ w S 0 K₀ measurableSet_Ioi
      (U 0) (W 0) (V 0) hGap₀.1 hGap₀.2 (hU 0) (hW 0) (hV 0)).1 1 v
  have hqEq : Real.exp (-(|(1 : ℝ)/c.hbar| * (Q*P))) = q :=
    by rw [abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ)/c.hbar)]
  have hLow₀ : L^(1/16 : ℝ) ≤ (2 : ℝ)^(K₀*K₀) := hLower.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hNest hNest))
  have hExp (K : ℕ) (hK : L^(1/16 : ℝ) ≤ (2 : ℝ)^(K*K)) :
      Real.exp (-(θ K)*d) ≤ Real.exp (-γ*L^(1/16 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hn : L^(1/16 : ℝ)/(4*w.C₁) ≤ θ K :=
      div_le_div_of_nonneg_right hK (by positivity)
    have hn' := mul_le_mul_of_nonneg_right hn hd₀.le
    dsimp only [γ]
    linarith only [hn',show L^(1/16 : ℝ)/(4*w.C₁)*d = d/(4*w.C₁)*L^(1/16 : ℝ) by ring]
  let ε := Real.exp (-γ*L^(1/16 : ℝ))
  have h₀ (u : H.E) (hu : P₀ u = u) (he : E.P (Iic d) u = u) :
      ‖E.P (Ioi a) (V 0 1 u)‖ ≤ ε*‖u‖ := by
    have ht := hTail S 0 K₀ (B := Ioi (h K₀)) measurableSet_Ioi (U 0) (W 0) (V 0)
      hGap₀.1 hGap₀.2 (hU 0) (hW 0) (hV 0) hP.le (fun n _ _ => hPrice n)
      (b := a) (hθ K₀) (hStep K₀) 1 u hu he
    change ‖E.P (Ioi a) (V 0 1 u)‖ ≤ _ at ht
    rw [hqEq] at ht
    have hε₀ : Real.exp (θ K₀*d - (θ K₀*q)*a) ≤ Real.exp (-(θ K₀)*d) := by
      apply Real.exp_le_exp.mpr
      have hSpread := mul_le_mul_of_nonneg_left hdHalf (hθ K₀)
      linarith only [hSpread, show θ K₀*(q*a/2) = (θ K₀*q)*a/2 by ring]
    exact ht.trans (mul_le_mul_of_nonneg_right (hε₀.trans (hExp K₀ hLow₀)) (norm_nonneg _))
  have h₁ (u : H.E) (hu : P₁ u = u) (he : E.P (Iic a) u = u) :
      ‖E.P (Ioi b₀) (V 1 1 u)‖ ≤ ε*‖u‖ := by
    have ht := hTail S 1 K₁ (B := Ioi (h K₁)) measurableSet_Ioi (U 1) (W 1) (V 1)
      hGap₁.1 hGap₁.2 (hU 1) (hW 1) (hV 1) hP.le (fun n _ _ => hPrice n)
      (b := b₀) (hθ K₁) (hStep K₁) 1 u hu he
    change ‖E.P (Ioi b₀) (V 1 1 u)‖ ≤ _ at ht
    rw [hqEq,show θ K₁*a - (θ K₁*q)*b₀ = -(θ K₁)*a by dsimp only [a]; ring] at ht
    have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hda (neg_nonpos.mpr (hθ K₁)))
    exact ht.trans (mul_le_mul_of_nonneg_right (hle.trans (hExp K₁ hLower)) (norm_nonneg _))
  have hJoin := rareReturn_closing_colour_join S c.hbar
    (measurableSet_Ioi.preimage continuous_norm.measurable)
    (measurableSet_Ioi.preimage continuous_norm.measurable) hSub (V 0 1) (V 1 1)
    (Real.exp_nonneg _) hPres h₀ h₁ v hP₀.2
  change _ ≤ (ε+ε)*‖P₀ v‖+‖v-P₀ v‖ at hJoin
  rw [hP₀.1,sub_self,norm_zero,add_zero,← two_mul] at hJoin
  exact hJoin

end QG.Scalar.Fields
