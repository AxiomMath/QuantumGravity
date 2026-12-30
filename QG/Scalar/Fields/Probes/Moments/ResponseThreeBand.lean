import QG.Scalar.Fields.Probes.Moments.ResponseOneSided
import QG.Scalar.Fields.Probes.Moments.ResponseMiddleBand

/-! The exact incident spectral decomposition of the physical residual. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open private boundedAdd from QG.Spectral.Continuous
open private responseSlope_linear from QG.Scalar.Fields.Probes.Moments.ResponseOperators

variable {c : Constants} {x : Realized c}

private theorem response_projection_supported (A : Spectrum x.H) {F : Set ℝ}
    (hF : MeasurableSet F) (v : x.H.E) : ∀ᵐ r ∂A.law (A.P F v), r ∈ F := by
  change F ∈ ae (A.law (A.P F v))
  rw [mem_ae_iff, lawZero A hF.compl]
  change (A.P Fᶜ * A.P F) v = 0
  rw [← A.inter _ _ hF.compl hF, compl_inter_self]
  exact (lawZero A MeasurableSet.empty v).mp measure_empty

private theorem response_projection_contract (A : Spectrum x.H) {F : Set ℝ}
    (hF : MeasurableSet F) (v : x.H.E) : ‖A.P F v‖ ≤ ‖v‖ := by
  rw [← boundedInd A hF, ← one_mul ‖v‖]
  exact (A.bounded (ind F)).le_of_opNorm_le (boundedNorm A (indBB hF) zero_le_one
    (fun r => by by_cases hr : r ∈ F <;> simp [ind, hr])) v

private theorem response_projection_three (A : Spectrum x.H) {R L : ℝ} (hRL : R ≤ L)
    (v : x.H.E) : A.P (Iic R) v + A.P (Ioc R L) v + A.P (Ioi L) v = v := by
  have hSum : ind (Iic R) + ind (Ioc R L) + ind (Ioi L) = (1 : ℝ → ℂ) := by
    ext r
    by_cases hR : r ≤ R
    · have hL := hR.trans hRL
      simp [ind, hR, hL, not_lt_of_ge hR, not_lt_of_ge hL]
    · by_cases hL : r ≤ L
      · simp [ind, hR, hL, lt_of_not_ge hR, not_lt_of_ge hL]
      · simp [ind, hR, hL, lt_of_not_ge hL]
  let h₁ := indBB (measurableSet_Iic (a := R))
  let h₂ := indBB (measurableSet_Ioc (a := R) (b := L))
  let h₃ := indBB (measurableSet_Ioi (a := L))
  rw [← boundedInd A measurableSet_Iic, ← boundedInd A measurableSet_Ioc,
    ← boundedInd A measurableSet_Ioi, ← boundedAdd A h₁ h₂, ← boundedAdd A (bbAdd h₁ h₂) h₃,
    hSum, boundedOne]

private theorem response_power_high_tail (A : Spectrum x.H)
    {p L : ℝ} (hp : 46 / 15 ≤ p) (hL : 0 ≤ L) {v z : x.H.E}
    (hBand : ∀ᵐ r ∂A.law v, r ∈ Ioi L) (hz : Graph (A.power p) v z) :
    A.graphBound (46 / 15) v ((1 + L) ^ (46 / 15 - p) * ‖z‖) := by
  apply graphOfDomination (powerMeas (46 / 15)) (powerMeas p) hz (by positivity)
  filter_upwards [hBand] with r hr
  have hR : L ≤ r := (mem_Ioi.mp hr).le
  have hr₀ := hL.trans hR
  have hBase : 0 < 1 + r := by positivity
  have hExp : (0 : ℝ) ≥ 46 / 15 - p := sub_nonpos.mpr hp
  simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hBase.le _)]
  calc
    (1 + r) ^ (46 / 15 : ℝ) = (1 + r) ^ (46 / 15 - p) * (1 + r) ^ p := by
      rw [← Real.rpow_add hBase, sub_add_cancel]
    _ ≤ (1 + L) ^ (46 / 15 - p) * (1 + r) ^ p := by
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) hExp) (by positivity)

private theorem response_residual_add (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b : ℝ} (hD : SlopeAt w s L (D L))
    {v z : x.H.E} (hv : v ∈ (x.F.energy.power (23 / 15)).domain)
    (hz : z ∈ (x.F.energy.power (23 / 15)).domain) :
    Canonical.residual w e s D L b (v + z) =
      Canonical.residual w e s D L b v + Canonical.residual w e s D L b z := by
  simp only [Canonical.residual, map_add, (responseSlope_linear w s (D L) hD).1 _ _ hv hz,
    smul_add, smul_sub]
  abel

/-- Combine the three physical incident-band estimates at the endpoint
order. The high part gains the extra inverse energy power above that order. -/
theorem response_threeBand_bound (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b R p C₁ C₂ C₃ : ℝ}
    (hL : 0 ≤ L) (hRL : R ≤ L) (hp : 46 / 15 ≤ p) (hD : SlopeAt w s L (D L))
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (h₁ : ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ∈ Iic R) →
      Graph (x.F.energy.power (46 / 15)) v z → ‖Canonical.residual w e s D L b v‖ ≤ C₁ * ‖z‖)
    (h₂ : ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc R L) →
      Graph (x.F.energy.power (46 / 15)) v z → ‖Canonical.residual w e s D L b v‖ ≤ C₂ * ‖z‖)
    (h₃ : ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioi L) →
      Graph (x.F.energy.power (46 / 15)) v z → ‖Canonical.residual w e s D L b v‖ ≤ C₃ * ‖z‖)
    {v z : x.H.E} (hz : Graph (x.F.energy.power p) v z) :
    ‖Canonical.residual w e s D L b v‖ ≤
      (C₁ + C₂) * ‖z‖ + C₃ * (1 + L) ^ (46 / 15 - p) * ‖x.F.energy.P (Ioi L) z‖ := by
  let A := x.F.energy
  let T := Canonical.residual w e s D L b
  let v₁ := A.P (Iic R) v
  let v₂ := A.P (Ioc R L) v
  let v₃ := A.P (Ioi L) v
  have hA : A.nonnegative := (Boson.freeOrbit x.F c.quantum).positive
  have hST₁ : ∀ᵐ r ∂A.law v₁, r ∈ Iic R := response_projection_supported A measurableSet_Iic v
  have hST₂ : ∀ᵐ r ∂A.law v₂, r ∈ Ioc R L := response_projection_supported A measurableSet_Ioc v
  have hST₃ : ∀ᵐ r ∂A.law v₃, r ∈ Ioi L := response_projection_supported A measurableSet_Ioi v
  obtain ⟨z₁, hg₁, hn₁⟩ := powerMono hA hp (projectionGraph measurableSet_Iic (powerMeas p) hz)
  obtain ⟨z₂, hg₂, hn₂⟩ := powerMono hA hp (projectionGraph measurableSet_Ioc (powerMeas p) hz)
  obtain ⟨z₃, hg₃, hn₃⟩ := response_power_high_tail A hp hL hST₃
    (projectionGraph measurableSet_Ioi (powerMeas p) hz)
  have hn₁' := (h₁ v₁ z₁ hST₁ hg₁).trans (mul_le_mul_of_nonneg_left
    (hn₁.trans (response_projection_contract A measurableSet_Iic z)) hC₁)
  have hn₂' := (h₂ v₂ z₂ hST₂ hg₂).trans (mul_le_mul_of_nonneg_left
    (hn₂.trans (response_projection_contract A measurableSet_Ioc z)) hC₂)
  have hn₃' := (h₃ v₃ z₃ hST₃ hg₃).trans (mul_le_mul_of_nonneg_left hn₃ hC₃)
  have hSlopeDom : (A.power (46 / 15)).domain ≤ (A.power (23 / 15)).domain :=
    powerDomainAnti hA (by norm_num)
  have hDom₁ : v₁ ∈ (A.power (23 / 15)).domain := hSlopeDom hg₁.choose
  have hDom₂ : v₂ ∈ (A.power (23 / 15)).domain := hSlopeDom hg₂.choose
  have hDom₃ : v₃ ∈ (A.power (23 / 15)).domain := hSlopeDom hg₃.choose
  have hAdd := response_residual_add w e s D (b := b) hD
    ((A.power (23 / 15)).domain.add_mem hDom₁ hDom₂) hDom₃
  rw [response_residual_add w e s D hD hDom₁ hDom₂] at hAdd
  change ‖T v‖ ≤ _
  calc
    ‖T v‖ = ‖T v₁ + T v₂ + T v₃‖ := by
      have hSum : v₁ + v₂ + v₃ = v := response_projection_three A hRL v
      rw [← hSum]
      exact congrArg norm hAdd
    _ ≤ (‖T v₁‖ + ‖T v₂‖) + ‖T v₃‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ C₁ * ‖z‖ + C₂ * ‖z‖ + C₃ * ((1 + L) ^ (46 / 15 - p) * ‖A.P (Ioi L) z‖) :=
      add_le_add (add_le_add hn₁' hn₂') hn₃'
    _ = _ := by ring

/-- The centered second variation of the actual marked form along a
signed strength segment, measured against its prescribed scalar coefficient. -/
def ResponseSecondFormBound (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (L b : ℝ) (a v : x.H.E) (M : ℝ) : Prop :=
  let F (r : ℝ) := ⟪a, quantumResponse w s L r v⟫_ℂ
  ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (b * t) ∧ ∃ y : ℂ,
    HasDerivAt (deriv F) y (b * t) ∧
    ‖y - (iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2) * (2 * ⟪a,v⟫_ℂ)‖ ≤ M

private theorem response_norm_of_form {v : x.H.E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a : x.H.E, ‖⟪a,v⟫_ℂ‖ ≤ ‖a‖ * M) : ‖v‖ ≤ M := by
  by_cases hv : v = 0
  · simpa [hv] using hM
  have hl := h v
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm] at hl
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hv)).mp hl

/-- At either strength scale, the middle band contributes `L^(-13/50)`
and the high band receives the extra power at `p > 46/15`. The two
laboratory slope estimates are used only when `1/L ≤ |b|`. For smaller
strengths the physical second forms are integrated on the signed segment. -/
theorem response_threeBand_physical_bound (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (S : Boson.Sectors x.H) (hF : x.F = S.fock c.hbar)
    (D : ℝ → x.H.E → x.H.E) {L b p q₁ q₂ C₀ C₁ C₂ M₁ M₂ : ℝ}
    (hL : 1 ≤ L) (hb : b ≠ 0) (hp : 46 / 15 ≤ p) (hD : SlopeAt w s L (D L))
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq₂' : q₂ ≤ 46 / 15)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hLow : ∀ v z : x.H.E, (∀ᵐ r ∂x.F.energy.law v, r ≤ L ^ (9 / 10 : ℝ)) →
      Graph (x.F.energy.power (46 / 15)) v z →
      ‖Canonical.residual w e s D L b v‖ ≤ C₀ * ‖z‖)
    (hSlope₁ : 1 / L ≤ |b| → ∀ v y : x.H.E,
      (∀ᵐ r ∂x.F.energy.law v, r ≤ L) → v ∈ (x.F.energy.power (23 / 15)).domain →
      Graph (x.F.energy.power q₁) (x.F.scaling L v) y → ‖D L v‖ ≤ C₁ * L ^ (3 / 2 : ℝ) * ‖y‖)
    (hSlope₂ : 1 / L ≤ |b| → ∀ v y : x.H.E,
      (∀ᵐ r ∂x.F.energy.law v, L ≤ r) → v ∈ (x.F.energy.power (23 / 15)).domain →
      Graph (x.F.energy.power q₂) (x.F.scaling L v) y → ‖D L v‖ ≤ C₂ * L ^ (23 / 15 : ℝ) * ‖y‖)
    (hSecond₁ : |b| < 1 / L → ∀ a v z : x.H.E,
      (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc (L ^ (9 / 10 : ℝ)) L) →
      Graph (x.F.energy.power (46 / 15)) v z →
      ResponseSecondFormBound w e s L b a v (M₁ * L ^ (5 / 2 : ℝ) * ‖a‖ * ‖v‖))
    (hSecond₂ : |b| < 1 / L → ∀ a v z : x.H.E,
      (∀ᵐ r ∂x.F.energy.law v, L < r) → Graph (x.F.energy.power (46 / 15)) v z →
      ResponseSecondFormBound w e s L b a v (M₂ * ‖a‖ * ‖z‖))
    {v z : x.H.E} (hz : Graph (x.F.energy.power p) v z) :
    let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
    ‖Canonical.residual w e s D L b v‖ ≤
      (C₀ + (2 + C₁ * 2 ^ q₁ + ‖k‖ + M₁) * L ^ (-(13 / 50) : ℝ)) * ‖z‖ +
        (2 + C₂ * 2 ^ q₂ + ‖k‖ + M₂) * (1 + L) ^ (46 / 15 - p) *
          ‖x.F.energy.P (Ioi L) z‖ := by
  classical
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let Cmid := (2 + C₁ * 2 ^ q₁ + ‖k‖ + M₁) * L ^ (-(13 / 50) : ℝ)
  let Chigh := 2 + C₂ * 2 ^ q₂ + ‖k‖ + M₂
  have hLp := zero_lt_one.trans_le hL
  have hMid : 0 ≤ Cmid := by unfold Cmid; positivity
  have hHigh : 0 ≤ Chigh := by unfold Chigh; positivity
  have hRL : L ^ (9 / 10 : ℝ) ≤ L := by
    conv_rhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  exact response_threeBand_bound w e s D hLp.le hRL hp hD hC₀ hMid hHigh hLow
    (fun v z hBand hg => by
      apply response_norm_of_form (mul_nonneg hMid (norm_nonneg z))
      intro a
      rcases lt_or_ge |b| (1 / L) with hlt | hge
      · have hs := hSecond₁ hlt a v z hBand hg
        have h := response_middleBand_small_residual w e s D hL hb hM₁ hD a
          (hBand.mono fun _ hr => (mem_Ioc.mp hr).1.le) hg
          (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2)
        refine h.trans ?_
        dsimp [Cmid]
        calc
          _ = ‖a‖ * (M₁ * L ^ (-(13 / 50) : ℝ) * ‖z‖) := by ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left (by positivity)) (by positivity)) (norm_nonneg z)
      · let D' (l : ℝ) (u : x.H.E) := if ∀ᵐ r ∂x.F.energy.law u, r ≤ L then D l u else 0
        have hD' (u y : x.H.E) (hu : u ∈ (x.F.energy.power (23 / 15)).domain)
            (hy : Graph (x.F.energy.power q₁) (x.F.scaling L u) y) :
            ‖D' L u‖ ≤ C₁ * L ^ (3 / 2 : ℝ) * ‖y‖ := by
          by_cases hSup : ∀ᵐ r ∂x.F.energy.law u, r ≤ L
          · simpa only [D', ite_eq_left hSup] using hSlope₁ hge u y hSup hu hy
          · simp only [D', ite_eq_right hSup, norm_zero]
            positivity
        have hSup := hBand.mono fun _ hr => (mem_Ioc.mp hr).2
        have h := response_middleBand_large_residual w e s S hF D' hL hge hq₁ hC₁ hD'
          (hBand.mono fun _ hr => ⟨(mem_Ioc.mp hr).1.le, (mem_Ioc.mp hr).2⟩) hg a
        simp only [Canonical.residual, D', ite_eq_left hSup] at h ⊢
        refine h.trans ?_
        change _ ≤ ‖a‖ * (Cmid * ‖z‖)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM₁) (by positivity))
          (norm_nonneg z)) (norm_nonneg a))
    (fun v z hBand hg => by
      apply response_norm_of_form (mul_nonneg hHigh (norm_nonneg z))
      intro a
      rcases lt_or_ge |b| (1 / L) with hlt | hge
      · have hDom := powerDomainAnti (Boson.freeOrbit x.F c.quantum).positive
          (by norm_num : (23 / 15 : ℝ) ≤ 46 / 15) hg.choose
        have hs := hSecond₂ hlt a v z hBand hg
        have h := response_residual_of_centered_second_form w e s D hb hD a v hDom
          (fun t ht => (hs t ht).1) (fun t ht => (hs t ht).2)
        refine h.trans ?_
        dsimp [Chigh]
        calc
          _ = ‖a‖ * (M₂ * ‖z‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (by positivity)) (norm_nonneg z)) (norm_nonneg a)
      · let D' (l : ℝ) (u : x.H.E) := if ∀ᵐ r ∂x.F.energy.law u, L ≤ r then D l u else 0
        have hD' (u y : x.H.E) (hu : u ∈ (x.F.energy.power (23 / 15)).domain)
            (hy : Graph (x.F.energy.power q₂) (x.F.scaling L u) y) :
            ‖D' L u‖ ≤ C₂ * L ^ (23 / 15 : ℝ) * ‖y‖ := by
          by_cases hSup : ∀ᵐ r ∂x.F.energy.law u, L ≤ r
          · simpa only [D', ite_eq_left hSup] using hSlope₂ hge u y hSup hu hy
          · simp only [D', ite_eq_right hSup, norm_zero]
            positivity
        have hSup := hBand.mono fun _ hr => (mem_Ioi.mp hr).le
        have h := response_highBand_residual w e s S hF D' (p := 46 / 15) hL hge
          (by norm_num) hq₂ hq₂' hC₂ hD'
          hSup hg a
        simp only [Canonical.residual, D', ite_eq_left hSup] at h ⊢
        refine h.trans ?_
        change _ ≤ ‖a‖ * (Chigh * ‖z‖)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)) (norm_nonneg a)
        calc
          _ ≤ 2 * 1 + C₂ * 2 ^ q₂ * 1 + ‖k‖ * 1 := by
            gcongr <;> exact Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
          _ ≤ Chigh := by simpa only [Chigh, mul_one] using
            (le_add_of_nonneg_right (a := 2 + C₂ * 2 ^ q₂ + ‖k‖) hM₂)) hz

end QG.Scalar.Fields
