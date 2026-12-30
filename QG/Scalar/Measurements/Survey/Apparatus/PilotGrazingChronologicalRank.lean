import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCenterDerivative
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingHamilton

/-! Quantitative rank of the early weighted chronological grazing rows. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology Interval InnerProductSpace

namespace QG.Scalar.Laboratory.PilotGrazingChronologicalRank

open ScalarModel ScalarModel.Null Canonical Canonical.Stations PilotGrazingCenterDerivative
open Canonical.StationSources
open NativePilotAdmission (pilotRadialCone grazingUnitRadius)
open ScalarModel.Stations (Record)
open private grazing_bump_integrable from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCenterDerivative
open private installed_grazing_pair from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPhaseHessian

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- Determinant in the actual parameter coordinates, strength then shape. -/
def rowDet (u v : Param) : ℝ := u.1 * v.2 - u.2 * v.1

/-- A real row evaluated on a direction of the actual two-parameter prior. -/
def rowApply (u a : Param) : ℝ := u.1 * a.1 + u.2 * a.2

/-- Differentiate the incoming speed at fixed coordinates before taking
the value on the face of the specified prior member. -/
def incomingSensitivity (v V : Param → ℝ → ℝ → ℝ) (R : Param → ℝ → ℝ)
    (β : Param) (t : ℝ) : Param :=
  let D := fderiv ℝ (fun θ => v θ t (R β t) + V θ t (R β t)) β
  (D (1,0), D (0,1))

theorem incomingSensitivity_apply (v V : Param → ℝ → ℝ → ℝ) (R : Param → ℝ → ℝ)
    (β : Param) (t : ℝ) (a : Param) :
    rowApply (incomingSensitivity v V R β t) a =
      fderiv ℝ (fun θ => v θ t (R β t) + V θ t (R β t)) β a := by
  let D := fderiv ℝ (fun θ => v θ t (R β t) + V θ t (R β t)) β
  have he : a = a.1 • ((1,0) : Param) + a.2 • ((0,1) : Param) := by
    ext <;> simp
  change D (1,0) * a.1 + D (0,1) * a.2 = D a
  conv_rhs => rw [he]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- At the inward radial generator the differentiated full cone symbol
is the actual sensitivity row times the positive momentum modulus. -/
theorem incomingSensitivity_of_radial_cone {g : Param → Metric4}
    {v V : Param → ℝ → ℝ → ℝ} {R : Param → ℝ → ℝ}
    {β : Param} {t : ℝ} {y p : Space3} (hy : ‖y‖ = R β t)
    (hp : ⟪grazingUnitRadius y,p⟫_ℝ = -‖p‖)
    (hg : ∀ᶠ θ in 𝓝 β, ScalarModel.Stations.coneFrequency (g θ) t y p =
      pilotRadialCone (v θ) (V θ) t y p)
    (hD : DifferentiableAt ℝ (fun θ => v θ t (R β t) + V θ t (R β t)) β) (a : Param) :
    fderiv ℝ (fun θ => ScalarModel.Stations.coneFrequency (g θ) t y p) β a =
      ‖p‖ * rowApply (incomingSensitivity v V R β t) a := by
  have h : (fun θ => ScalarModel.Stations.coneFrequency (g θ) t y p) =ᶠ[𝓝 β]
      (fun θ => ‖p‖ * (v θ t (R β t) + V θ t (R β t))) := by
    filter_upwards [hg] with θ hθ
    rw [hθ, pilotRadialCone, hy, hp]
    ring
  rw [h.fderiv_eq, fderiv_const_mul hD, incomingSensitivity_apply]
  rfl

/-- The leading strength/shape determinant in the rim calculation.
The first time jet includes both the shift and the motion of evaluation. -/
theorem rim_leading_speed_det (x A Ac Ar Arc : ℝ) :
    rowDet (-10 * A, -10 * x * Ac) ((6+10) * Ar, (6+10) * x * Arc) =
      -160 * x * (A * Arc - Ac * Ar) := by
  unfold rowDet
  ring

/-- A selected initial-jet remainder of order strength squared keeps
the strict signed Newton determinant on the same prior. -/
theorem rim_speed_jet_margin {x G σ C : ℝ} {u v : Param}
    (hσ : |σ| = 1) (hG : σ * G = -|G|)
    (hErr : |rowDet u v - (-160 * x * G)| ≤ C * x^2) :
    160 * x * |G| - C * x^2 ≤ σ * rowDet u v := by
  have he : σ * (-160 * x * G) = 160 * x * |G| := by
    calc
      _ = (-160 * x) * (σ * G) := by ring
      _ = _ := by rw [hG]; ring
  have habs : |σ * (rowDet u v - (-160 * x * G))| ≤ C * x^2 := by
    rwa [abs_mul, hσ, one_mul]
  rw [mul_sub, he, abs_le] at habs
  linarith only [habs.1]

/-- The determinant of the exact Newton core polynomial and its radial
derivative, with the completion held fixed in the shape derivative. -/
def rimNewtonCoreDet (a ac c b : ℝ) : ℝ :=
  let A := a - b^2/6 + c*b^4/10 - c^2*b^6/42
  let Ac := ac + b^4/10 - c*b^6/21
  let Ar := -b/3 + 2*c*b^3/5 - c^2*b^5/7
  let Arc := 2*b^3/5 - 2*c*b^5/7
  A * Arc - Ac * Ar

private theorem half_abs_near_zero {g : ℝ → ℝ} (hc : ContinuousAt g 0) (h : 0 < |g 0|) :
    ∃ ε > 0, ∀ b ∈ Ioo 0 ε, |g 0| / 2 ≤ |g b| := by
  have hn : g ⁻¹' {x | |g 0| / 2 < |x|} ∈ 𝓝 (0 : ℝ) :=
    hc ((isOpen_Ioi.preimage continuous_abs).mem_nhds (by
      change |g 0| / 2 < |g 0|
      linarith))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε,hε,fun b hb => ?_⟩
  have hb' : b ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hb.1]
    exact hb.2
  exact le_of_lt (hsub hb')

/-- Quantitative small-radius alternatives for the Newton core. The
cubic coefficient remains positive when the central shape derivative vanishes. -/
theorem rimNewtonCoreDet_lower {a ac c : ℝ} (ha : 0 < a) :
    ∃ ε > 0, ∀ b ∈ Ioo 0 ε,
      (if ac = 0 then a/5*b^3 else |ac|/6*b) ≤ |rimNewtonCoreDet a ac c b| := by
  let A (b : ℝ) := a - b^2/6 + c*b^4/10 - c^2*b^6/42
  let Ac (b : ℝ) := ac + b^4/10 - c*b^6/21
  let Ar (b : ℝ) := -1/3 + 2*c*b^2/5 - c^2*b^4/7
  let Arc (b : ℝ) := 2/5 - 2*c*b^2/7
  by_cases hac : ac = 0
  · let g (b : ℝ) := A b * Arc b - b^2 * (1/10 - c*b^2/21) * Ar b
    have h0 : g 0 = 2*a/5 := by norm_num [g,A,Arc]; ring
    have hc : Continuous g := by unfold g A Arc Ar; fun_prop
    obtain ⟨ε,hε,hnear⟩ := half_abs_near_zero hc.continuousAt (by rw [h0]; positivity)
    refine ⟨ε,hε,fun b hb => ?_⟩
    have he : rimNewtonCoreDet a ac c b = b^3 * g b := by
      unfold rimNewtonCoreDet g A Arc Ar
      rw [hac]
      ring
    have hlow := hnear b hb
    rw [h0, abs_of_pos (by positivity : 0 < 2*a/5)] at hlow
    rw [ite_eq_left hac, he, abs_mul, abs_of_pos (pow_pos hb.1 3)]
    calc
      _ = b^3 * ((2*a/5)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (pow_nonneg hb.1.le 3)
  · let g (b : ℝ) := A b * b^2 * Arc b - Ac b * Ar b
    have h0 : g 0 = ac/3 := by norm_num [g,A,Ac,Ar]; ring
    have hc : Continuous g := by unfold g A Ac Ar Arc; fun_prop
    obtain ⟨ε,hε,hnear⟩ := half_abs_near_zero hc.continuousAt (by
      rw [h0, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      exact div_pos (abs_pos.mpr hac) (by norm_num))
    refine ⟨ε,hε,fun b hb => ?_⟩
    have he : rimNewtonCoreDet a ac c b = b * g b := by unfold rimNewtonCoreDet g A Ac Ar Arc; ring
    have hlow := hnear b hb
    rw [h0, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)] at hlow
    rw [ite_eq_right hac, he, abs_mul, abs_of_pos hb.1]
    calc
      _ = b * ((|ac|/3)/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hb.1.le

/-- A strict signed jet margin at zero persists for two independent dates,
uniformly over the entire compact prior. -/
theorem early_uniform_orientation {U : Set Param} (hU : IsCompact U)
    {D D' : Param → ℝ → Param} {σ γ T : ℝ} (hT : 0 < T)
    (hCont : ContinuousOn
      (fun q : Param × Param => σ * rowDet (D q.1 q.2.1) (D' q.1 q.2.2))
      (U ×ˢ Metric.ball (0 : Param) T))
    (hJet : ∀ β ∈ U, γ < σ * rowDet (D β 0) (D' β 0)) :
    ∃ τ > 0, τ ≤ T ∧ ∀ β ∈ U, ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ,
      γ ≤ σ * rowDet (D β s) (D' β t) := by
  let W := Metric.ball (0 : Param) T
  let f (q : Param × Param) := σ * rowDet (D q.1 q.2.1) (D' q.1 q.2.2)
  have hn : f ⁻¹' Ioi γ ∈ 𝓝ˢ[U ×ˢ W] (U ×ˢ ({0} : Set Param)) := by
    have hO : Ioi γ ∈ 𝓝ˢ (Ioi γ) := isOpen_Ioi.mem_nhdsSet.mpr Subset.rfl
    apply nhdsSetWithin_mono_left (s' := (U ×ˢ W) ∩ f ⁻¹' Ioi γ) _
      (hCont.preimage_mem_nhdsSetWithin_of_mem_nhdsSet hO)
    intro q hq
    have hq₀ : q.2 = 0 := hq.2
    exact ⟨⟨hq.1, by rw [hq₀]; exact Metric.mem_ball_self hT⟩,
      by simpa [f, hq₀] using hJet q.1 hq.1⟩
  obtain ⟨V, hV, hf⟩ := generalized_tube_lemma_right hU isCompact_singleton hn
  have hV' : V ∈ 𝓝 (0 : Param) := by
    rwa [nhdsSetWithin_singleton, nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hT)] at hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV'
  let τ := min T (ε / 2)
  have hτ := lt_min hT (half_pos hε)
  refine ⟨τ, hτ, min_le_left _ _, fun β hβ s hs t ht => ?_⟩
  have ht' : (s,t) ∈ Metric.ball (0 : Param) ε := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_of_nonneg hs.1,
      Real.norm_of_nonneg ht.1]
    exact (max_le hs.2 ht.2).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))
  have hr : (β,s,t) ∈ f ⁻¹' Ioi γ := hf ⟨hβ, hεV ht'⟩
  exact le_of_lt hr

/-- The signed determinant of two time samples has a lower bound
proportional to their chronological separation. -/
theorem signed_rowDet_of_derivative {D D' : ℝ → Param} {s t σ γ : ℝ} (hst : s ≤ t)
    (hD : ∀ q ∈ Icc s t, HasDerivAt D (D' q) q) (hc : ContinuousOn D' (Icc s t))
    (h : ∀ q ∈ Icc s t, γ ≤ σ * rowDet (D s) (D' q)) :
    γ * (t-s) ≤ σ * rowDet (D s) (D t) := by
  let f (q : ℝ) := σ * rowDet (D s) (D q)
  let g (q : ℝ) := σ * rowDet (D s) (D' q)
  have hd (q : ℝ) (hq : q ∈ Icc s t) : HasDerivAt f (g q) q := by
    have h₁ : HasDerivAt (fun x => (D x).1) (D' q).1 q := (hD q hq).fst
    have h₂ : HasDerivAt (fun x => (D x).2) (D' q).2 q := (hD q hq).snd
    unfold f g rowDet
    exact ((h₂.const_mul (D s).1).sub (h₁.const_mul (D s).2)).const_mul σ
  have hg : IntervalIntegrable g volume s t := (by
    rw [uIcc_of_le hst]
    unfold g rowDet
    fun_prop : ContinuousOn g (uIcc s t)).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun q hq => hd q (by simpa only [uIcc_of_le hst] using hq)) hg
  have hf₀ : f s = 0 := by unfold f rowDet; ring
  rw [hf₀, sub_zero] at hFTC
  change γ * (t-s) ≤ f t
  rw [← hFTC]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm γ (t-s)] using
    intervalIntegral.integral_mono_on hst (intervalIntegrable_const (c := γ)) hg h

private theorem rowDet_integrals {I J : Set ℝ} {F G : ℝ → Param}
    (hF : IntegrableOn F I) (hG : IntegrableOn G J) :
    rowDet (∫ s in I, F s) (∫ t in J, G t) =
      ∫ s in I, ∫ t in J, rowDet (F s) (G t) := by
  have h (s : ℝ) : (∫ t in J, rowDet (F s) (G t)) =
      (F s).1 * (∫ t in J, (G t).2) - (F s).2 * (∫ t in J, (G t).1) := by
    unfold rowDet
    rw [integral_sub (hG.snd.const_mul _) (hG.fst.const_mul _),
      integral_const_mul, integral_const_mul]
  simp_rw [h]
  rw [integral_sub (hF.fst.mul_const _) (hF.snd.mul_const _),
    integral_mul_const, integral_mul_const]
  unfold rowDet
  rw [fst_integral hF, snd_integral hF, fst_integral hG, snd_integral hG]

/-- Positive chronological weights retain a signed determinant, with
the actual masses of the two weights and the time gap. -/
theorem weighted_chronological_det {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    {D : ℝ → Param} {w₀ w₁ : ℝ → ℝ} {σ d : ℝ}
    (hw₀ : IntegrableOn w₀ I) (hw₁ : IntegrableOn w₁ J)
    (hp₀ : ∀ s ∈ I, 0 ≤ w₀ s) (hp₁ : ∀ t ∈ J, 0 ≤ w₁ t)
    (hF : IntegrableOn (fun s => w₀ s • D s) I)
    (hG : IntegrableOn (fun t => w₁ t • D t) J)
    (h : ∀ s ∈ I, ∀ t ∈ J, d ≤ σ * rowDet (D s) (D t)) :
    d * (∫ s in I, w₀ s) * (∫ t in J, w₁ t) ≤
      σ * rowDet (∫ s in I, w₀ s • D s) (∫ t in J, w₁ t • D t) := by
  let F (s : ℝ) := w₀ s • D s
  let G (t : ℝ) := w₁ t • D t
  let k (s t : ℝ) := σ * rowDet (F s) (G t)
  change (d * (∫ s in I, w₀ s) * (∫ t in J, w₁ t)) ≤
    σ * rowDet (∫ s in I, F s) (∫ t in J, G t)
  have he : (σ * ∫ s in I, ∫ t in J, rowDet (F s) (G t)) = ∫ s in I, ∫ t in J, k s t := by
    simp only [k, integral_const_mul]
  rw [rowDet_integrals hF hG, he]
  have hFub (s : ℝ) : (∫ t in J, k s t) = σ * rowDet (F s) (∫ t in J, G t) := by
    unfold k rowDet
    rw [integral_const_mul, integral_sub (hG.snd.const_mul _) (hG.fst.const_mul _),
      integral_const_mul, integral_const_mul, fst_integral hG, snd_integral hG]
  have hQ : IntegrableOn (fun s => ∫ t in J, k s t) I := by
    simp_rw [hFub]
    exact (((hF.fst.mul_const _).sub (hF.snd.mul_const _)).const_mul σ)
  have hR (s : ℝ) : IntegrableOn (k s) J := by
    exact (((hG.snd.const_mul _).sub (hG.fst.const_mul _)).const_mul σ)
  have hm (s : ℝ) (hs : s ∈ I) :
      (d * (∫ t in J, w₁ t)) * w₀ s ≤ ∫ t in J, k s t := by
    have hb : ∀ t ∈ J, (d * w₀ s) * w₁ t ≤ k s t := by
      intro t ht
      have hg := mul_le_mul_of_nonneg_left (h s hs t ht) (mul_nonneg (hp₀ s hs) (hp₁ t ht))
      unfold rowDet at hg
      unfold k F G rowDet
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      convert hg using 1 <;> ring
    have hi := setIntegral_mono_on (hw₁.const_mul (d * w₀ s)) (hR s) hJ hb
    rw [integral_const_mul] at hi
    exact le_trans (le_of_eq (by ring)) hi
  have hi := setIntegral_mono_on (hw₀.const_mul (d * (∫ t in J, w₁ t))) hQ hI hm
  rw [integral_const_mul] at hi
  exact le_trans (le_of_eq (by ring)) hi

/-- A determinant margin gives the required lower bound in the canonical
product max norm, with the sum of row norms in the denominator. -/
theorem row_lower_of_det {u v : Param} {δ B : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hdet : δ ≤ |rowDet u v|) (hrows : ‖u‖ + ‖v‖ ≤ B) (a : Param) :
    δ / B * ‖a‖ ≤ ‖(rowApply u a, rowApply v a)‖ := by
  let b : Param := (rowApply u a, rowApply v a)
  have hA (x : ℝ) : δ * |x| ≤ |rowDet u v| * |x| :=
    mul_le_mul_of_nonneg_right hdet (abs_nonneg _)
  have h₁ : |rowDet u v| * |a.1| ≤ B * ‖b‖ := by
    rw [← abs_mul, show rowDet u v * a.1 = v.2 * b.1 - u.2 * b.2 by
      dsimp only [rowDet, b, rowApply]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hu : |u.2| ≤ ‖u‖ := le_max_right _ _
    have hv : |v.2| ≤ ‖v‖ := le_max_right _ _
    have hb₁ : |b.1| ≤ ‖b‖ := le_max_left _ _
    have hb₂ : |b.2| ≤ ‖b‖ := le_max_right _ _
    calc
      _ ≤ ‖v‖ * ‖b‖ + ‖u‖ * ‖b‖ := add_le_add
        (mul_le_mul hv hb₁ (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hu hb₂ (abs_nonneg _) (norm_nonneg _))
      _ = (‖u‖ + ‖v‖) * ‖b‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrows (norm_nonneg _)
  have h₂ : |rowDet u v| * |a.2| ≤ B * ‖b‖ := by
    rw [← abs_mul, show rowDet u v * a.2 = u.1 * b.2 - v.1 * b.1 by
      dsimp only [rowDet, b, rowApply]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hu : |u.1| ≤ ‖u‖ := le_max_left _ _
    have hv : |v.1| ≤ ‖v‖ := le_max_left _ _
    have hb₁ : |b.1| ≤ ‖b‖ := le_max_left _ _
    have hb₂ : |b.2| ≤ ‖b‖ := le_max_right _ _
    calc
      _ ≤ ‖u‖ * ‖b‖ + ‖v‖ * ‖b‖ := add_le_add
        (mul_le_mul hu hb₂ (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hv hb₁ (abs_nonneg _) (norm_nonneg _))
      _ = (‖u‖ + ‖v‖) * ‖b‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hrows (norm_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hB]
  change δ * max |a.1| |a.2| ≤ _
  rw [mul_max_of_nonneg _ _ hδ.le]
  exact max_le ((hA _).trans (by simpa only [mul_comm B ‖b‖] using h₁))
    ((hA _).trans (by simpa only [mul_comm B ‖b‖] using h₂))

/-- The determinant margin for two ordered read intervals pays directly
for the lower bound required by the canonical grazing chord inverse. -/
theorem weighted_chronological_lower {D D' : ℝ → Param}
    {τ a₀ b₀ a₁ b₁ σ γ m₀ m₁ B : ℝ} {w₀ w₁ : ℝ → ℝ}
    (hσ : |σ| = 1) (hγ : 0 < γ) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hB : 0 < B)
    (gap : b₀ < a₁) (hI : Icc a₀ b₀ ⊆ Icc 0 τ) (hJ : Icc a₁ b₁ ⊆ Icc 0 τ)
    (hD : ∀ q ∈ Icc 0 τ, HasDerivAt D (D' q) q) (hc : ContinuousOn D' (Icc 0 τ))
    (hOrient : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, γ ≤ σ * rowDet (D s) (D' t))
    (hw₀ : IntegrableOn w₀ (Icc a₀ b₀)) (hw₁ : IntegrableOn w₁ (Icc a₁ b₁))
    (hp₀ : ∀ s ∈ Icc a₀ b₀, 0 ≤ w₀ s) (hp₁ : ∀ t ∈ Icc a₁ b₁, 0 ≤ w₁ t)
    (hF : IntegrableOn (fun s => w₀ s • D s) (Icc a₀ b₀))
    (hG : IntegrableOn (fun t => w₁ t • D t) (Icc a₁ b₁))
    (hMass₀ : m₀ ≤ ∫ s in Icc a₀ b₀, w₀ s) (hMass₁ : m₁ ≤ ∫ t in Icc a₁ b₁, w₁ t)
    (hRows : ‖∫ s in Icc a₀ b₀, w₀ s • D s‖ + ‖∫ t in Icc a₁ b₁, w₁ t • D t‖ ≤ B)
    (a : Param) :
    let u := ∫ s in Icc a₀ b₀, w₀ s • D s
    let v := ∫ t in Icc a₁ b₁, w₁ t • D t
    γ * (a₁-b₀) * m₀ * m₁ / B * ‖a‖ ≤ ‖(rowApply u a, rowApply v a)‖ := by
  intro u v
  have hd : 0 < γ * (a₁-b₀) := mul_pos hγ (sub_pos.mpr gap)
  apply row_lower_of_det (mul_pos (mul_pos hd hm₀) hm₁) hB _ hRows
  have hcross (s : ℝ) (hs : s ∈ Icc a₀ b₀) (t : ℝ) (ht : t ∈ Icc a₁ b₁) :
      γ * (a₁-b₀) ≤ σ * rowDet (D s) (D t) := by
    have hsub : Icc s t ⊆ Icc 0 τ := Icc_subset_Icc (hI hs).1 (hJ ht).2
    have hst : s ≤ t := hs.2.trans (gap.le.trans ht.1)
    exact (mul_le_mul_of_nonneg_left (by linarith [hs.2,ht.1]) hγ.le).trans
      (signed_rowDet_of_derivative hst (fun q hq => hD q (hsub hq)) (hc.mono hsub)
        (fun q hq => hOrient s (hI hs) q (hsub hq)))
  have hdet := weighted_chronological_det measurableSet_Icc measurableSet_Icc hw₀ hw₁
    hp₀ hp₁ hF hG hcross
  calc
    _ ≤ γ * (a₁-b₀) * (∫ s in Icc a₀ b₀, w₀ s) * (∫ t in Icc a₁ b₁, w₁ t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hMass₀ hd.le) hMass₁ hm₁.le
        (mul_nonneg hd.le (hm₀.le.trans hMass₀))
    _ ≤ σ * rowDet u v := hdet
    _ ≤ |rowDet u v| := by
      simpa only [abs_mul, hσ, one_mul] using le_abs_self (σ * rowDet u v)

/-- A directional comparison against the limiting rows transfers the
margin to the original unscaled phase derivative. -/
theorem grazing_lower_after_row_errors {u v : Param} {A : Param →L[ℝ] Param}
    {m K ε : ℝ} (hK : 0 < K)
    (lower : ∀ a : Param, m * ‖a‖ ≤ ‖(rowApply u a, rowApply v a)‖)
    (error : ∀ a : Param,
      ‖A a - K • ((rowApply u a, rowApply v a) : Param)‖ ≤ ε * K * ‖a‖) :
    ∀ a : Param, (m-ε) * K * ‖a‖ ≤ ‖A a‖ := by
  intro a
  let q : Param := (rowApply u a, rowApply v a)
  have h := mul_le_mul_of_nonneg_left (lower a) hK.le
  have hnorm : ‖K • q‖ ≤ ‖A a - K • q‖ + ‖A a‖ := by
    have hh := norm_sub_le (A a) (A a - K • q)
    rw [sub_sub_cancel, add_comm] at hh
    exact hh
  rw [norm_smul, Real.norm_of_nonneg hK.le] at hnorm
  have hh := h.trans (hnorm.trans (add_le_add_left (error a) ‖A a‖))
  calc
    _ = K * (m * ‖a‖) - ε * K * ‖a‖ := by ring
    _ ≤ ‖A a‖ := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hh)

/-- Conversion to the Euclidean norms used by the singular-value
statement. The inverse still uses the canonical product max norm. -/
theorem grazing_euclidean_lower {A : Param → Param} {m : ℝ} (hm : 0 ≤ m)
    (lower : ∀ a : Param, m * ‖a‖ ≤ ‖A a‖) (a : Param) :
    m / Real.sqrt 2 * ‖WithLp.toLp 2 a‖ ≤ ‖WithLp.toLp 2 (A a)‖ := by
  have ha : ‖WithLp.toLp 2 a‖ ≤ Real.sqrt 2 * ‖a‖ := by
    rw [WithLp.prod_norm_eq_of_L2, ← Real.sqrt_sq (norm_nonneg a), ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    change ‖a.1‖^2 + ‖a.2‖^2 ≤ 2 * ‖a‖^2
    have h₁ : ‖a.1‖ ≤ ‖a‖ := le_max_left _ _
    have h₂ : ‖a.2‖ ≤ ‖a‖ := le_max_right _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg a.1) h₁ 2, pow_le_pow_left₀ (norm_nonneg a.2) h₂ 2]
  have hb : ‖A a‖ ≤ ‖WithLp.toLp 2 (A a)‖ := max_le
    (WithLp.norm_fst_le ℝ (WithLp.toLp 2 (A a))) (WithLp.norm_snd_le ℝ (WithLp.toLp 2 (A a)))
  calc
    _ ≤ (m / Real.sqrt 2) * (Real.sqrt 2 * ‖a‖) :=
      mul_le_mul_of_nonneg_left ha (div_nonneg hm (Real.sqrt_nonneg _))
    _ = m * ‖a‖ := by field_simp
    _ ≤ _ := (lower a).trans hb

/-- Reading a direction of a weighted row commutes with its date integral. -/
theorem rowApply_integral {I : Set ℝ} {D : ℝ → Param} {w : ℝ → ℝ}
    (h : IntegrableOn (fun t => w t • D t) I) (a : Param) :
    rowApply (∫ t in I, w t • D t) a = ∫ t in I, w t * rowApply (D t) a := by
  unfold rowApply
  rw [fst_integral h, snd_integral h, ← integral_mul_const, ← integral_mul_const, ← integral_add]
  · apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  · exact h.fst.mul_const _
  · exact h.snd.mul_const _

/-- The integrated row norm is bounded by the uniform sensitivity norm
times the weight mass on its original date interval. -/
theorem weighted_chronological_row_bound {I : Set ℝ} (hI : MeasurableSet I)
    {D : ℝ → Param} {w : ℝ → ℝ} {B : ℝ} (hD : ContinuousOn D I)
    (hw : IntegrableOn w I) (hpos : ∀ t ∈ I, 0 ≤ w t) (hB : ∀ t ∈ I, ‖D t‖ ≤ B) :
    IntegrableOn (fun t => w t • D t) I ∧
      ‖∫ t in I, w t • D t‖ ≤ B * ∫ t in I, w t := by
  have hdom : ∀ᵐ t ∂volume.restrict I, ‖w t • D t‖ ≤ B * w t := by
    filter_upwards [ae_restrict_mem hI] with t ht
    rw [norm_smul, Real.norm_of_nonneg (hpos t ht), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB t ht) (hpos t ht)
  have hA := hw.aestronglyMeasurable.smul (hD.aestronglyMeasurable hI)
  refine ⟨(hw.const_mul B).mono' hA hdom, ?_⟩
  simpa only [integral_const_mul] using norm_integral_le_of_norm_le (hw.const_mul B) hdom

private theorem measurable_wordPrimitive {h : ℝ → ℝ} (hh : Measurable h) :
    Measurable (wordPrimitive h) := by
  let W : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hW : MeasurableSet W := measurableSet_lt measurable_snd measurable_fst
  let f := W.indicator (fun p : ℝ × ℝ => h p.2)
  have hf : StronglyMeasurable f := ((hh.comp measurable_snd).indicator hW).stronglyMeasurable
  have h : (fun q => ∫ t, f (q,t)) = wordPrimitive h := by
    funext q
    change (∫ t, (Iio q).indicator h t) = ∫ t in Iio q, h t
    exact integral_indicator measurableSet_Iio
  rw [← h]
  exact (hf.integral_prod_right' (ν := volume)).measurable

section Word
variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C}

/-- The original signed word has unit primitive between the powered
supports, by Lebesgue normalization of the two installed translates. -/
theorem grazing_wordPrimitive_one_between (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) {q : ℝ}
    (left : bumpDates u (date false) ⊆ Iio q) (right : bumpDates u (date true) ⊆ Ici q) :
    wordPrimitive (T.arms i r).h q = 1 := by
  obtain ⟨_, _, _, hunit, heq⟩ := installed_grazing_pair i r site
  have hu := grazing_bump_integrable i r site
  rw [wordPrimitive, heq]
  change (∫ t in Iio q, (fun t => u (t-date false)) t - (fun t => u (t-date true)) t) = 1
  rw [integral_sub (hu.comp_sub_right _).integrableOn (hu.comp_sub_right _).integrableOn]
  have hLeft : (∫ t in Iio q, u (t-date false)) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_right_eq_self, hunit]
    exact fun t ht => image_eq_zero_of_notMem_tsupport (f := fun s => u (s - date false))
      (fun hs => ht (left hs))
  have hRight : (∫ t in Iio q, u (t-date true)) = 0 := by
    rw [← integral_zero (μ := volume.restrict (Iio q)) (G := ℝ)]
    apply setIntegral_congr_fun measurableSet_Iio
    intro t ht
    exact image_eq_zero_of_notMem_tsupport (f := fun s => u (s - date true))
      (fun hs => by
        have ht' : t < q := ht
        have hq' : q ≤ t := right hs
        exact (not_le_of_gt ht') hq')
  rw [hLeft, hRight, sub_zero]

/-- The actual primitive vanishes outside any closed interval containing
both installed powered supports. -/
theorem grazing_wordPrimitive_zero_outside (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) {a b q : ℝ}
    (hDates : ∀ side, bumpDates u (date side) ⊆ Icc a b) (hq : q ∉ Icc a b) :
    wordPrimitive (T.arms i r).h q = 0 := by
  obtain ⟨_, _, _, _, heq⟩ := installed_grazing_pair i r site
  have hz (t : ℝ) (ht : t ∉ Icc a b) : (T.arms i r).h t = 0 := by
    have hs (side : Bool) : u (t - date side) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun s => u (s - date side))
        (fun h => ht (hDates side h))
    rw [heq]
    change u (t - date false) - u (t - date true) = 0
    rw [hs false, hs true, sub_zero]
  rw [wordPrimitive]
  by_cases hqa : q < a
  · rw [← integral_zero (μ := volume.restrict (Iio q)) (G := ℝ)]
    apply setIntegral_congr_fun measurableSet_Iio
    intro t ht
    exact hz t (fun hm => not_lt_of_ge hm.1 (ht.trans hqa))
  · have hbq : b < q := lt_of_not_ge (fun h => hq ⟨le_of_not_gt hqa,h⟩)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, (grazing_word_primitive i r site).1]
    exact fun t ht => hz t (fun hm => ht (hm.2.trans_lt hbq))

/-- The actual nonnegative chronological weight, including the carrier
ratio and the positive radial momentum modulus. -/
def grazingChronologicalWeight (ratio : ℝ) (h p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ratio * (wordPrimitive h t)^2 * |p t|

/-- The actual weight is integrable on the chronological slab, under
integrable radial momentum. Its total mass is bounded by the unpulsed
momentum integral with the same carrier ratio. -/
theorem grazing_chronological_weight_integrable (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) {I : Set ℝ} {ratio : ℝ} {pRad : ℝ → ℝ}
    (hr : 0 ≤ ratio) (hp : IntegrableOn pRad I) :
    IntegrableOn (grazingChronologicalWeight ratio (T.arms i r).h pRad) I ∧
      (∫ t in I, grazingChronologicalWeight ratio (T.arms i r).h pRad t) ≤
        ratio * ∫ t in I, |pRad t| := by
  let w := grazingChronologicalWeight ratio (T.arms i r).h pRad
  obtain ⟨_,hc,_,_,heq⟩ := installed_grazing_pair i r site
  have hm : Measurable ((T.arms i r).h) := by
    rw [heq]
    exact (((hc 0).continuous.comp (continuous_id.sub continuous_const)).sub
      ((hc 0).continuous.comp (continuous_id.sub continuous_const))).measurable
  have hχ := measurable_wordPrimitive hm
  have hW : AEStronglyMeasurable w (volume.restrict I) :=
    ((measurable_const.mul (hχ.pow_const 2)).aestronglyMeasurable).mul hp.abs.aestronglyMeasurable
  have hdom (t : ℝ) : ‖w t‖ ≤ ratio * |pRad t| := by
    have hh := (grazing_word_primitive i r site).2 t
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs, one_pow] at hs
    unfold w grazingChronologicalWeight
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr hs) (abs_nonneg _)
  have hw : IntegrableOn w I := (hp.abs.const_mul ratio).mono' hW (Eventually.of_forall hdom)
  refine ⟨hw, ?_⟩
  rw [← integral_const_mul]
  apply integral_mono_ae hw (hp.abs.const_mul ratio)
  exact Eventually.of_forall fun t => (le_abs_self (w t)).trans (hdom t)

/-- A positive interior gap supplies a lower bound on the full mass of
the original squared-primitive weight. -/
theorem grazing_chronological_mass (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) {a b A B ratio m : ℝ} {pRad : ℝ → ℝ}
    (hr : 0 ≤ ratio) (hab : a ≤ b) (hI : Icc a b ⊆ Icc A B)
    (left : bumpDates u (date false) ⊆ Iio a) (right : bumpDates u (date true) ⊆ Ici b)
    (hp : ∀ t ∈ Icc a b, m ≤ |pRad t|)
    (hi : IntegrableOn (grazingChronologicalWeight ratio (T.arms i r).h pRad) (Icc A B)) :
    ratio * m * (b-a) ≤ ∫ t in Icc A B, grazingChronologicalWeight ratio (T.arms i r).h pRad t := by
  let f := grazingChronologicalWeight ratio (T.arms i r).h pRad
  have hn (t : ℝ) : 0 ≤ f t := by unfold f grazingChronologicalWeight; positivity
  have hb (t : ℝ) (ht : t ∈ Icc a b) : ratio * m ≤ f t := by
    have hχ := grazing_wordPrimitive_one_between i r site
      (left.trans (Iio_subset_Iio ht.1)) (right.trans (Ici_subset_Ici.mpr ht.2))
    unfold f grazingChronologicalWeight
    rw [hχ, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left (hp t ht) hr
  have hBig := setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall hI)
  have hSmall := setIntegral_mono_on (integrableOn_const (by simp : volume (Icc a b) ≠ ⊤))
    (hi.mono_set hI) measurableSet_Icc hb
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm (b-a)] at hSmall
  exact hSmall.trans hBig

end Word

end QG.Scalar.Laboratory.PilotGrazingChronologicalRank
