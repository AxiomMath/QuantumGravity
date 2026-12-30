import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockSpectralMoments
import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockOrdinaryEntropy

/-! Quantitative loss of the positive-time cutoff in the ordinary primal trial. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null QG.Scalar.Laboratory
open scoped Topology

namespace QG.Scalar.Measurements.Area.Resolvent

open private sine_integrable sine_measurable cutoff_tendsto from QG.Scalar.Measurements.Area.Resolvent.AreaScalarPrimalSine
open private primal_multiplier_tendsto primal_multiplier_continuous primal_multiplier_bound
  primal_multiplier_one_sub_bound from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalTrial
open private density_half multiplier_bounds multiplier_continuous number_parseval
  from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualValue
open private frequency_measurable from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualNorms
open private ordinary_primal_occupation primal_trial_loss from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalValue
open private D from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPairedDensity
open private spectralWeight_total from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockOrdinaryEntropy
open private conjFun_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitPolar
open private density_measurable from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita

private theorem cutoff_multiplier_loss {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (q : ℝ) :
    |areaMonopoleFockPrimalMultiplier s τ q - areaMonopoleFockResolventMultiplier s q|
      ≤ τ * |q - Real.log s| := by
  let a := q - Real.log s
  let g (r : ℝ) := Real.sin (a*r) / Real.sinh (Real.pi*r)
  have he : areaMonopoleFockResolventMultiplier s q = 1/2 + ∫ r in Ioi (0 : ℝ), g r := by
    exact tendsto_nhds_unique (primal_multiplier_tendsto hs q) ((cutoff_tendsto a).const_add (1/2))
  have h₀ : IntegrableOn g (Ioi 0) := sine_integrable a
  have hsmall : IntegrableOn g (Ioc 0 τ) := h₀.mono_set fun _ h => h.1
  have hlarge : IntegrableOn g (Ioi τ) := h₀.mono_set (Ioi_subset_Ioi hτ.le)
  have hsplit : (∫ r in Ioi (0 : ℝ), g r) =
      (∫ r in Ioc (0 : ℝ) τ, g r) + ∫ r in Ioi τ, g r := by
    have hd : Disjoint (Ioc (0 : ℝ) τ) (Ioi τ) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁.2) h₂
    have hu : Ioc (0 : ℝ) τ ∪ Ioi τ = Ioi 0 := by
      ext r
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact hτ.trans h
      · intro h
        exact (le_or_gt r τ).imp (fun hr => ⟨h, hr⟩) id
    rw [← hu, setIntegral_union hd measurableSet_Ioi hsmall hlarge]
  have hbd (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) τ) : ‖g r‖ ≤ |a| := by
    have hp := mul_pos Real.pi_pos hr.1
    have hb : r ≤ Real.sinh (Real.pi*r) :=
      (le_mul_of_one_le_left hr.1.le (by linarith [Real.pi_gt_three])).trans
        (Real.self_le_sinh_iff.mpr hp.le)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sinh_pos_iff.mpr hp)]
    apply (div_le_iff₀ (Real.sinh_pos_iff.mpr hp)).mpr
    exact Real.abs_sin_le_abs.trans (by
      rw [abs_mul, abs_of_pos hr.1]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  rw [he, hsplit, areaMonopoleFockPrimalMultiplier]
  change |1/2 + (∫ r in Ioi τ, g r) -
    (1/2 + ((∫ r in Ioc (0 : ℝ) τ, g r) + ∫ r in Ioi τ, g r))| ≤ _
  rw [show ∀ b d : ℝ, 1/2 + b - (1/2 + (d+b)) = -d by intros; ring,
    abs_neg, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (setIntegral_mono_on hsmall.norm (integrableOn_const (by simp)) measurableSet_Ioc hbd).trans_eq ?_
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hτ.le, smul_eq_mul]

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {I : Band} {H : Harmonics}

private theorem conjugate_second_moment (B : FlatInverse e H I) (t : ℝ)
    (a : AreaMonopoleOneBody B t)
    (hMoment : Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm a p‖^2 *
      |2 * Real.pi * p|^2) (areaMonopoleLogitMeasure c)) :
    Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (areaMonopolePhysicalLogitModularConj B t a) p‖^2 * |2 * Real.pi * p|^2)
      (areaMonopoleLogitMeasure c) := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let v := U.symm a
  let z := U.symm (areaMonopolePhysicalLogitModularConj B t a)
  let D (p : ℝ) := areaMonopoleLogitWeight c p * (‖v p‖^2 * |2 * Real.pi * p|^2)
  let F (p : ℝ) := ‖z p‖^2 * |2 * Real.pi * p|^2
  have hDensity (g : ℝ → ℝ) : Integrable g (areaMonopoleLogitMeasure c) ↔
      Integrable (fun p => areaMonopoleLogitWeight c p * g p) := by
    unfold areaMonopoleLogitMeasure
    rw [integrable_withDensity_iff_integrable_smul' (density_measurable c) (by simp)]
    simp only [ENNReal.toReal_ofReal (areaMonopoleLogitWeight_pos c _).le, smul_eq_mul]
  have hD : Integrable D := (hDensity _).mp hMoment
  change Integrable F (areaMonopoleLogitMeasure c)
  apply (hDensity F).mpr
  refine hD.comp_neg.congr ?_
  filter_upwards [areaMonopolePhysicalLogitModularConj_ae B t a] with p hp
  change z p = areaMonopoleLogitModularConjFun v p at hp
  change D (-p) = areaMonopoleLogitWeight c p * F p
  dsimp only [D, F]
  rw [hp, ← mul_assoc (areaMonopoleLogitWeight c p), conjFun_sq,
    show 2 * Real.pi * -p = -(2 * Real.pi * p) by ring, abs_neg]
  ring

private theorem bounded_square_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ρ v : X → ℝ} (hρ : Integrable ρ μ) (hv : Measurable v) {b : ℝ}
    (hb : ∀ p, ‖v p‖ ≤ b) : Integrable (fun p => ρ p * (v p)^2) μ :=
  hρ.mul_bdd (c := b^2) (hv.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb p) 2)

set_option maxHeartbeats 1500000 in
private theorem occupation_cutoff_loss (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (n : ℕ) {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ)
    (h₂ : Integrable (fun p => areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) p *
      |areaMonopoleFockFrequency p|^2) (areaMonopoleFockFrequencyMeasure c n))
    (h₂' : Integrable (fun p => areaMonopoleFockSpectralDensity B t
      (areaMonopolePhysicalLogitModularConj B t u) p * |areaMonopoleFockFrequency p|^2)
      (areaMonopoleFockFrequencyMeasure c n)) :
    let v := D B t u x.F.o
    let Z := areaMonopoleFockPrimalZ B t u s τ
    let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
    let M := areaMonopoleFockSpectralMass B t n u
    let ν := areaMonopoleFockFrequencyMeasure c n
    let ρ := areaMonopoleFockSpectralDensity B t (u : AreaMonopoleOneBody B t) (n := n)
    let ρ' := areaMonopoleFockSpectralDensity B t (areaMonopolePhysicalLogitModularConj B t u) (n := n)
    let ω := areaMonopoleFockFrequency (n := n)
    (M * ∫ p, ρ p * areaMonopoleFockResolventMultiplier s (ω p) ∂ν) -
      (‖P v‖^2 - ‖P (v - Z x.F.o)‖^2 - s*‖P (Z.adjoint x.F.o)‖^2) ≤
      (2 * (1+s) * τ^2 * (1+|Real.log s|)^2) *
        (M * ((∫ p, ρ p ∂ν) + (∫ p, ρ p * |ω p|^2 ∂ν)) +
          M * ((∫ p, ρ' p ∂ν) + (∫ p, ρ' p * |ω p|^2 ∂ν))) := by
  intro v Z P M ν ρ ρ' ω
  let R (p : Fin n → ℝ) := areaMonopoleFockResolventMultiplier s (ω p)
  let m (p : Fin n → ℝ) := areaMonopoleFockPrimalMultiplier s τ (ω p)
  let A := 2 * (1+s) * τ^2 * (1+|Real.log s|)^2
  let F (p : Fin n → ℝ) := ρ p * R p - ρ p + ρ p * (1-m p)^2 + s*(ρ' p * (m p)^2)
  let G (p : Fin n → ℝ) := A * ((ρ p + ρ p * |ω p|^2) + (ρ' p + ρ' p * |ω p|^2))
  have hρ := areaMonopoleFockSpectralDensity_integrable B t n (u : AreaMonopoleOneBody B t)
  have hρ' := areaMonopoleFockSpectralDensity_integrable B t n (areaMonopolePhysicalLogitModularConj B t u)
  have hω := frequency_measurable n
  have hR : Integrable (fun p => ρ p * R p) ν :=
    hρ.mul_bdd ((multiplier_continuous hs).measurable.comp hω).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (multiplier_bounds hs _).1]
        exact (multiplier_bounds hs _).2)
  have hm : Measurable m := (primal_multiplier_continuous s hτ).measurable.comp hω
  have hL := bounded_square_integrable hρ (measurable_const.sub hm)
    (fun p => primal_multiplier_one_sub_bound s (ω p) hτ)
  have hL' := bounded_square_integrable hρ' hm
    (fun p => primal_multiplier_bound s (ω p) hτ)
  have hF : Integrable F ν := (((hR.sub hρ).add hL).add (hL'.const_mul s))
  have hG : Integrable G ν := ((hρ.add h₂).add (hρ'.add h₂')).const_mul A
  have hpoint : F ≤ᵐ[ν] G := by
    filter_upwards [density_half B t n u] with p hp
    change ρ' p = Real.exp (-(ω p)) * ρ p at hp
    have he : F p = (ρ p + s * ρ' p) * (m p - R p)^2 := by
      dsimp only [F, R]
      rw [hp]
      unfold areaMonopoleFockResolventMultiplier
      field_simp [show 0 < 1 + s*Real.exp (-(ω p)) by positivity]
      ring
    have hρ₀ : 0 ≤ ρ p := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have hρ₀' : 0 ≤ ρ' p := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have hb : |m p - R p| ≤ τ * (|ω p| + |Real.log s|) :=
      (cutoff_multiplier_loss hs hτ (ω p)).trans
        (mul_le_mul_of_nonneg_left (abs_sub _ _) hτ.le)
    have hb₂ : (m p - R p)^2 ≤ 2 * τ^2 * (1+|Real.log s|)^2 * (1+|ω p|^2) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs, mul_pow] at hsq
      have haux : (|ω p| + |Real.log s|)^2 ≤ 2 * (1+|Real.log s|)^2 * (1+|ω p|^2) := by
        calc
          _ ≤ 2 * (|ω p|^2 + |Real.log s|^2) := by nlinarith [sq_nonneg (|ω p|-|Real.log s|)]
          _ ≤ _ := by
            nlinarith [abs_nonneg (Real.log s), sq_nonneg |ω p|, sq_nonneg |Real.log s|,
              mul_nonneg (abs_nonneg (Real.log s)) (sq_nonneg |ω p|),
              mul_nonneg (sq_nonneg |Real.log s|) (sq_nonneg |ω p|)]
      exact hsq.trans ((mul_le_mul_of_nonneg_left haux (sq_nonneg τ)).trans_eq (by ring))
    have hcoeff : ρ p + s * ρ' p ≤ (1+s) * (ρ p + ρ' p) := by
      nlinarith [mul_nonneg hs.le hρ₀]
    change F p ≤ G p
    rw [he]
    exact (mul_le_mul hcoeff hb₂ (sq_nonneg _) (by positivity)).trans_eq
      (by dsimp only [G, A]; ring)
  have hM : 0 ≤ M := by unfold M areaMonopoleFockSpectralMass; positivity
  obtain ⟨h₀, h₁, hCut⟩ := ordinary_primal_occupation B t n u s hτ
  change ‖P v‖^2 = _ at h₀
  change ‖P (v - Z x.F.o)‖^2 = _ at h₁
  change ‖P (Z.adjoint x.F.o)‖^2 = _ at hCut
  have hFi : (∫ p, F p ∂ν) = (∫ p, ρ p * R p ∂ν) - (∫ p, ρ p ∂ν) +
      (∫ p, ρ p * (1-m p)^2 ∂ν) + s*(∫ p, ρ' p * (m p)^2 ∂ν) := by
    have ha := integral_add ((hR.sub hρ).add hL) (hL'.const_mul s)
    have hb := integral_add (hR.sub hρ) hL
    have hc := integral_sub hR hρ
    simp only [Pi.add_apply, Pi.sub_apply] at ha hb hc
    dsimp only [F]
    rw [ha, hb, hc, integral_const_mul]
  have hGi : (∫ p, G p ∂ν) = A * (((∫ p, ρ p ∂ν) + ∫ p, ρ p * |ω p|^2 ∂ν) +
      ((∫ p, ρ' p ∂ν) + ∫ p, ρ' p * |ω p|^2 ∂ν)) := by
    have ha := integral_add (hρ.add h₂) (hρ'.add h₂')
    simp only [Pi.add_apply] at ha
    dsimp only [G]
    rw [integral_const_mul, ha, integral_add hρ h₂, integral_add hρ' h₂']
  rw [h₀, h₁, hCut]
  change _ ≤ A * _
  calc
    _ = M * (∫ p, F p ∂ν) := by rw [hFi]; ring
    _ ≤ M * (∫ p, G p ∂ν) := mul_le_mul_of_nonneg_left (integral_mono_ae hF hG hpoint) hM
    _ = _ := by rw [hGi]; ring

/-- The original ordinary trial loses at most quadratically in the time cutoff.
The constant depends only on the scalar displacement and its second frequency moment. -/
theorem ordinaryPrimal_cutoff_loss (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t)
    (hMoment : Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (u : AreaMonopoleOneBody B t) p‖^2 * |2 * Real.pi * p|^2) (areaMonopoleLogitMeasure c)) :
    let v := x.F.D (frameRep (u : AreaMonopoleOneBody B t)) x.F.o
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s τ : ℝ, 0 < s → 0 < τ →
      areaMonopoleFockPrimalSupremum B t u s -
        areaColumnTrial s v v x.F.o (areaMonopoleFockPrimalTrial B t u s τ)
          ≤ C * (1+s) * τ^2 * (1+|Real.log s|)^2 := by
  intro v
  let a : AreaMonopoleOneBody B t := u
  let b := areaMonopolePhysicalLogitModularConj B t a
  let M (n : ℕ) := areaMonopoleFockSpectralMass B t n a
  let ν := areaMonopoleFockFrequencyMeasure c
  let ω {n : ℕ} := areaMonopoleFockFrequency (n := n)
  let ρ (z : AreaMonopoleOneBody B t) {n : ℕ} := areaMonopoleFockSpectralDensity B t z (n := n)
  let A (z : AreaMonopoleOneBody B t) (n : ℕ) :=
    M n * ((∫ p, ρ z p ∂ν n) + ∫ p, ρ z p * |ω p|^2 ∂ν n)
  let S (n : ℕ) := A a n + A b n
  have hM (n : ℕ) : 0 ≤ M n := by unfold M areaMonopoleFockSpectralMass; positivity
  have hρ (z : AreaMonopoleOneBody B t) {n : ℕ} (p : Fin n → ℝ) :
      0 ≤ ρ z p := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hS₀ (n : ℕ) : 0 ≤ S n := by
    exact add_nonneg
      (mul_nonneg (hM n) (add_nonneg (integral_nonneg (hρ a))
        (integral_nonneg fun p => mul_nonneg (hρ a p) (sq_nonneg _))))
      (mul_nonneg (hM n) (add_nonneg (integral_nonneg (hρ b))
        (integral_nonneg fun p => mul_nonneg (hρ b p) (sq_nonneg _))))
  have hWeight (n : ℕ) : areaMonopoleFockSpectralMass B t n b = M n := by
    unfold M b areaMonopoleFockSpectralMass
    rw [(areaMonopolePhysicalLogitModularConj B t).norm_map]
  obtain ⟨hi, ha⟩ := areaMonopoleFockSpectral_summable_moment B t a 1 hMoment
  obtain ⟨hi', hb⟩ := areaMonopoleFockSpectral_summable_moment B t b 1
    (conjugate_second_moment B t a hMoment)
  have hS : Summable S := by
    have ha' := (spectralWeight_total B t a).summable.add ha
    have hb' := (spectralWeight_total B t b).summable.add hb
    exact (ha'.add hb').congr fun n => by
      simp only [hWeight, S, A, ρ, ν, ω, M, mul_add]
  refine ⟨2 * (∑' n, S n), mul_nonneg (by norm_num) (tsum_nonneg hS₀), fun s τ hs hτ => ?_⟩
  let K := 2 * (1+s) * τ^2 * (1+|Real.log s|)^2
  let Z := areaMonopoleFockPrimalZ B t u s τ
  let P (n : ℕ) := x.F.number.P ({(n : ℝ)} : Set ℝ)
  let F (n : ℕ) := ‖P n v‖^2 - ‖P n (v - Z x.F.o)‖^2 - s * ‖P n (Z.adjoint x.F.o)‖^2
  let G (n : ℕ) := M n * ∫ p, ρ a p * areaMonopoleFockResolventMultiplier s (ω p) ∂ν n
  have hF : HasSum F (areaColumnTrial s v v x.F.o (areaMonopoleFockPrimalTrial B t u s τ)) := by
    rw [primal_trial_loss]
    exact ((number_parseval v).sub (number_parseval (v - Z x.F.o))).sub
      ((number_parseval (Z.adjoint x.F.o)).mul_left s)
  have hG : HasSum G (areaMonopoleFockPrimalSupremum B t u s) :=
    areaMonopoleFockPrimalSupremum_hasSum B t u hs
  have hsum := hG.sub hF
  have hle : (∑' n, (G n - F n)) ≤ ∑' n, K * S n :=
    hsum.summable.tsum_le_tsum (fun n => occupation_cutoff_loss B t u n hs hτ (hi n) (hi' n))
      (hS.mul_left K)
  rw [tsum_mul_left] at hle
  exact hsum.tsum_eq.symm.trans_le (hle.trans_eq (by dsimp only [K]; ring))

end QG.Scalar.Measurements.Area.Resolvent
