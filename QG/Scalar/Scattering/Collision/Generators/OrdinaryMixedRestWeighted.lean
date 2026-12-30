import QG.Scalar.Scattering.Collision.Generators.OrdinaryMixedRestColumn
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCeilingChoice

/-! Hilbert–Schmidt degree reserves for the ordinary mixed exit columns. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

open private L2_norm_sq_integral from QG.Scalar.Scattering.Collision.Occupation.MarkedRestColumnNarrow

/-- The ordinary scalar-first column on the incident angle and spin
space with the outgoing unit-rest occupation measure. -/
def ordinaryMixedRestColumnLp (A : CollisionData) (c : Constants) (n : ℕ) (P : Four) :
    Lp (Lp ℂ 2 (ordinaryRestPhase n)) 2 angularPhase :=
  if hP : P ∈ futureCone then
    (memLp_ordinaryMixedRestColumn A c n hP).toLp (ordinaryMixedRestColumn A c n hP)
  else 0

theorem coe_ordinaryMixedRestColumnLp (A : CollisionData) (c : Constants) (n : ℕ)
    {P : Four} (hP : P ∈ futureCone) :
    ⇑(ordinaryMixedRestColumnLp A c n P) =ᵐ[angularPhase] ordinaryMixedRestColumn A c n hP := by
  rw [ordinaryMixedRestColumnLp, dite_eq_left hP]
  exact MemLp.coeFn_toLp _

private def ordinaryMixedRestVolumeFactor (n : ℕ) : ℝ :=
  Real.sqrt (angularPhase.real univ) * Real.sqrt ((ordinaryRestPhase n).real univ)

private theorem norm_ordinaryMixedRestColumnLp_le (A : CollisionData) (c : Constants) (n : ℕ)
    {P : Four} (hP : P ∈ futureCone) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u v, ‖ordinaryMixedRestEntry A c n P u v‖ ≤ B) :
    ‖ordinaryMixedRestColumnLp A c n P‖ ≤ ordinaryMixedRestVolumeFactor n * B := by
  let f := ordinaryMixedRestColumnLp A c n P
  let μ := angularPhase
  let ν := ordinaryRestPhase n
  have hsec (u : AngularIndex) : ‖ordinaryMixedRestColumn A c n hP u‖^2 ≤ ν.real univ * B^2 := by
    rw [L2_norm_sq_integral]
    calc
      _ ≤ ∫ _ : OrdinaryRestIndex n, B^2 ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
          ((ordinaryMixedRestColumn_ae_eq A c n hP u).mono fun v hv => by
            change ‖ordinaryMixedRestColumn A c n hP u v‖^2 ≤ B^2
            rw [hv]
            exact pow_le_pow_left₀ (norm_nonneg _) (h u v) 2)
      _ = _ := by rw [integral_const, smul_eq_mul]
  have hsq : ‖f‖^2 ≤ μ.real univ * (ν.real univ * B^2) := by
    rw [L2_norm_sq_integral]
    calc
      _ ≤ ∫ _ : AngularIndex, (ν.real univ * B^2) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
          ((coe_ordinaryMixedRestColumnLp A c n hP).mono fun u hu => by
            change ‖f u‖^2 ≤ _
            rw [hu]
            exact hsec u)
      _ = _ := by rw [integral_const, smul_eq_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (by unfold ordinaryMixedRestVolumeFactor; positivity)).mp ?_
  unfold ordinaryMixedRestVolumeFactor
  rw [mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ angularPhase.real univ from ENNReal.toReal_nonneg),
    Real.sq_sqrt (show 0 ≤ (ordinaryRestPhase n).real univ from ENNReal.toReal_nonneg), mul_assoc]
  exact hsq

/-- The exact chart norm has the sharp fixed-degree power before reserving
the summable ordinary tail. -/
theorem exists_ordinaryMixedRestColumnLp_sharp (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (A : CollisionData) (c : Constants) {P : Four}, P ∈ futureCone →
      let z := c.vertex * invariantMass P
      ‖ordinaryMixedRestColumnLp A c n P‖ ≤
        C * z^(n+2) * (max 1 (1 + Real.log (1/z)))^((n+2)*(n+4)) := by
  obtain ⟨K, hK, hK'⟩ := exists_norm_ordinaryMixedRestEntry_bound n
  refine ⟨ordinaryMixedRestVolumeFactor n * K, by unfold ordinaryMixedRestVolumeFactor; positivity, ?_⟩
  intro A c P hP z
  have hz : 0 ≤ z := mul_nonneg (vertex_pos c).le (invariantMass_pos_of_future P hP).le
  refine (norm_ordinaryMixedRestColumnLp_le A c n hP (by positivity)
    (fun u v => hK' A c P hP u v)).trans_eq ?_
  ring

/-- One positive antitone ceiling sequence gives the prescribed reserve
for the Hilbert–Schmidt columns of every higher ordinary degree. It
can be imposed below any existing positive ceiling. -/
theorem exists_ordinaryMixedRestColumnLp_degreeReserve (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) (n : ℕ) {P : Four}, P ∈ futureCone →
        let z := c.vertex * invariantMass P
        ‖ordinaryMixedRestColumnLp A c n P‖ ≤ ordinaryDegreeBudget z 0 univ (n+4) := by
  choose K hK hpoint using exists_ordinaryMixedRestColumnLp_sharp
  obtain ⟨R, hR, hp, hcapR, hr⟩ := exists_ordinary_mass_ceilings (fun d => K (d-4))
    (fun d => min (cap d) 1) (fun d => (d-2)*d) (fun d => lt_min (hcap d) zero_lt_one)
  refine ⟨R, hR, hp, fun d => (hcapR d).trans (min_le_left _ _), ?_⟩
  intro A hA c n P hP z
  have hz : 0 < z := mul_pos (vertex_pos c) (invariantMass_pos_of_future P hP)
  by_cases hR' : z < A.R (2+(2+n)) ∧ 1 ≤ n
  · have hn := hR'.2
    have hd : 5 ≤ n+4 ∧ n+4 ∈ (univ : Set ℕ) := ⟨by omega, mem_univ _⟩
    have hR'' : z < R (n+4) := by
      simpa only [show n+4 = 2+(2+n) by omega] using hR'.1.trans_le (hA _)
    have hz₁ : z ≤ 1 := hR''.le.trans ((hcapR _).trans (min_le_right _ _))
    have hl : 1 ≤ 1 + Real.log (1/z) :=
      le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ hz).mpr (by simpa using hz₁)))
    have hbudget := hr (n+4) z hz hR''
    rw [show n+4-4 = n by omega, show n+4-2 = n+2 by omega] at hbudget
    have he : z^(n+2) = z^(1/4 : ℝ) * z^((n+4 : ℕ)-2-1/4 : ℝ) := by
      rw [← Real.rpow_add hz, ← Real.rpow_natCast]
      push_cast
      congr 1
      ring
    have hbound := hpoint n A c hP
    dsimp only at hbound
    change ‖ordinaryMixedRestColumnLp A c n P‖ ≤
      K n * z^(n+2) * (max 1 (1+Real.log (1/z)))^((n+2)*(n+4)) at hbound
    refine hbound.trans ?_
    rw [max_eq_right hl, he]
    simp only [ordinaryDegreeBudget, ite_eq_left hd, zero_mul, Real.exp_zero, mul_one]
    calc
      _ = (K n * z^(1/4 : ℝ) * (1+Real.log (1/z))^((n+2)*(n+4))) *
        z^((n+4 : ℕ)-2-1/4 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hz.le _)
  · have hzero (u v) : ordinaryMixedRestEntry A c n P u v = 0 := by
      by_cases hn : 1 ≤ n
      · exact ordinaryMixedRestEntry_eq_zero_above A c n hP
          (le_of_not_gt fun hz' => hR' ⟨hz', hn⟩) u v
      · have hd : ¬5 ≤ 2+(2+n) := by omega
        simp [ordinaryMixedRestEntry, higherOrdinaryBlock, hd]
    have hnorm := norm_ordinaryMixedRestColumnLp_le A c n hP (B := 0) le_rfl
      (fun u v => by rw [hzero, norm_zero])
    rw [mul_zero] at hnorm
    exact hnorm.trans (ordinaryDegreeBudget_nonneg hz.le _ _ _)

end QG.Scalar.Scattering
