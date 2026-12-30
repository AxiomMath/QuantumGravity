import QG.Geometry.Hamiltonian.WeakSources
import QG.Geometry.Hamiltonian.BulkContinuity
import QG.Geometry.Hamiltonian.QuadraticBulk

/-! The weak estimate for the solved ADM energy. Testing the two
equations together controls the squared gradients of the potentials
by a small multiple of the total energy. This suffices because the
integrated flat part has no TT/longitudinal or TT/trace cross term. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

theorem end_sob (u : Sob 8 0) : EndField (sobValue 7 0 u) := by
  refine ⟨(sobValue_smooth _ _ _).of_le (by norm_num), sobValue_falls 7 0 _, fun i => ?_⟩
  rw [sobValue_deriv]
  exact sobValue_falls 6 1 _

theorem potential_end (c : Constants) (z : Label) : PotentialEnd (einsteinSolve c z) :=
  ⟨end_sob _, fun _ => end_sob _⟩

theorem Weak.integral {c : Constants} {f g : Label → Function3} (h : Weak c 2 f g) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z in 𝓝 0, ∀ z, includeLabel 5 z = Z →
      Continuous (f z) → Integrable (g z) → Integrable (f z) ∧
        |(∫ x, f z x) - (∫ x, g z x)| ≤
          K * ‖Z‖ * (freeEnergy z + ∫ x, potentialSquare (einsteinSolve c z) x) := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with Z hZ z hz hf hg
  have hb := hZ z hz
  simp only [strength, Real.sq_sqrt (totalSquare_nonneg _ _ _)] at hb
  have hi := totalSquare_integrable z (potential_end c z)
  have hfi := (hi.const_mul K).mono' hf.aestronglyMeasurable
    (.of_forall fun x => (hb x).1)
  have hd := norm_integral_le_of_norm_le (f := fun x => f z x - g z x)
    (hi.const_mul (K * ‖Z‖)) (.of_forall fun x => (hb x).2.2)
  rw [integral_sub hfi hg, Real.norm_eq_abs, integral_const_mul] at hd
  unfold totalSquare at hd
  rw [integral_add (freeDensity_integrable z) (potentialSquare_integrable (potential_end c z))] at hd
  exact ⟨hfi, hd⟩

private theorem absorb_energy {T E B A a b d r : ℝ}
    (he : 0 ≤ E) (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hs : a*r ≤ 1/2) (ht : |T| ≤ a*r*(E+T)) (hm : |A-B| ≤ b*r*(E+T))
    (hq : |B-E| ≤ d*T) : |A-E| ≤ (2*b + d*(2*a))*r*E := by
  have hbound : E + T ≤ 2 * E := by
    by_cases h : 0 ≤ E + T
    · have := ht.trans (mul_le_mul_of_nonneg_right hs h)
      linarith [le_abs_self T]
    · linarith
  have hsmall : T ≤ a*r*(2*E) :=
    (le_abs_self _).trans (ht.trans (mul_le_mul_of_nonneg_left hbound (by positivity)))
  calc
    _ ≤ |A-B| + |B-E| := abs_sub_le _ _ _
    _ ≤ b*r*(2*E) + d*(a*r*(2*E)) := add_le_add
      (hm.trans (mul_le_mul_of_nonneg_left hbound (by positivity)))
      (hq.trans (mul_le_mul_of_nonneg_left hsmall hd))
    _ = _ := by ring

theorem relative_energy_near (c : Constants) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z in 𝓝 0, ∀ z, includeLabel 5 z = Z →
      |adm c (einsteinSolve c z) - freeEnergy z| ≤ K * ‖Z‖ * freeEnergy z := by
  obtain ⟨a, ha, ht⟩ := (Weak.tested c).integral
  obtain ⟨b, hb, hm⟩ := (Weak.bulk c).integral
  let S := einsteinGerm c 5
  let d := 2 * c.gamma + 1 / (2 * c.gamma)
  have hg := gamma_pos c
  have hd : 0 ≤ d := by unfold d; positivity
  have hs : ∀ᶠ Z : FreeData 5 in 𝓝 0, a * ‖Z‖ < 1/2 :=
    (continuous_const.mul continuous_norm).continuousAt.tendsto.eventually_lt_const (by simp)
  have H := metric_family c
  refine ⟨2*b + d*(2*a), by positivity, ?_⟩
  filter_upwards [ht, hm, hs, S.regular, S.constraints, H.end_estimates,
    H.inverse_germ.end_estimates, H.volume_end] with Z ht' hm' hs' hreg he hh hi hv z hz
  subst Z
  rw [metric_at_label] at hh hi hv
  have hr : RegularPotential (einsteinSolve c z) := hreg z rfl
  have hc : Constraints c z (einsteinSolve c z) := he z rfl
  have hp := potential_end c z
  obtain ⟨hiS, htS⟩ := ht' z rfl (testedSource_continuous hc hr) (integrable_zero _ _ _)
  obtain ⟨hiB, hmB⟩ := hm' z rfl (bulkEnergy_continuous hc hr) (quadraticBulk_integral c z _ hp).1
  rw [integral_zero, sub_zero, ← integral_potentialSquare_eq_testedSource hc hp hh hi hv
    hiS (potentialSquare_integrable hp)] at htS
  rw [← adm_eq_integral_bulkEnergy hc hp hh hi hv hr.2.2.2.2 hiB] at hmB
  exact absorb_energy (freeEnergy_nonneg z) ha hb hd (norm_nonneg _) hs'.le
    htS hmB (quadraticBulk_bound c z _ hp)

theorem einstein_relative (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r → ∀ z,
      smallData ε z → |adm c (einsteinSolve c z) - freeEnergy z| ≤ K * ε * freeEnergy z := by
  obtain ⟨K, hK, h⟩ := relative_energy_near c
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨r, K, hr, hK, fun ε _ hε z hz => ?_⟩
  have hz' := smallData_include hz
  exact (h (y := includeLabel 5 z) (by rw [dist_zero_right]; exact hz'.trans_le hε) z rfl).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz'.le hK.le) (freeEnergy_nonneg z))

theorem einstein_rigid (c : Constants) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z, smallData ε z → adm c (einsteinSolve c z) = 0 → z = 0 := by
  obtain ⟨r, K, hr, hK, h⟩ := einstein_relative c
  let ε := min r ((1 / 2) / K)
  have he : 0 < ε := lt_min hr (by positivity)
  have hs : K * ε ≤ 1/2 := by
    rw [mul_comm, ← le_div_iff₀ hK]
    exact min_le_right _ _
  refine ⟨ε, he, fun z hz hzero => (freeEnergy_eq_zero_iff z).mp ?_⟩
  have hE := freeEnergy_nonneg z
  have he' := (h ε he (min_le_left _ _) z hz).trans (mul_le_mul_of_nonneg_right hs hE)
  rw [hzero, zero_sub, abs_neg, abs_of_nonneg hE] at he'
  linarith

end QG.Geometry
