import QG.ScalarModel.LabCompression
import QG.Boson.Scale
import QG.Scalar.Laboratory.Communication.Controllers.TransportedCore

/-! The dimensionless laboratory price supplies the ordinary joint
power graph on the same free vector and on square families of columns. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Spectral

set_option autoImplicit false

private theorem jointLaw_lintegral {H : Hilbert} (S : Sectors H) (h : ℝ)
    (v : H.E) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ a, f a ∂(S.jointEnergy h 1).law v) =
      ∑' n, ∫⁻ k : Shell n,
        f ((shellEnergy h 1).value n k) * ENNReal.ofReal (∑ j, ‖S.wave n v k j‖^2) := by
  let A := shellEnergy h 1
  change (∫⁻ a, f a ∂(A.spectral S).law v) = _
  rw [A.spectral_law S, lintegral_sum_measure, ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  let mass (j : Spins n) (k : Shell n) := ENNReal.ofReal (‖S.wave n v k j‖^2)
  have hMass (j : Spins n) : AEMeasurable (mass j) volume :=
    (((S.valid n v).1 j).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
  have hTerm (j : Spins n) :
      (∫⁻ a, f a ∂(weight (waveMeasure ⟨n,j⟩) (S.coordinate ⟨n,j⟩ v)).map (A.label ⟨n,j⟩)) =
        ∫⁻ k, f (A.value n k) * mass j k := by
    rw [lintegral_map hf (A.label_measurable ⟨n,j⟩)]
    have hlaw : weight (waveMeasure ⟨n,j⟩) (S.coordinate ⟨n,j⟩ v) =
        volume.withDensity (mass j) := by
      apply withDensity_congr_ae
      filter_upwards [S.coordinate_ae ⟨n,j⟩ v] with k hk
      simp only [mass, hk]
    rw [hlaw]
    change (∫⁻ k, (f ∘ A.value n) k ∂volume.withDensity (mass j)) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ (hMass j) ((hf.comp (A.measurable n)).aemeasurable)]
    exact lintegral_congr fun _ => mul_comm _ _
  simp only [hTerm, tsum_fintype]
  rw [← lintegral_finsetSum' Finset.univ (f := fun j k => f (A.value n k) * mass j k)
    (fun j _ => (hf.comp (A.measurable n)).aemeasurable.mul (hMass j))]
  apply lintegral_congr
  intro k
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.mul_sum]

variable {c : Constants} {x : Realized c}

/-- A finite laboratory price at the integer order m gives the ordinary
joint graph on an arbitrary free vector at every order q ≤ m. The
constant rescales the energy term by the physical mass. -/
theorem jointGraph_of_priceSq (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {m : ℕ} {q : ℝ} (hq : q ≤ (m : ℝ)) {v : x.H.E}
    (hv : priceSq x m v ≠ ⊤) :
    ∃ y, Graph ((S.jointEnergy c.hbar 1).power q) v y ∧
      ENNReal.ofReal (‖y‖^2) ≤ ENNReal.ofReal (((max 1 c.mass)^m)^2) * priceSq x m v := by
  let A := S.jointEnergy c.hbar 1
  let w (e : ℝ) := (1 + e)^(2*m)
  let M := max 1 c.mass
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have hM : 1 ≤ M := le_max_left _ _
  have hMeas : Measurable w := by unfold w; fun_prop
  have hEnergy {n : ℕ} (k : Shell n) : 0 ≤ (freeTotal c.hbar k).1 :=
    (norm_nonneg _).trans (freeTotal_mem_cone c.quantum.le k)
  have hScale {n : ℕ} (k : Shell n) :
      1 + (shellEnergy c.hbar 1).value n k ≤ M * (1 + n + (freeTotal c.hbar k).1 / c.mass) := by
    let e := (freeTotal c.hbar k).1
    have he : 0 ≤ e := hEnergy k
    have hn : 0 ≤ 1 + (n : ℝ) := by positivity
    have he' : e ≤ M * (e / c.mass) := calc
      e = c.mass * (e / c.mass) := by rw [mul_comm, div_mul_cancel₀ _ hMass.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg he hMass.le)
    calc
      _ = (1 + (n : ℝ)) + e := by rw [shellEnergy_value]; ring
      _ ≤ M * (1 + (n : ℝ)) + M * (e / c.mass) :=
        add_le_add (le_mul_of_one_le_left hn hM) he'
      _ = _ := (mul_add _ _ _).symm
  have hMoment : (∫⁻ e, ENNReal.ofReal (w e) ∂A.law v) ≤
      ENNReal.ofReal ((M^m)^2) * priceSq x m v := by
    rw [jointLaw_lintegral S c.hbar v hMeas.ennreal_ofReal, priceSq, hF, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro k
    have hEnergy₀ := hEnergy k
    have hBase : 0 ≤ 1 + (shellEnergy c.hbar 1).value n k := by
      rw [shellEnergy_value]
      positivity
    have hWeight : w ((shellEnergy c.hbar 1).value n k) ≤
        (M^m)^2 * (1 + (n : ℝ) + (freeTotal c.hbar k).1 / c.mass)^(2*m) := by
      have hh := pow_le_pow_left₀ hBase (hScale k) (2*m)
      simpa only [w, mul_pow, ← pow_mul, Nat.mul_comm m 2] using hh
    have hDimless : 0 ≤ (1 + (n : ℝ) + (freeTotal c.hbar k).1 / c.mass)^(2*m) :=
      pow_nonneg (by positivity) _
    change ENNReal.ofReal (w ((shellEnergy c.hbar 1).value n k)) * ENNReal.ofReal (∑ a, ‖S.wave n v k a‖^2) ≤
      ENNReal.ofReal ((M^m)^2) *
        ENNReal.ofReal ((1 + (n : ℝ) + (freeTotal c.hbar k).1 / c.mass)^(2*m) * ∑ a, ‖S.wave n v k a‖^2)
    rw [ENNReal.ofReal_mul hDimless, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg (M^m))]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hWeight) le_rfl
  have hA : A.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hNonneg : 0 ≤ᵐ[A.law v] w :=
    (positiveAE hA v).mono fun e he => pow_nonneg (by linarith) _
  have hFin : (∫⁻ e, ENNReal.ofReal (w e) ∂A.law v) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv) hMoment
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable hNonneg).mp hFin
  have hExp : 2 * (m : ℝ) = ((2*m : ℕ) : ℝ) := by norm_num
  have hDom : v ∈ (A.power m).domain :=
    (powerMoment hA m v).mpr (by simpa only [hExp, Real.rpow_natCast] using hInt)
  obtain ⟨z, hz⟩ := graphExists.mp hDom
  have hNorm : ENNReal.ofReal (‖z‖^2) = ∫⁻ e, ENNReal.ofReal (w e) ∂A.law v := by
    rw [powerNorm hA hz, hExp]
    simpa only [Real.rpow_natCast] using ofReal_integral_eq_lintegral_ofReal hInt hNonneg
  obtain ⟨y, hy, hyb⟩ := powerMono hA hq hz
  exact ⟨y, hy,
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hyb _)).trans (hNorm.trans_le hMoment)⟩

/-- The total laboratory price controls the square sum of graph values
at the same order and uniformly over the choice of incoming columns. -/
theorem jointGraphs_of_priceSq (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {m : ℕ} {q : ℝ} (hq : q ≤ (m : ℝ)) {v : ℕ → x.H.E} {B : ℝ}
    (hPrice : (∑' i, priceSq x m (v i)) ≤ ENNReal.ofReal (B^2)) :
    ∃ y : ℕ → x.H.E, (∀ i, Graph ((S.jointEnergy c.hbar 1).power q) (v i) (y i)) ∧
      Summable (fun i => ‖y i‖^2) ∧ (∑' i, ‖y i‖^2) ≤ (((max 1 c.mass)^m) * B)^2 := by
  have hFinite (i : ℕ) : priceSq x m (v i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum (f := fun i => priceSq x m (v i)) i).trans hPrice)
  choose y hy hyb using fun i => jointGraph_of_priceSq S hF hq (hFinite i)
  let K := (max 1 c.mass)^m
  have hCap : (∑' i, ENNReal.ofReal (‖y i‖^2)) ≤ ENNReal.ofReal ((K * B)^2) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal (K^2) * priceSq x m (v i) := ENNReal.tsum_le_tsum hyb
      _ = ENNReal.ofReal (K^2) * (∑' i, priceSq x m (v i)) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (K^2) * ENNReal.ofReal (B^2) := mul_le_mul' le_rfl hPrice
      _ = _ := by rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg K)]
  have hS : Summable (fun i => ‖y i‖^2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCap)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hS] at hCap
  exact ⟨y, hy, hS, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hCap⟩

/-- Choose one integer price order before any clock or state. The
pre-wait price cap then gives a uniform proper support-date square cap
on the same physical columns. -/
theorem registered_reachedColumns_of_priceSq (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ (m : ℕ) (K : ℝ), 0 < K ∧
      ∀ {R : Smoothing} {I : Set ℝ} {d : ℝ} {g : Metric4} {p : Four}
        (L : Canonical.AppliedStress.Clock R I d g p) (σ : State x.H) {B : ℝ},
        (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤ ENNReal.ofReal (B^2) →
        ∃ D : Canonical.AppliedStress.ReachedColumns L σ, D.bound ≤ (K * B)^2 := by
  obtain ⟨q, K, _, hK, _, hTransport⟩ := registered_fifth_transport hOrders S hF
  obtain ⟨m, hm⟩ := exists_nat_ge q
  let M := (max 1 c.mass)^m
  have hM : 0 < M := pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  refine ⟨m, K * M, mul_pos hK hM, ?_⟩
  intro R I d g p L σ B hPrice
  obtain ⟨y, hy, hSum, hCap⟩ := jointGraphs_of_priceSq S hF hm hPrice
  obtain ⟨D, hD⟩ := hTransport L σ y hy hSum hCap
  exact ⟨D, by simpa only [mul_assoc] using hD⟩

end QG.Scalar.Measurements.Laboratory
