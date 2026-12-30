import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalAttachment
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Smooth interior cuts of the installed filling events. The smoothing
parameter is chosen at each fixed cell and may depend on the bin. -/

noncomputable section

open Filter Function MeasureTheory Set
open QG.ScalarModel QG.Canonical.MovingProduct
open QG.ScalarModel.BH hiding raw mass
open scoped Classical ComplexConjugate ContDiff ENNReal NNReal Topology

namespace QG.Scalar.Binding.PressureFillingSmoothCut

open MovingFilling
open private Index index Positioned Ordered fillWindow primaryWindow secondWindow
  fillingEnergy fillingMomentum primaryMomentum secondaryMomentum orthogonal_momentum
  positioned_open from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private markerCentre from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

private def lower (a : Cell) : Index a → ℝ
  | .inl _ => a.scale ^ (-2 / 5 : ℝ)
  | .inr (.inl _) => markerCentre a.scale true - a.scale ^ (-3 / 4 : ℝ) / 20
  | .inr (.inr _) => a.scale ^ (-3 / 5 : ℝ) - a.scale ^ (-3 / 5 : ℝ) / 30

private def upper (a : Cell) : Index a → ℝ
  | .inl _ => a.scale ^ (-1 / 4 : ℝ)
  | .inr (.inl _) => markerCentre a.scale true + a.scale ^ (-3 / 4 : ℝ) / 20
  | .inr (.inr _) => a.scale ^ (-3 / 5 : ℝ) + a.scale ^ (-3 / 5 : ℝ) / 30

private def plateau (σ s : ℝ) : ℝ :=
  Real.smoothTransition (4 / 3 * (1 - s / σ ^ 2))

/-- The final joint cutoff. The energy plateau and the radial momentum plateau each equal
one at half the permitted radius. -/
def energyMomentumMask (D₀ σ : ℝ) (q : ℝ × Space3) : ℝ :=
  plateau σ ((q.1 - D₀) ^ 2) * plateau σ (‖q.2‖ ^ 2)

theorem energyMomentumMask_smooth (D₀ σ : ℝ) :
    ContDiff ℝ ∞ (energyMomentumMask D₀ σ) := by
  have hp : ContDiff ℝ ∞ (plateau σ) := Real.smoothTransition.contDiff.comp (by fun_prop)
  exact (hp.comp (by fun_prop)).mul (hp.comp (contDiff_snd.norm_sq ℝ))

theorem energyMomentumMask_mem (D₀ σ : ℝ) (q : ℝ × Space3) :
    energyMomentumMask D₀ σ q ∈ Icc (0 : ℝ) 1 := by
  unfold energyMomentumMask plateau
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩

private theorem plateau_eq_one {σ s : ℝ} (hσ : 0 < σ) (hs : s ≤ σ ^ 2 / 4) :
    plateau σ s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hh : s / σ ^ 2 ≤ 1 / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hs])
  linarith only [hh]

private theorem plateau_eq_zero {σ s : ℝ} (hσ : 0 < σ) (hs : σ ^ 2 ≤ s) :
    plateau σ s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hh : 1 ≤ s / σ ^ 2 := (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul])
  linarith only [hh]

theorem energyMomentumMask_support {D₀ σ : ℝ} (hσ : 0 < σ) :
    support (energyMomentumMask D₀ σ) ⊆ {q | |q.1 - D₀| < σ ∧ ‖q.2‖ < σ} := by
  intro q hq
  constructor
  · by_contra h
    have hs := (sq_le_sq (a := σ) (b := q.1 - D₀)).2
      (by simpa only [abs_of_pos hσ] using le_of_not_gt h)
    exact hq (by simp only [energyMomentumMask, plateau_eq_zero hσ hs, zero_mul])
  · by_contra h
    have hs := pow_le_pow_left₀ hσ.le (le_of_not_gt h) 2
    exact hq (by simp only [energyMomentumMask, plateau_eq_zero hσ hs, mul_zero])

/-- Pointwise squared error of the final filter, controlled by the two
quadratic deviations. Integration gives the same bound on the full
coherent span whenever the RMS estimate holds on that span. -/
theorem energyMomentumMask_error {D₀ σ : ℝ} (hσ : 0 < σ) (q : ℝ × Space3) :
    (1 - energyMomentumMask D₀ σ q) ^ 2 ≤
      (4 / σ ^ 2) * ((q.1 - D₀) ^ 2 + ‖q.2‖ ^ 2) := by
  by_cases hE : (q.1 - D₀) ^ 2 ≤ σ ^ 2 / 4
  · by_cases hP : ‖q.2‖ ^ 2 ≤ σ ^ 2 / 4
    · simp only [energyMomentumMask, plateau_eq_one hσ hE, plateau_eq_one hσ hP,
        one_mul, sub_self, zero_pow (by decide : 2 ≠ 0)]
      positivity
    · have hh : σ ^ 2 / 4 ≤ (q.1 - D₀) ^ 2 + ‖q.2‖ ^ 2 := by
        linarith only [sq_nonneg (q.1 - D₀), le_of_not_ge hP]
      have hm := energyMomentumMask_mem D₀ σ q
      have hleft : (1 - energyMomentumMask D₀ σ q) ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hm.2)
          (sub_le_self _ hm.1) 2
      refine hleft.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
      linarith only [hh]
  · have hh : σ ^ 2 / 4 ≤ (q.1 - D₀) ^ 2 + ‖q.2‖ ^ 2 := by
      linarith only [sq_nonneg ‖q.2‖, le_of_not_ge hE]
    have hm := energyMomentumMask_mem D₀ σ q
    have hleft : (1 - energyMomentumMask D₀ σ q) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hm.2)
        (sub_le_self _ hm.1) 2
    refine hleft.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
    linarith only [hh]

theorem energyMomentumMask_coherentError {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {D₀ σ : ℝ} (hσ : 0 < σ) {q : X → ℝ × Space3} {u : X → ℂ}
    (hq : Measurable q) (hu : AEStronglyMeasurable u μ)
    (hRMS : Integrable (fun x => (((q x).1 - D₀) ^ 2 + ‖(q x).2‖ ^ 2) * ‖u x‖ ^ 2) μ) :
    (∫ x, ‖u x - (energyMomentumMask D₀ σ (q x) : ℂ) * u x‖ ^ 2 ∂μ) ≤
      (4 / σ ^ 2) * ∫ x, (((q x).1 - D₀) ^ 2 + ‖(q x).2‖ ^ 2) * ‖u x‖ ^ 2 ∂μ := by
  let g (x : X) := ‖u x - (energyMomentumMask D₀ σ (q x) : ℂ) * u x‖ ^ 2
  let R (x : X) := (4 / σ ^ 2) * (((q x).1 - D₀) ^ 2 + ‖(q x).2‖ ^ 2) * ‖u x‖ ^ 2
  have hr : Integrable R μ := by
    simpa only [R, mul_assoc] using hRMS.const_mul (4 / σ ^ 2)
  have hm : Measurable (fun x => (energyMomentumMask D₀ σ (q x) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((energyMomentumMask_smooth D₀ σ).continuous.measurable.comp hq)
  have hg : AEStronglyMeasurable g μ := ((hu.sub (hm.aestronglyMeasurable.mul hu)).norm).pow 2
  have he (x : X) : g x ≤ R x := by
    dsimp [g, R]
    rw [show u x - (energyMomentumMask D₀ σ (q x) : ℂ) * u x =
      ((1 - energyMomentumMask D₀ σ (q x) : ℝ) : ℂ) * u x by push_cast; ring,
      norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (energyMomentumMask_error hσ (q x)) (sq_nonneg _)
  have hgi : Integrable g μ := hr.mono' hg (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact he x)
  calc
    _ ≤ ∫ x, R x ∂μ := integral_mono hgi hr he
    _ = _ := by simp only [R, mul_assoc, integral_const_mul]

private inductive JointTest
  | energyLower | energyUpper | filling | primary | secondary | total
  deriving DecidableEq

private instance : Fintype JointTest := by
  let code : JointTest → Fin 6
    | .energyLower => 0 | .energyUpper => 1 | .filling => 2
    | .primary => 3 | .secondary => 4 | .total => 5
  exact @Fintype.ofFinite _ (Finite.of_injective code (by
    intro x y
    cases x <;> cases y <;> decide))

private abbrev Test (a : Cell) := (Index a × Bool) ⊕ JointTest

private theorem jointTest_all {P : JointTest → Prop} :
    (∀ j, P j) ↔ P .energyLower ∧ P .energyUpper ∧ P .filling ∧ P .primary ∧
      P .secondary ∧ P .total := by
  exact ⟨fun h => ⟨h _, h _, h _, h _, h _, h _⟩, fun h j => by cases j <;> tauto⟩

private def margin (c : Constants) (a : Cell) (C τ L U : ℝ) (k : Shell (size a)) :
    Test a → ℝ
  | .inl (j, false) => frequency c (k (index a j)) - lower a j
  | .inl (j, true) => upper a j - frequency c (k (index a j))
  | .inr .energyLower => fillingEnergy c a k - L
  | .inr .energyUpper => U - fillingEnergy c a k
  | .inr .filling => (a.scale ^ (-1 + 2 * τ : ℝ)) ^ 2 - ‖fillingMomentum c a k‖ ^ 2
  | .inr .primary => (a.scale ^ (-1 + τ : ℝ)) ^ 2 - ‖primaryMomentum c a k‖ ^ 2
  | .inr .secondary => (a.scale ^ (-1 + τ : ℝ)) ^ 2 - ‖secondaryMomentum c a k‖ ^ 2
  | .inr .total => (C * a.scale ^ (-1 + 2 * τ : ℝ)) ^ 2 - ‖Body.momentum c k‖ ^ 2

private theorem positioned_iff (c : Constants) (a : Cell) (k : Shell (size a)) :
    Positioned c a k ↔ ∀ j : Index a, frequency c (k (index a j)) ∈ Ioo (lower a j) (upper a j) := by
  rw [Positioned]
  constructor
  · intro h j
    rcases j with j | (j | j)
    · exact h.1 j
    · exact h.2.1 j
    · exact h.2.2 j
  · intro h
    exact ⟨fun j => h (.inl j), fun j => h (.inr (.inl j)), fun j => h (.inr (.inr j))⟩

private theorem margin_iff {c : Constants} {a : Cell} {C τ L U : ℝ} (ha : 0 < a.scale)
    (hC : 0 < C) (k : Shell (size a)) :
    (∀ j, 0 < margin c a C τ L U k j) ↔ k ∈ Ordered c a C τ (Ioo L U) := by
  have h₁ : 0 ≤ a.scale ^ (-1 + 2 * τ : ℝ) := Real.rpow_nonneg ha.le _
  have h₂ : 0 ≤ a.scale ^ (-1 + τ : ℝ) := Real.rpow_nonneg ha.le _
  have h₃ : 0 ≤ C * a.scale ^ (-1 + 2 * τ : ℝ) := mul_nonneg hC.le h₁
  change _ ↔ Positioned c a k ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [Sum.forall, jointTest_all, positioned_iff]
  simp only [Prod.forall, Bool.forall_bool, margin, sub_pos, Set.mem_Ioo,
    sq_lt_sq₀ (norm_nonneg _) h₁, sq_lt_sq₀ (norm_nonneg _) h₂, sq_lt_sq₀ (norm_nonneg _) h₃]
  tauto

private def gate (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((n + 1 : ℝ) * x - 1)

private theorem gate_mem (n : ℕ) (x : ℝ) : gate n x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem gate_zero (n : ℕ) {x : ℝ} (hx : x ≤ 0) : gate n x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n + 1 : ℝ) by positivity) hx]

private theorem gate_eventually_one {x : ℝ} (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, gate n x = 1 := by
  filter_upwards [eventually_ge_atTop ⌈2 / x⌉₊] with n hn
  apply Real.smoothTransition.one_of_one_le
  have hn' : (2 / x : ℝ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hh := (div_le_iff₀ hx).mp hn'
  nlinarith only [hh, hx]

private def orderedCut (c : Constants) (a : Cell) (C τ L U : ℝ)
    (n : ℕ) (k : Shell (size a)) : ℝ :=
  ∏ j, gate n (margin c a C τ L U k j)

/-- The same buffered cut in every labeling, with value one as soon as
one labeling is fully inside the energy, frequency and momentum windows. -/
def cut (c : Constants) (a : Cell) (C τ L U : ℝ) (n : ℕ) (k : Shell (size a)) : ℝ :=
  1 - ∏ π : Equiv.Perm (Fin (size a)), (1 - orderedCut c a C τ L U n (k ∘ π))

private theorem orderedCut_mem (c : Constants) (a : Cell) (C τ L U : ℝ)
    (n : ℕ) (k : Shell (size a)) : orderedCut c a C τ L U n k ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun j _ => (gate_mem n (margin c a C τ L U k j)).1,
    Finset.prod_le_one₀ (fun j _ => (gate_mem n (margin c a C τ L U k j)).1)
      fun j _ => (gate_mem n (margin c a C τ L U k j)).2⟩

theorem cut_mem (c : Constants) (a : Cell) (C τ L U : ℝ) (n : ℕ)
    (k : Shell (size a)) : cut c a C τ L U n k ∈ Icc (0 : ℝ) 1 := by
  unfold cut
  have h (π : Equiv.Perm (Fin (size a))) := orderedCut_mem c a C τ L U n (k ∘ π)
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun π _ => sub_nonneg.mpr (h π).2)
    (fun π _ => sub_le_self _ (h π).1)),
    sub_le_self _ (Finset.prod_nonneg (fun π _ => sub_nonneg.mpr (h π).2))⟩

theorem cut_perm (c : Constants) (a : Cell) (C τ L U : ℝ) (n : ℕ)
    (k : Shell (size a)) (ρ : Equiv.Perm (Fin (size a))) :
    cut c a C τ L U n (k ∘ ρ) = cut c a C τ L U n k := by
  unfold cut
  let reindex : Equiv.Perm (Fin (size a)) ≃ Equiv.Perm (Fin (size a)) :=
    { toFun := fun π => π.trans ρ
      invFun := fun π => π.trans ρ.symm
      left_inv := fun π => by ext i; simp
      right_inv := fun π => by ext i; simp }
  exact congrArg (1 - ·) (Equiv.prod_comp reindex
    (fun π => 1 - orderedCut c a C τ L U n (k ∘ π)))

private theorem margin_orthogonal (c : Constants) (a : Cell) (C τ L U : ℝ)
    (k : Shell (size a)) (g : Space3 ≃ₗᵢ[ℝ] Space3) (j : Test a) :
    margin c a C τ L U (g ∘ k) j = margin c a C τ L U k j := by
  rcases j with ⟨j, j'⟩ | j
  · cases j' <;> simp [margin, frequency, g.norm_map]
  · cases j <;>
      simp only [margin, fillingEnergy, fillingMomentum, primaryMomentum, secondaryMomentum,
        Body.momentum, Function.comp_apply, frequency, g.norm_map, orthogonal_momentum]

theorem cut_orthogonal (c : Constants) (a : Cell) (C τ L U : ℝ) (n : ℕ)
    (k : Shell (size a)) (g : Space3 ≃ₗᵢ[ℝ] Space3) :
    cut c a C τ L U n (g ∘ k) = cut c a C τ L U n k := by
  unfold cut orderedCut
  simp only [Function.comp_assoc, margin_orthogonal]

theorem cut_support {c : Constants} {a : Cell} {C τ L U : ℝ} (ha : 0 < a.scale)
    (hC : 0 < C) (n : ℕ) : support (cut c a C τ L U n) ⊆ event c a C τ (Ioo L U) := by
  intro k hk
  by_contra he
  apply hk
  have hz (π : Equiv.Perm (Fin (size a))) : orderedCut c a C τ L U n (k ∘ π) = 0 := by
    have h : ¬ ∀ j, 0 < margin c a C τ L U (k ∘ π) j := fun h =>
      he ⟨π, (margin_iff ha hC _).mp h⟩
    push Not at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (gate_zero n hj)
  simp [cut, hz]

theorem cut_eventually_one {c : Constants} {a : Cell} {C τ L U : ℝ}
    (ha : 0 < a.scale) (hC : 0 < C) {k : Shell (size a)}
    (hk : k ∈ event c a C τ (Ioo L U)) :
    ∀ᶠ n : ℕ in atTop, cut c a C τ L U n k = 1 := by
  obtain ⟨π, hπ⟩ := hk
  have hh := (margin_iff ha hC _).mpr hπ
  filter_upwards [eventually_all.mpr (fun j => gate_eventually_one (hh j))] with n hn
  have ho : orderedCut c a C τ L U n (k ∘ π) = 1 := by simp [orderedCut, hn]
  have hz : (∏ ρ : Equiv.Perm (Fin (size a)), (1 - orderedCut c a C τ L U n (k ∘ ρ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ π) (by rw [ho, sub_self])
  simp [cut, hz]

open private frequency_continuous markerArg marker_formula from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
open private event_iff_ordered from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerFilling
open private fillingEnergy_continuous sum_momentum_continuous
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

private theorem margin_continuous (c : Constants) (a : Cell) (C τ L U : ℝ)
    (j : Test a) : Continuous (fun k => margin c a C τ L U k j) := by
  have hF := fillingEnergy_continuous c a
  have hf : Continuous (fillingMomentum c a) := sum_momentum_continuous c _
  have hp : Continuous (primaryMomentum c a) := sum_momentum_continuous c _
  have hs : Continuous (secondaryMomentum c a) := sum_momentum_continuous c _
  have ht : Continuous (Body.momentum c (n := size a)) := sum_momentum_continuous c id
  have hν (i : Fin (size a)) : Continuous (fun k : Shell (size a) => frequency c (k i)) :=
    (frequency_continuous c).comp (continuous_apply i)
  rcases j with ⟨j, j'⟩ | j
  · cases j' <;> (simp only [margin]; fun_prop)
  · cases j <;> (simp only [margin]; fun_prop)

private theorem margin_smoothAt (c : Constants) (a : Cell) (C τ L U : ℝ)
    {k : Shell (size a)} (hk : ∀ j, k j ≠ 0) (j : Test a) :
    ContDiffAt ℝ ∞ (fun y => margin c a C τ L U y j) k := by
  have hν (i : Fin (size a)) :
      ContDiffAt ℝ ∞ (fun y : Shell (size a) => frequency c (y i)) k :=
    (contDiffAt_const.mul ((contDiff_apply ℝ Space3 i).contDiffAt.norm
      ℝ (hk i)))
  have hF : ContDiffAt ℝ ∞ (fillingEnergy c a) k :=
    ContDiffAt.sum (fun j _ => hν (index a (.inl j)))
  have hsum {ι : Type} [Fintype ι] (e : ι → Fin (size a)) :
      ContDiff ℝ ∞ (fun y : Shell (size a) => c.length • ∑ j, y (e j)) :=
    (ContDiff.sum (fun j _ => contDiff_apply ℝ Space3 (e j))).const_smul c.length
  have hf : ContDiff ℝ ∞ (fillingMomentum c a) :=
    hsum (fun j : Fin (a.scaleIndex ^ 8) × Fin 2 => index a (.inl j))
  have hp : ContDiff ℝ ∞ (primaryMomentum c a) :=
    hsum (fun j : Fin 3 => index a (.inr (.inl j)))
  have hs : ContDiff ℝ ∞ (secondaryMomentum c a) :=
    hsum (fun j : Fin 3 => index a (.inr (.inr j)))
  have ht : ContDiff ℝ ∞ (Body.momentum c (n := size a)) := hsum (@id (Fin (size a)))
  rcases j with ⟨j, j'⟩ | j
  · cases j' <;> (simp only [margin]; fun_prop)
  · cases j
    · exact hF.sub contDiffAt_const
    · exact contDiffAt_const.sub hF
    · exact contDiffAt_const.sub ((hf.norm_sq ℝ).contDiffAt)
    · exact contDiffAt_const.sub ((hp.norm_sq ℝ).contDiffAt)
    · exact contDiffAt_const.sub ((hs.norm_sq ℝ).contDiffAt)
    · exact contDiffAt_const.sub ((ht.norm_sq ℝ).contDiffAt)

private theorem compose_perm_smooth {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ContDiff ℝ ∞ (fun k : Shell n => k ∘ π) :=
  contDiff_pi.mpr fun j => contDiff_apply ℝ _ (π j)

private theorem lower_pos {b : Radius} {p : Body.Calibration b} {a : Cell}
    (h : Bands p a) (j : Index a) : 0 < lower a j := by
  have hA := Real.rpow_pos_of_pos h.scale (-3 / 4 : ℝ)
  rcases j with j | (j | j)
  · exact Real.rpow_pos_of_pos h.scale _
  · have hP : 0 < a.scale ^ (-3 / 5 : ℝ) - a.scale ^ (-3 / 5 : ℝ) / 30 :=
      hA.trans h.lowSecond
    exact hP.trans (lt_of_le_of_lt (by
      have hh := Real.rpow_pos_of_pos h.scale (-3 / 5 : ℝ)
      linarith) h.secondPrimary)
  · exact hA.trans h.lowSecond

private theorem event_nonzero_legs {b : Radius} {p : Body.Calibration b} {c : Constants}
    {a : Cell} (ha : Bands p a) {C τ L U : ℝ} {k : Shell (size a)}
    (hk : k ∈ event c a C τ (Ioo L U)) : ∀ j, k j ≠ 0 := by
  obtain ⟨π, hπ⟩ := hk
  have hp := (positioned_iff c a (k ∘ π)).mp hπ.1
  intro j hj
  obtain ⟨i, hi⟩ := (index a).surjective (π.symm j)
  have h := (lower_pos ha i).trans (hp i).1
  change 0 < frequency c (k (π (index a i))) at h
  rw [hi, π.apply_symm_apply, hj, frequency, norm_zero, mul_zero] at h
  exact (lt_irrefl _ h)

private theorem cut_locally_zero {c : Constants} {a : Cell} {C τ L U : ℝ}
    (ha : 0 < a.scale) (hC : 0 < C) (n : ℕ) {k : Shell (size a)}
    (hk : k ∉ event c a C τ (Ioo L U)) : cut c a C τ L U n =ᶠ[𝓝 k] 0 := by
  have hp (π : Equiv.Perm (Fin (size a))) :
      ∀ᶠ y in 𝓝 k, orderedCut c a C τ L U n (y ∘ π) = 0 := by
    have h : ¬ ∀ j, 0 < margin c a C τ L U (k ∘ π) j := fun h =>
      hk ⟨π, (margin_iff ha hC _).mp h⟩
    push Not at h
    obtain ⟨j, hj⟩ := h
    have hc := (margin_continuous c a C τ L U j).comp (compose_perm_smooth π).continuous
    have hc' : Continuous (fun y : Shell (size a) =>
        (n + 1 : ℝ) * margin c a C τ L U (y ∘ π) j - 1) :=
      (hc.const_mul _).sub continuous_const
    have hpos : 0 ≤ (n + 1 : ℝ) := by positivity
    have ht : (n + 1 : ℝ) * margin c a C τ L U (k ∘ π) j - 1 < 0 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hpos hj]
    filter_upwards [hc'.continuousAt.eventually_lt continuousAt_const ht] with y hy
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Real.smoothTransition.zero_of_nonpos hy.le)
  filter_upwards [eventually_all.mpr hp] with y hy
  simp [cut, hy]

theorem cut_smooth {b : Radius} {p : Body.Calibration b} {c : Constants} {a : Cell}
    {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) :
    ContDiff ℝ ∞ (cut c a C τ L U n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k ∈ event c a C τ (Ioo L U)
  · have hnon := event_nonzero_legs ha hk
    apply contDiffAt_const.sub
    apply contDiffAt_prod
    intro π _
    apply contDiffAt_const.sub
    apply contDiffAt_prod
    intro j _
    have hm := margin_smoothAt c a C τ L U (k := k ∘ π) (fun j => hnon (π j)) j
    have hg : ContDiff ℝ ∞ (gate n) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    have hp : ContDiffAt ℝ ∞ (fun y : Shell (size a) => y ∘ π) k :=
      (compose_perm_smooth π).contDiffAt
    have hm' := hm.comp k hp
    exact hg.contDiffAt.comp k hm'
  · exact contDiffAt_const.congr_of_eventuallyEq (cut_locally_zero ha.scale hC n hk)

private theorem marker_smooth (a : Cell) : ContDiff ℝ ∞ (Body.marker a.scale true) := by
  have he : Body.marker a.scale true = fun r =>
      expNegInvGlue (1 - markerArg a.scale true r ^ 2) := by
    funext r
    rw [marker_formula]
    unfold expNegInvGlue
    by_cases h : |markerArg a.scale true r| < 1
    · have hh : 0 < 1 - markerArg a.scale true r ^ 2 := by
        have hs := (sq_lt_sq (a := markerArg a.scale true r) (b := 1)).mpr (by simpa using h)
        linarith
      simp [h, not_le.mpr hh]
    · have hh : ¬0 < 1 - markerArg a.scale true r ^ 2 := by
        have hs := (sq_le_sq (a := 1) (b := markerArg a.scale true r)).mpr (by
          simpa using le_of_not_gt h)
        linarith
      simp [h, le_of_not_gt hh]
  rw [he]
  exact expNegInvGlue.contDiff.comp (by unfold markerArg; fun_prop)

/-- The cut on the literal primary-marker weighted coefficient. -/
def weightedCut (c : Constants) (a : Cell) (C τ L U : ℝ) (n : ℕ)
    (k : Shell (size a)) : ℝ :=
  cut c a C τ L U n k * MovingMarkerFilling.weight c a k

theorem weightedCut_smooth {b : Radius} {p : Body.Calibration b} {c : Constants} {a : Cell}
    {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) :
    ContDiff ℝ ∞ (weightedCut c a C τ L U n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k ∈ event c a C τ (Ioo L U)
  · have hnon := event_nonzero_legs ha hk
    obtain ⟨π, hπ⟩ := hk
    have hπ' : ∀ᶠ y : Shell (size a) in 𝓝 k, Positioned c a (y ∘ π) :=
      (compose_perm_smooth π).continuous.continuousAt.eventually
        ((positioned_open c a).mem_nhds hπ.1)
    let M (y : Shell (size a)) := ∏ j : Fin 3,
      Body.marker a.scale true (frequency c (y (π (index a (.inr (.inl j))))))
    have hm : ContDiffAt ℝ ∞ M k := by
      apply contDiffAt_prod
      intro j _
      apply (marker_smooth a).contDiffAt.comp k
      exact contDiffAt_const.mul ((contDiff_apply ℝ _ _).contDiffAt.norm ℝ (hnon _))
    apply ((cut_smooth ha hC n).contDiffAt.mul hm).congr_of_eventuallyEq
    filter_upwards [hπ'] with y hy
    have he := (MovingMarkerFilling.weight_perm c a y π).symm.trans
      (MovingMarkerFilling.weight_ordered ha hy)
    change cut c a C τ L U n y * MovingMarkerFilling.weight c a y =
      cut c a C τ L U n y * M y
    rw [he]
    rfl
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [cut_locally_zero ha.scale hC n hk] with y hy
    simp [weightedCut, hy]

theorem weightedCut_support {b : Radius} {p : Body.Calibration b} {c : Constants} {a : Cell}
    {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) :
    support (weightedCut c a C τ L U n) ⊆ event c a C τ (Ioo L U) := by
  intro k hk
  apply cut_support ha.scale hC n
  exact fun hz => hk (by simp [weightedCut, hz])

theorem weightedCut_compactSupport {b : Radius} {p : Body.Calibration b} {c : Constants}
    {a : Cell} {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) :
    HasCompactSupport (weightedCut c a C τ L U n) :=
  ((event_bounded p c ha C τ (Ioo L U)).subset
    (weightedCut_support ha hC n)).isCompact_closure

open private mass raw raw_memLp mass_pos normalized raw_nonneg
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerFilling
open private vacancyScalarSector_pairing from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

/-- The coefficient on the same scalar occupation sector, prior to
renormalizing the cut. Its scalar denominator is the installed one. -/
def coefficient (c : Constants) (a : Cell) (C τ L U : ℝ) (n : ℕ)
    (k : Shell (size a)) : ℝ :=
  (Real.sqrt (mass c a C τ (Ioo L U)))⁻¹ * weightedCut c a C τ L U n k

theorem coefficient_smooth {b : Radius} {p : Body.Calibration b} {c : Constants} {a : Cell}
    {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) :
    ContDiff ℝ ∞ (coefficient c a C τ L U n) :=
  contDiff_const.mul (weightedCut_smooth ha hC n)

theorem coefficient_compactSupport {b : Radius} {p : Body.Calibration b} {c : Constants}
    {a : Cell} {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) :
    HasCompactSupport (coefficient c a C τ L U n) :=
  (weightedCut_compactSupport (c := c) (τ := τ) (L := L) (U := U) ha hC n).mul_left

def cutWave (c : Constants) (a : Cell) (C τ L U : ℝ) (n : ℕ) : Sector (size a) :=
  vacancyScalarSector fun k => (coefficient c a C τ L U n k : ℂ)

private theorem coefficient_eq_mul {b : Radius} {p : Body.Calibration b} {c : Constants}
    {a : Cell} {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) (k : Shell (size a)) :
    coefficient c a C τ L U n k = cut c a C τ L U n k * normalized c a C τ (Ioo L U) k := by
  by_cases hk : k ∈ event c a C τ (Ioo L U)
  · simp only [coefficient, weightedCut, normalized, raw, Set.indicator_of_mem hk]
    ring
  · have hzero : cut c a C τ L U n k = 0 :=
      notMem_support.mp (fun h => hk (cut_support ha.scale hC n h))
    simp [coefficient, weightedCut, hzero]

theorem cutWave_eq {b : Radius} {p : Body.Calibration b} {c : Constants} {a : Cell}
    {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) (k : Shell (size a))
    (σ : Spins (size a)) :
    cutWave c a C τ L U n k σ =
      (cut c a C τ L U n k : ℂ) * MovingMarkerFilling.wave c a C τ (Ioo L U) k σ := by
  have he := coefficient_eq_mul (c := c) (τ := τ) (L := L) (U := U) ha hC n k
  by_cases hσ : σ = vacancyScalarSpin (size a)
  · simp [cutWave, MovingMarkerFilling.wave, vacancyScalarSector, hσ, he]
  · simp [cutWave, MovingMarkerFilling.wave, vacancyScalarSector, hσ]

/-- On the positioned chart the cut retains the literal primary marker
factor. The unnormalized residual acquires the same scalar cutoff. -/
theorem cutWave_ordered {b : Radius} {p : Body.Calibration b} {c : Constants} {a : Cell}
    {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) {k : Shell (size a)}
    (hk : Positioned c a k) :
    cutWave c a C τ L U n k (vacancyScalarSpin (size a)) =
      (∏ j : Fin 3, (Body.marker a.scale true (frequency c (k (index a (.inr (.inl j))))) : ℂ)) *
        ((cut c a C τ L U n k : ℂ) *
          MovingMarkerFilling.residualWeight c a C τ (Ioo L U) (primaryMomentum c a k)
            (fun j => k (index a (.inl j))) (fun j => k (index a (.inr (.inr j))))) := by
  rw [cutWave_eq ha hC, MovingMarkerFilling.factor_ordered ha hk, Complex.ofReal_prod]
  ring

theorem cutWave_valid {b : Radius} {p : Body.Calibration b} {c : Constants} {a : Cell}
    {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) :
    SymmetricSector (cutWave c a C τ L U n) := by
  apply vacancyScalarSector_valid
  · have hc : Continuous (coefficient c a C τ L U n) := (coefficient_smooth ha hC n).continuous
    exact Complex.ofRealCLM.comp_memLp' (hc.memLp_of_hasCompactSupport (coefficient_compactSupport ha hC n))
  · intro π k
    simp only [coefficient, weightedCut, cut_perm, MovingMarkerFilling.weight_perm]

theorem cutWave_orthogonal {c : Constants} {a : Cell} {C τ L U : ℝ} (n : ℕ)
    (g : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell (size a)) (σ : Spins (size a)) :
    cutWave c a C τ L U n (g ∘ k) σ = cutWave c a C τ L U n k σ := by
  simp only [cutWave, vacancyScalarSector, coefficient, weightedCut, cut_orthogonal,
    MovingMarkerFilling.weight_orthogonal]

theorem cutWave_conjugate {c : Constants} {a : Cell} {C τ L U : ℝ} (n : ℕ)
    (k : Shell (size a)) (σ : Spins (size a)) :
    conj (cutWave c a C τ L U n k σ) = cutWave c a C τ L U n k σ := by
  by_cases hσ : σ = vacancyScalarSpin (size a) <;> simp [cutWave, vacancyScalarSector, hσ]

/-- Retained quadratic mass relative to the normalized installed bin. -/
def retained (c : Constants) (a : Cell) (C τ L U : ℝ) (n : ℕ) : ℝ :=
  ∫ k, (coefficient c a C τ L U n k) ^ 2

private theorem normalized_integrableSq {c : Constants} {a : Cell} {C τ L U : ℝ}
    (hfin : volume (event c a C τ (Ioo L U)) < ⊤) :
    Integrable (fun k => normalized c a C τ (Ioo L U) k ^ 2) := by
  have hl := (raw_memLp c a C τ (Ioo L U) isOpen_Ioo hfin).const_mul
    ((Real.sqrt (mass c a C τ (Ioo L U)))⁻¹)
  have hh : MemLp (normalized c a C τ (Ioo L U)) (↑(2 : ℕ)) volume := hl
  have hz (k : Shell (size a)) : ‖normalized c a C τ (Ioo L U) k‖ =
      normalized c a C τ (Ioo L U) k :=
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (raw_nonneg c a C τ _ k))
  simpa only [hz] using hh.integrable_norm_pow (p := 2) (by decide)

private theorem normalized_integralSq {c : Constants} {a : Cell} {C τ L U : ℝ}
    (hpos : 0 < volume (event c a C τ (Ioo L U)))
    (hfin : volume (event c a C τ (Ioo L U)) < ⊤) :
    (∫ k, normalized c a C τ (Ioo L U) k ^ 2) = 1 := by
  have hp := mass_pos c a C τ (Ioo L U) isOpen_Ioo hpos hfin
  simp_rw [normalized, mul_pow]
  rw [integral_const_mul, ← mass, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

private theorem coefficient_sq_le {b : Radius} {p : Body.Calibration b} {c : Constants}
    {a : Cell} {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C) (n : ℕ) (k : Shell (size a)) :
    coefficient c a C τ L U n k ^ 2 ≤ normalized c a C τ (Ioo L U) k ^ 2 := by
  rw [coefficient_eq_mul ha hC, mul_pow]
  have hpow := pow_le_pow_left₀ (cut_mem c a C τ L U n k).1 (cut_mem c a C τ L U n k).2 2
  simpa only [one_pow, one_mul] using
    mul_le_mul_of_nonneg_right hpow (sq_nonneg (normalized c a C τ (Ioo L U) k))

/-- The cut captures arbitrarily close to all the installed mass at a
fixed nonempty bin. The estimate is relative to the installed bin mass. -/
theorem retained_tendsto {b : Radius} {p : Body.Calibration b} {c : Constants} {a : Cell}
    {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C)
    (hpos : 0 < volume (event c a C τ (Ioo L U)))
    (hfin : volume (event c a C τ (Ioo L U)) < ⊤) :
    Tendsto (retained c a C τ L U) atTop (𝓝 1) := by
  rw [← normalized_integralSq hpos hfin]
  refine tendsto_integral_of_dominated_convergence
    (fun k => normalized c a C τ (Ioo L U) k ^ 2) ?_ (normalized_integrableSq hfin) ?_ ?_
  · intro n
    have hc : Continuous (coefficient c a C τ L U n) :=
      (weightedCut_smooth ha hC n).continuous.const_mul _
    exact (hc.pow 2).aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact coefficient_sq_le ha hC n k
  · apply ae_of_all
    intro k
    refine tendsto_const_nhds.congr' ?_
    by_cases hk : k ∈ event c a C τ (Ioo L U)
    · filter_upwards [cut_eventually_one ha.scale hC hk] with n hn
      rw [coefficient_eq_mul ha hC, hn, one_mul]
    · exact Eventually.of_forall fun n => by simp [coefficient_eq_mul ha hC, normalized, raw, hk]

theorem retained_le_one {b : Radius} {p : Body.Calibration b} {c : Constants} {a : Cell}
    {C τ L U : ℝ} (ha : Bands p a) (hC : 0 < C)
    (hpos : 0 < volume (event c a C τ (Ioo L U)))
    (hfin : volume (event c a C τ (Ioo L U)) < ⊤) (n : ℕ) :
    retained c a C τ L U n ≤ 1 := by
  rw [← normalized_integralSq hpos hfin]
  have hi := normalized_integrableSq hfin
  refine integral_mono (hi.mono' ?_ (ae_of_all _ ?_)) hi (coefficient_sq_le ha hC n)
  · exact (((weightedCut_smooth ha hC n).continuous.const_mul
      ((Real.sqrt (mass c a C τ (Ioo L U)))⁻¹)).pow 2).aestronglyMeasurable
  · intro k
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact coefficient_sq_le ha hC n k

section Bins

open MovingFillingFamilies

variable {b : Radius} {p : Body.Calibration b} {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ}
  (F : Family p C τ m N) (c : Constants) (a : ActiveCell m)

private theorem activeBands (F : Family p C τ m N) (a : ActiveCell m) : Bands p a.val := by
  have h := F.bands (rowCell a)
  exact ⟨h.scale, h.fillingInterior, h.lowSecond, h.secondPrimary, h.primaryFilling, h.fillingHard⟩

def binCoefficient (n : ℕ) (i : Fin (N (rowCell a))) : Shell (size a.val) → ℝ :=
  coefficient c a.val C τ (F.lower ⟨rowCell a, i⟩) (F.upper ⟨rowCell a, i⟩) n

private def sharpBin (i : Fin (N (rowCell a))) : Shell (size a.val) → ℝ :=
  normalized c a.val C τ (F.bin a i)

private theorem binCoefficient_eq (n : ℕ) (i : Fin (N (rowCell a))) (k : Shell (size a.val)) :
    binCoefficient F c a n i k =
      cut c a.val C τ (F.lower ⟨rowCell a, i⟩) (F.upper ⟨rowCell a, i⟩) n k * sharpBin F c a i k :=
  coefficient_eq_mul (activeBands F a) F.constant_pos n k

private theorem binCoefficient_integrableSq (n : ℕ) (i : Fin (N (rowCell a))) :
    Integrable (fun k => binCoefficient F c a n i k ^ 2) := by
  let L := F.lower ⟨rowCell a, i⟩
  let U := F.upper ⟨rowCell a, i⟩
  obtain ⟨ho, hn, hsub⟩ := F.bin_spec a i
  obtain ⟨_, hfin⟩ := event_volume p c (activeBands F a) F.constant_pos ho hn hsub
  refine (normalized_integrableSq hfin).mono' ?_ (ae_of_all _ ?_)
  · exact ((coefficient_smooth (c := c) (τ := τ) (L := L) (U := U)
      (activeBands F a) F.constant_pos n).continuous.pow 2).aestronglyMeasurable
  · intro k
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact coefficient_sq_le (activeBands F a) F.constant_pos n k

private theorem sharpBin_apart {i j : Fin (N (rowCell a))} (hij : i ≠ j)
    (k : Shell (size a.val)) : sharpBin F c a i k = 0 ∨ sharpBin F c a j k = 0 := by
  have hs (i : Fin (N (rowCell a))) (hi : sharpBin F c a i k ≠ 0) :
      k ∈ event c a.val C τ (F.bin a i) := by
    by_contra hn
    exact hi (by simp [sharpBin, normalized, raw, hn])
  have hr (i : Fin (N (rowCell a))) (hi : sharpBin F c a i k ≠ 0) :
      Body.bandSum c k (Body.filling a.val.scale) ∈ F.bin a i :=
    (event_reads p c (activeBands F a) (F.bin_spec a i).2.2 (hs i hi)).2.1
  by_contra! h
  have hapart : Disjoint (F.bin a i) (F.bin a j) := F.bin_apart
    (Or.inr (fun he => hij (Fin.ext he)))
  exact Set.disjoint_left.mp hapart (hr i h.1) (hr j h.2)

private theorem binCoefficient_apart (n : ℕ) {i j : Fin (N (rowCell a))} (hij : i ≠ j)
    (k : Shell (size a.val)) : binCoefficient F c a n i k = 0 ∨ binCoefficient F c a n j k = 0 := by
  rcases sharpBin_apart F c a hij k with hi | hj
  · exact Or.inl (by rw [binCoefficient_eq, hi, mul_zero])
  · exact Or.inr (by rw [binCoefficient_eq, hj, mul_zero])

private theorem coherent_sq {ι X : Type*} [Fintype ι] (f : ι → X → ℝ)
    (h : ∀ ⦃i j⦄, i ≠ j → ∀ k, f i k = 0 ∨ f j k = 0)
    (z : ι → ℂ) (k : X) :
    ‖∑ i, z i * (f i k : ℂ)‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 * f i k ^ 2 := by
  classical
  by_cases he : ∃ i, f i k ≠ 0
  · obtain ⟨i, hi⟩ := he
    have hz (j : ι) (hj : j ≠ i) : f j k = 0 := (h hj k).resolve_right hi
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro j _ hj
      rw [hz j hj, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · simp
    · intro j _ hj
      rw [hz j hj, Complex.ofReal_zero, mul_zero]
    · simp
  · push Not at he
    simp [he]

/-- Diagonal Gram on the full coherent digit span. The same smoothing
parameter works for every digit in this cell. -/
theorem coherent_mass_eq (n : ℕ) (z : Fin (N (rowCell a)) → ℂ) :
    (∫ k, ‖∑ i, z i * (binCoefficient F c a n i k : ℂ)‖ ^ 2) =
      ∑ i, ‖z i‖ ^ 2 * retained c a.val C τ (F.lower ⟨rowCell a, i⟩)
        (F.upper ⟨rowCell a, i⟩) n := by
  have hp (k) := coherent_sq (binCoefficient F c a n)
    (fun _ _ hij => binCoefficient_apart F c a n hij) z k
  simp_rw [hp]
  rw [integral_finsetSum _ (fun i _ => (binCoefficient_integrableSq F c a n i).const_mul _)]
  simp_rw [integral_const_mul, retained, binCoefficient]

/-- Uniform Gram bounds over the entire coefficient space of each
installed row. The parameter may be chosen uniformly over all cells
at this fixed rounded scale. -/
theorem coherent_gram_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ActiveCell m, ∀ z : Fin (N (rowCell a)) → ℂ,
      (1 - ε) * (∑ i, ‖z i‖ ^ 2) ≤
        (∫ k, ‖∑ i, z i * (binCoefficient F c a n i k : ℂ)‖ ^ 2) ∧
      (∫ k, ‖∑ i, z i * (binCoefficient F c a n i k : ℂ)‖ ^ 2) ≤ ∑ i, ‖z i‖ ^ 2 := by
  let _ : Finite (ActiveCell m) := activeCell_finite m
  have h (a : ActiveCell m) (i : Fin (N (rowCell a))) :
      ∀ᶠ n : ℕ in atTop,
        1 - ε ≤ retained c a.val C τ (F.lower ⟨rowCell a, i⟩) (F.upper ⟨rowCell a, i⟩) n ∧
          retained c a.val C τ (F.lower ⟨rowCell a, i⟩) (F.upper ⟨rowCell a, i⟩) n ≤ 1 := by
    obtain ⟨ho, hn, hsub⟩ := F.bin_spec a i
    obtain ⟨hpos, hfin⟩ := event_volume p c (activeBands F a) F.constant_pos ho hn hsub
    have hlim := retained_tendsto (activeBands F a) F.constant_pos hpos hfin
    filter_upwards [hlim.eventually (eventually_gt_nhds (show 1 - ε < 1 by linarith))]
      with n hn
    exact ⟨hn.le, retained_le_one (activeBands F a) F.constant_pos hpos hfin n⟩
  filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr (h a))] with n hn a z
  rw [coherent_mass_eq]
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm (1 - ε)]
      exact mul_le_mul_of_nonneg_left (hn a i).1 (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hn a i).2 (sq_nonneg _)).trans_eq (mul_one _)

/-- Lebesgue squared error on the installed coherent digit span is at
most its diagonal Gram deficit. Both coefficients use the installed
denominator and the integration includes the entire filling shell. -/
theorem coherent_cut_error (n : ℕ) (z : Fin (N (rowCell a)) → ℂ) :
    (∫ k, ‖∑ i, z i * (MovingMarkerFilling.wave c a.val C τ (F.bin a i) k
          (vacancyScalarSpin (size a.val)) - (binCoefficient F c a n i k : ℂ))‖ ^ 2) ≤
      (∑ i, ‖z i‖ ^ 2) - (∫ k, ‖∑ i, z i * (binCoefficient F c a n i k : ℂ)‖ ^ 2) := by
  let diff (i : Fin (N (rowCell a))) (k : Shell (size a.val)) :=
    sharpBin F c a i k - binCoefficient F c a n i k
  have hapart : ∀ ⦃i j⦄, i ≠ j → ∀ k, diff i k = 0 ∨ diff j k = 0 := by
    intro i j hij k
    rcases sharpBin_apart F c a hij k with hi | hj
    · exact Or.inl (by simp [diff, binCoefficient_eq, hi])
    · exact Or.inr (by simp [diff, binCoefficient_eq, hj])
  have hsharp (i : Fin (N (rowCell a))) :
      AEStronglyMeasurable (sharpBin F c a i) volume ∧ Integrable (fun k => sharpBin F c a i k ^ 2) ∧
        (∫ k, sharpBin F c a i k ^ 2) = 1 := by
    obtain ⟨ho, hn, hsub⟩ := F.bin_spec a i
    obtain ⟨hpos, hfin⟩ := event_volume p c (activeBands F a) F.constant_pos ho hn hsub
    exact ⟨((raw_memLp c a.val C τ (F.bin a i) ho hfin).const_mul _).aestronglyMeasurable,
      normalized_integrableSq hfin, normalized_integralSq hpos hfin⟩
  have hle (i : Fin (N (rowCell a))) (k : Shell (size a.val)) :
      diff i k ^ 2 ≤ sharpBin F c a i k ^ 2 - binCoefficient F c a n i k ^ 2 := by
    simp only [diff, binCoefficient_eq]
    let t := cut c a.val C τ (F.lower ⟨rowCell a, i⟩) (F.upper ⟨rowCell a, i⟩) n k
    have ht : t ∈ Icc (0 : ℝ) 1 := cut_mem ..
    change (sharpBin F c a i k - t * sharpBin F c a i k) ^ 2 ≤
      sharpBin F c a i k ^ 2 - (t * sharpBin F c a i k) ^ 2
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (sharpBin F c a i k))]
  have hint (i : Fin (N (rowCell a))) : Integrable (fun k => diff i k ^ 2) := by
    have hc : Continuous (binCoefficient F c a n i) :=
      (coefficient_smooth (activeBands F a) F.constant_pos n).continuous
    refine ((hsharp i).2.1.sub (binCoefficient_integrableSq F c a n i)).mono' ?_ (ae_of_all _ ?_)
    · exact ((hsharp i).1.sub hc.aestronglyMeasurable).pow 2
    · intro k
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle i k
  have hb (i : Fin (N (rowCell a))) : (∫ k, diff i k ^ 2) ≤
      1 - retained c a.val C τ (F.lower ⟨rowCell a, i⟩) (F.upper ⟨rowCell a, i⟩) n := by
    have hi := integral_mono (hint i) ((hsharp i).2.1.sub
      (binCoefficient_integrableSq F c a n i)) (hle i)
    change (∫ k, diff i k ^ 2) ≤
      ∫ k, sharpBin F c a i k ^ 2 - binCoefficient F c a n i k ^ 2 at hi
    rwa [integral_sub (hsharp i).2.1 (binCoefficient_integrableSq F c a n i), (hsharp i).2.2] at hi
  have he (i : Fin (N (rowCell a))) (k : Shell (size a.val)) :
      MovingMarkerFilling.wave c a.val C τ (F.bin a i) k (vacancyScalarSpin (size a.val)) -
        (binCoefficient F c a n i k : ℂ) = (diff i k : ℂ) := by
    simp [MovingMarkerFilling.wave, vacancyScalarSector, sharpBin, diff]
  simp_rw [he, coherent_sq diff hapart z]
  rw [integral_finsetSum _ (fun i _ => (hint i).const_mul _), coherent_mass_eq, ← Finset.sum_sub_distrib]
  simp_rw [integral_const_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_one_sub]
  exact mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)

/-- At one fixed rounded scale the squared approximation bound can be
made arbitrarily small uniformly over every active cell and digit vector. -/
theorem coherent_cut_error_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ActiveCell m, ∀ z : Fin (N (rowCell a)) → ℂ,
      (∫ k, ‖∑ i, z i * (MovingMarkerFilling.wave c a.val C τ (F.bin a i) k
            (vacancyScalarSpin (size a.val)) - (binCoefficient F c a n i k : ℂ))‖ ^ 2) ≤
        ε * (∑ i, ‖z i‖ ^ 2) := by
  filter_upwards [coherent_gram_eventually F c ε hε] with n hn a z
  have hg := (hn a z).1
  exact (coherent_cut_error F c a n z).trans (by linarith)

end Bins

/-- For the physical Fock propagator, a whole-span approximation between
two added-leg sections transfers the short-flight exterior bound with
an additive operator-norm error. The estimate is uniform in flight time
and uses the same exterior contraction for both sections. -/
theorem shortFlight_exterior_of_section_approx {c : Constants} (x : Realized c)
    {b : Radius} (p : Body.Calibration b) (a : Cell) {G J : Hilbert}
    (P : x.H.E →L[ℂ] G.E) (hP : ‖P‖ ≤ 1) (S S₀ : J.E →L[ℂ] x.H.E)
    (t δ : ℝ) (hnear : ‖P.comp ((PressureLatePriceSpatial.propagateFilling x p a t).comp S₀)‖ ≤ δ) :
    ‖P.comp ((PressureLatePriceSpatial.propagateFilling x p a t).comp S)‖ ≤ δ + ‖S - S₀‖ := by
  let U := PressureLatePriceSpatial.propagateFilling x p a t
  have hU : ‖U‖ ≤ 1 := by
    refine U.opNorm_le_bound zero_le_one fun u => ?_
    change ‖PressureLatePriceSpatial.propagateFilling x p a t u‖ ≤ 1 * ‖u‖
    rw [(PressureLatePriceSpatial.propagateFilling_wave x p a u).norm_eq t, one_mul]
  change ‖P.comp (U.comp S)‖ ≤ δ + ‖S - S₀‖
  have he : P.comp (U.comp S) = P.comp (U.comp S₀) + P.comp (U.comp (S - S₀)) := by
    ext u
    simp
  have hdiff : ‖P.comp (U.comp (S - S₀))‖ ≤ ‖S - S₀‖ := by
    calc
      _ ≤ ‖P‖ * ‖U.comp (S - S₀)‖ := P.opNorm_comp_le _
      _ ≤ ‖U.comp (S - S₀)‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (norm_nonneg (U.comp (S - S₀)))
      _ ≤ ‖U‖ * ‖S - S₀‖ := U.opNorm_comp_le _
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU (norm_nonneg (S - S₀))
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add hnear hdiff)

/-- The bin specification allows arbitrary narrowing, at fixed cell,
calibration, and digit space. -/
theorem bins_arbitrarily_narrow {b : Radius} {p : Body.Calibration b} {C τ : ℝ}
    {m : ℕ} {N : MovingFillingFamilies.RowCell m → ℕ}
    (F : MovingFillingFamilies.Family p C τ m N) {η : ℝ} (hη : 0 < η) :
    ∃ G : MovingFillingFamilies.Family p C τ m N,
      ∀ q, Ioo (G.lower q) (G.upper q) ⊆ Ioo (F.lower q) (F.upper q) ∧
        G.upper q - G.lower q ≤ η := by
  let U := fun q => min (F.upper q) (F.lower q + η)
  have hsub (q) : Ioo (F.lower q) (U q) ⊆ Ioo (F.lower q) (F.upper q) :=
    fun _ hx => ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  refine ⟨{ constant_pos := F.constant_pos
            bands := F.bands
            lower := F.lower
            upper := U
            interval := fun q => ⟨lt_min (F.interval q).1 (lt_add_of_pos_right _ hη),
              (hsub q).trans (F.interval q).2⟩
            apart := fun q s h => (F.apart h).mono (hsub q) (hsub s) }, ?_⟩
  intro q
  exact ⟨hsub q, sub_le_iff_le_add.mpr ((min_le_right _ _).trans_eq (add_comm _ _))⟩

/-- A unit plateau in an energy bin costs an inverse bin width in its
Lipschitz constant. The record's strict inequalities alone cannot supply
a uniform Lipschitz bound for a smooth unit plateau. -/
theorem unit_cut_lipschitz_cost {f : ℝ → ℝ} {M : ℝ≥0} (hf : LipschitzWith M f)
    {L U x : ℝ} (hS : support f ⊆ Ioo L U) (hx : f x = 1) :
    1 ≤ (M : ℝ) * (U - L) := by
  have hx' : x ∈ Ioo L U := hS (by rw [mem_support, hx]; norm_num)
  have hL : f L = 0 := notMem_support.mp (fun h => (lt_irrefl L) (hS h).1)
  have h := hf.dist_le_mul x L
  rw [hx, hL, Real.dist_eq, Real.dist_eq, sub_zero, abs_one, abs_of_nonneg (sub_nonneg.mpr hx'.1.le)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx'.2.le _)
    (show 0 ≤ (M : ℝ) from NNReal.coe_nonneg M))

end QG.Scalar.Binding.PressureFillingSmoothCut
