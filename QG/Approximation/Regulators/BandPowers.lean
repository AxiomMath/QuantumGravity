import QG.Approximation.Regulators.NumberGraphs
import QG.Approximation.Regulators.StepOrder
import QG.Spectral.Atoms

/-! High coordinates of a band flight are scalar. Split the number bound at the band edge without using an inverse power of the exterior slope. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral Recognition

variable {H : Hilbert} {n r p : ℕ} {E : Spectrum H} {x : H.E} {e R : ℝ}

theorem eigen_borel (h : Graph E.operator x (e • x)) {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    E.bounded f x = f e • x := by
  apply graphUnique (graphBounded E hf x)
  refine (graphCongr E hf.1 (measurable_const (a := f e)) ?_).mpr (graphConst _ _ _)
  exact ((eigenLaw E e x).mp h).mono fun _ he => congrArg f he

def heatFactor (ζ : Cutoffs.Date) (e : ℝ) := Complex.exp (-ζ.val * (max 0 e : ℝ))

theorem heat_bound (ζ : Cutoffs.Date) (e : ℝ) : ‖heatFactor ζ e‖ ≤ 1 := by
  simpa only [heatFactor,Cutoffs.flightFactor,zero_div,Complex.ofReal_zero,mul_zero,add_zero]
    using Cutoffs.flightBound ζ 1 0 e

theorem heat_borel (ζ : Cutoffs.Date) : IsBoundedBorel (heatFactor ζ) :=
  ⟨by unfold heatFactor; fun_prop,1,heat_bound ζ⟩

variable (b : HilbertBasis (Occupation n) ℂ H.E)

theorem eigen_flight (ζ : Cutoffs.Date) (x : H.E) {j : Occupation n}
    (h : Graph E.operator (b j) (e • b j)) : ‖b.repr (flight E ζ x) j‖ ≤ ‖b.repr x j‖ := by
  change ‖b.repr (E.bounded (heatFactor ζ) x) j‖ ≤ _
  rw [b.repr_apply_apply,← ContinuousLinearMap.adjoint_inner_left,boundedAdj E (heat_borel ζ),
    eigen_borel h (bbStar (heat_borel ζ)),inner_smul_left,b.repr_apply_apply,norm_mul]
  simpa using mul_le_mul_of_nonneg_right (heat_bound ζ e) (norm_nonneg ⟪b j,x⟫_ℂ)

def bandPower (r p : ℕ) : ℝ := (1 + (r:ℝ))^p

theorem bandPower_pos (r p : ℕ) : 0 < bandPower r p := by unfold bandPower; positivity

theorem low_power (r p : ℕ) (x : H.E) (s : Finset (Occupation n))
    (hs : ∀ i ∈ s, level i ≤ r ∨ b.repr x i = 0) :
    ∑ i ∈ s, ‖(↑(shiftLevel i ^ (p:ℝ)) : ℂ) * b.repr x i‖^2 ≤
      (bandPower r p * ‖x‖)^2 := by
  rw [mul_pow]
  have he : ∑ i ∈ s, ‖b.repr x i‖^2 ≤ ‖x‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (b.repr x) s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rcases hs i hi with h|h
  · have hle : shiftLevel i ≤ 1 + (r:ℝ) := add_le_add le_rfl (Nat.cast_le.mpr h)
    have hn := (shiftLevel_pos i).le
    rw [norm_mul,mul_pow,Complex.norm_real,Real.rpow_natCast,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ hn hle p) 2) (sq_nonneg _)
  simp [h]

theorem band_flight (hp : E.nonnegative)
    (he : ∀ i, r < level i → ∃ e : ℝ, Graph E.operator (b i) (e • b i)) :
    FlightOrder b 1 (fun p => bandPower r p + 1) E := by
  refine ⟨hp,fun p => add_nonneg (bandPower_pos ..).le zero_le_one,?_⟩
  intro p ζ x Y hx
  rw [one_mul] at hx
  have hk := bandPower_pos r p
  have hY := hx.nonneg
  apply (weightBoundIff b shiftLevel p (flight E ζ x) (by positivity)).mpr
  intro s
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => level i ≤ r)]
  have hl := low_power b r p (flight E ζ x) (s.filter fun i => level i ≤ r)
    (fun _ hi => Or.inl (Finset.mem_filter.mp hi).2)
  have hn := mul_le_mul_of_nonneg_left ((flight_norm_le E ζ x).trans hx.norm) hk.le
  have hu := (weightBoundIff b shiftLevel p x hY).mp hx (s.filter fun i => ¬level i ≤ r)
  have ha : ∑ i ∈ s.filter (fun i => ¬level i ≤ r),
      ‖(↑(shiftLevel i ^ (p:ℝ)) : ℂ) * b.repr (flight E ζ x) i‖^2 ≤ Y^2 := by
    refine le_trans (Finset.sum_le_sum ?_) hu
    intro i hi
    obtain ⟨e,he⟩ := he i (lt_of_not_ge (Finset.mem_filter.mp hi).2)
    rw [norm_mul,norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (eigen_flight b ζ x he) (norm_nonneg _)) _
  exact (add_le_add (hl.trans (pow_le_pow_left₀ (by positivity) hn 2)) ha).trans
    (by nlinarith [mul_nonneg hk.le (sq_nonneg Y)])

end QG.Approximation
