import QG.Scalar.Scattering.Collision.Generators.OrdinaryArityReserve

/-! The ordinary upper-cell reserve with the frozen active-mass cutoff. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- The ordinary kernel on the invariant masses selected by a frozen tiny leg. -/
def upperFrozenOrdinaryBlock (A : CollisionData) (c : Constants) (u : ℝ) : BlockLaw :=
  fun _ _ p q i j =>
    if invariantMass (total p) ≤ c.mass * (1+u)^(-20 : ℤ) then
      ordinaryBlock A c p q i j
    else 0

private theorem upperFrozenOrdinary_budget {c : Constants} {u : ℝ} (hu : 1 ≤ u)
    {d : ℕ} (hd : 5 ≤ d) {B : ℝ} (hB : 0 ≤ B) :
    let E := c.mass * (1+u)^(-20 : ℤ)
    B * Real.sqrt (E^d) ≤ ordinaryArityBudget (c.vertex*E) d →
    B * Real.sqrt ((c.mass*u)^d) ≤ ordinaryArityBudget (c.vertex*c.mass) d := by
  intro E hBudget
  let s := 1+u
  let τ : ℝ := 21*((d : ℝ)/2)
  let q : ℝ := (d : ℝ)-2-1/4
  let J : ℝ := Real.exp (-(d : ℝ)^3) / (d+1)
  have hc : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hv := vertex_pos c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hs₁ : 1 ≤ s := by dsimp only [s]; linarith
  have hs : 0 < s := zero_lt_one.trans_le hs₁
  have hE : 0 < E := by dsimp only [E]; positivity
  have hD : 0 ≤ c.mass*u := mul_nonneg hc.le hu₀
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hEM : E * s ^ (21 : ℝ) = c.mass*s := by
    change c.mass * s^(-20 : ℤ) * s^(21 : ℝ) = _
    rw [show (21 : ℝ) = ((21 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, mul_assoc,
      ← zpow_add₀ hs.ne']
    norm_num
  have hsqrt (t : ℝ) (ht : 0 ≤ t) : Real.sqrt (t^d) = t^((d : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
    congr 1
    ring
  have hscale : Real.sqrt ((c.mass*u)^d) ≤ Real.sqrt (E^d) * s^τ := by
    rw [hsqrt _ hD, hsqrt _ hE.le]
    calc
      _ ≤ (c.mass*s)^((d : ℝ)/2) :=
        Real.rpow_le_rpow hD (mul_le_mul_of_nonneg_left (by dsimp only [s]; linarith) hc.le)
          (by positivity)
      _ = _ := by
        rw [← hEM, Real.mul_rpow hE.le (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le]
  have hEval : c.vertex*E = (c.vertex*c.mass) * s^(-20 : ℝ) := by
    change c.vertex * (c.mass * s^(-20 : ℤ)) = _
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, mul_assoc]
  have hExp : (-20)*q + τ ≤ 0 := by
    have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [q, τ]
    linarith
  have hBudgetScale : ordinaryArityBudget (c.vertex*E) d * s^τ ≤
      ordinaryArityBudget (c.vertex*c.mass) d := by
    change (J * (c.vertex*E)^q) * s^τ ≤ J * (c.vertex*c.mass)^q
    calc
      _ = (J * (c.vertex*c.mass)^q) * s^((-20)*q+τ) := by
        rw [hEval, Real.mul_rpow (mul_nonneg hv.le hc.le) (Real.rpow_nonneg hs.le _),
          ← Real.rpow_mul hs.le, Real.rpow_add hs]
        ring
      _ ≤ _ := mul_le_of_le_one_right
        (mul_nonneg hJ (Real.rpow_nonneg (mul_nonneg hv.le hc.le) _))
        (Real.rpow_le_one_of_one_le_of_nonpos hs₁ hExp)
  calc
    _ ≤ B * (Real.sqrt (E^d) * s^τ) := mul_le_mul_of_nonneg_left hscale hB
    _ = (B * Real.sqrt (E^d)) * s^τ := by ring
    _ ≤ ordinaryArityBudget (c.vertex*E) d * s^τ :=
      mul_le_mul_of_nonneg_right hBudget (Real.rpow_nonneg hs.le _)
    _ ≤ _ := hBudgetScale

set_option maxHeartbeats 1400000 in
/-- Each frozen ordinary entry consumes one arity share independently of
the upper-cell endpoint, while both vectors use the full lab-energy cutoff. -/
theorem exists_upperFrozenOrdinary_arity_reserve (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ {c : Constants} {x : Realized c} (p : Packets x) (a b n : ℕ),
        let d := 2+a+(2+b)
        5 ≤ d → ∀ (u : ℝ) (v w : x.H.E), 1 ≤ u →
        let D := c.mass*u
        boundedEnergy x D v → boundedEnergy x D w →
        ‖lifted p (upperFrozenOrdinaryBlock A c u) (2+a) (2+b) n v w‖ ≤
          ordinaryArityBudget (c.vertex*c.mass) d *
            ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} v‖ *
            ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} w‖ := by
  have hPointwise (a b : ℕ) :=
    exists_norm_energyNormalizedOrdinary_bound (2+a) (2+b) (by omega) (by omega)
  choose K hK hPointwise using hPointwise
  obtain ⟨R, hAnti, hPos, hCap, hBudget⟩ := exists_ordinary_arity_mass_budget K hK cap hcap
  refine ⟨R, hAnti, hPos, hCap, ?_⟩
  intro A hA c x p a b n d hd u v w hu D hv hw
  let E := c.mass * (1+u)^(-20 : ℤ)
  let M := upperFrozenOrdinaryBlock A c u
  let W : KernelRS (2+a) (2+b) := fun p q i j =>
    if invariantMass (total p) ≤ c.mass * (1+u)^(-20 : ℤ) then
      energyNormalizedOrdinary A c p q i j
    else 0
  have hc : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have hD : 0 ≤ D := mul_nonneg hc.le hu₀
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨B, hB, hmass, hnorm⟩ := hBudget a b hd c E hE
  have hW (i : Spins (2+a)) (j : Spins (2+b)) :
      Measurable (fun z : Shell (2+a) × Shell (2+b) => W z.1 z.2 i j) := by
    have hm : Measurable (fun z : Shell (2+a) × Shell (2+b) => invariantMass (total z.1)) := by
      unfold invariantMass minkowski total nullVec
      fun_prop
    exact (measurable_energyNormalizedOrdinary A c i j).ite
      (measurableSet_le hm measurable_const) measurable_const
  have hMW (i : Spins (2+a)) (j : Spins (2+b)) :
      ∀ᵐ z ∂p.measure (2+a) (2+b), M (2+a) (2+b) z.1 z.2 i j =
        W z.1 z.2 i j * (Real.sqrt (activeEnergyProduct z.1) * Real.sqrt (activeEnergyProduct z.2) : ℝ) := by
    filter_upwards with z
    by_cases hcut : invariantMass (total z.1) ≤ c.mass * (1+u)^(-20 : ℤ)
    · simpa only [M, W, upperFrozenOrdinaryBlock, ite_eq_left hcut] using
        ordinaryBlock_eq_energyNormalized_mul A c (by omega) (by omega) z.1 z.2 i j
    · simp only [M, W, upperFrozenOrdinaryBlock, ite_eq_right hcut, zero_mul]
  have hpoint (p' : Shell (2+a)) (q' : Shell (2+b)) (i : Spins (2+a)) (j : Spins (2+b))
      (hP : total p' = total q') : ‖W p' q' i j‖ * invariantMass (total p')^(a+b) ≤ B := by
    by_cases hcut : invariantMass (total p') ≤ c.mass * (1+u)^(-20 : ℤ)
    · by_cases hwin : ordinaryWindow A c p' q' = 0
      · simpa only [W, ite_eq_left hcut, energyNormalizedOrdinary, ordinaryBlock, hwin,
          Complex.ofReal_zero, zero_mul, zero_div, norm_zero] using hB
      have hm := ordinaryWindow_mass_pos A c (by omega) (by omega) p' q' hwin
      have hR := ordinaryWindow_mass_scale_lt A c p' q' hwin
      simp only [W, ite_eq_left hcut]
      exact (mul_le_mul_of_nonneg_right (hPointwise a b A c p' q' i j hP)
        (pow_nonneg hm.le _)).trans (hmass _ hm hcut (hR.trans_le (hA d)))
    · simpa only [W, ite_eq_right hcut, norm_zero, zero_mul] using hB
  have hLift := lifted_le_of_balanced_pointwise p a b M W n v w hD hv hw hW hMW hB hpoint
  let L := ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
    (Real.sqrt ((occupationRestMeasure a univ).toReal) *
      Real.sqrt ((occupationRestMeasure b univ).toReal) * B)
  have hL : 0 ≤ L := by unfold L; positivity
  have hnorm' : L * Real.sqrt (E^d) ≤ ordinaryArityBudget (c.vertex*E) d := by
    simpa only [L, mul_assoc] using hnorm
  have hCoeff : L * Real.sqrt (D^d) ≤ ordinaryArityBudget (c.vertex*c.mass) d :=
    upperFrozenOrdinary_budget hu hd hL hnorm'
  have hLift' : ‖lifted p M (2+a) (2+b) n v w‖ ≤
      (L * Real.sqrt (D^d)) * ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} v‖ *
        ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} w‖ := by
    simpa only [L, mul_assoc] using hLift
  exact hLift'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _))
    (norm_nonneg _))

end QG.Scalar.Scattering
