import QG.Scalar.Scattering.Collision.Generators.OrdinaryArityReserve

/-! The exact energy price at each fixed ordinary degree, before the
quarter power is spent to make the all-degree reserve summable. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

private theorem rpow_log_mass_le {α z U : ℝ} (hα : 0 < α) (hz : 0 < z) (hzu : z ≤ U)
    (hU : U ≤ 1) (b : ℕ) :
    z^α * (1 + Real.log (1/z))^b ≤
      (Real.exp α * b.factorial / α^b) * U^α * (1 + |Real.log U|)^b := by
  have hU₀ : 0 < U := hz.trans_le hzu
  let t := z/U
  have ht : 0 < t := div_pos hz hU₀
  have ht₁ : t ≤ 1 := (div_le_one hU₀).2 hzu
  let v := -Real.log t
  have hv : 0 ≤ v := neg_nonneg.mpr (Real.log_nonpos ht.le ht₁)
  have hzt : z = U*t := by dsimp [t]; field_simp
  have hlog : 1 + Real.log (1/z) ≤ (1 + |Real.log U|) * (1+v) := by
    rw [one_div, Real.log_inv, hzt, Real.log_mul hU₀.ne' ht.ne']
    have he := mul_nonneg (abs_nonneg (Real.log U)) hv
    dsimp only [v] at he ⊢
    nlinarith only [he, neg_le_abs (Real.log U)]
  have hnon : 0 ≤ 1 + Real.log (1/z) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos hz.le (hzu.trans hU)]
  have hexp := Real.pow_div_factorial_le_exp (α*(1+v)) (by positivity) b
  have hrel : (1+v)^b ≤ Real.exp (α*(1+v)) * b.factorial / α^b := by
    rw [le_div_iff₀ (pow_pos hα _), mul_comm ((1+v)^b), ← mul_pow,
      ← div_le_iff₀ (by positivity : 0 < (b.factorial : ℝ))]
    exact hexp
  have hb : t^α * (1+v)^b ≤ Real.exp α * b.factorial / α^b := by
    refine (mul_le_mul_of_nonneg_left hrel (Real.rpow_nonneg ht.le _)).trans_eq ?_
    rw [Real.rpow_def_of_pos ht]
    have he : Real.log t * α + α * (1+v) = α := by unfold v; ring
    rw [mul_div_assoc, ← mul_assoc, ← Real.exp_add, he, mul_div_assoc]
  calc
    _ ≤ z^α * ((1 + |Real.log U|) * (1+v))^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hlog _) (Real.rpow_nonneg hz.le _)
    _ = (t^α * (1+v)^b) * U^α * (1 + |Real.log U|)^b := by
      nth_rw 1 [hzt]
      rw [Real.mul_rpow hU₀.le ht.le, mul_pow]
      ring
    _ ≤ _ := by gcongr

/-- A fixed ordinary block has the exact valence-minus-two power on
small lab-energy bands. The estimate is uniform in the packet vectors,
spectators and collision data with the prescribed ordinary windows. -/
theorem exists_ordinary_lifted_exact_degree (c : Constants) (a b : ℕ)
    (hd : 5 ≤ 2+a+(2+b)) :
    let d := 2+a+(2+b)
    ∃ J : ℝ, 0 ≤ J ∧
      ∀ {x : Realized c} (p : Packets x) (A : CollisionData) (n : ℕ)
        (D : ℝ) (u v : x.H.E), 0 < D → c.vertex*D ≤ 1 →
        boundedEnergy x D u → boundedEnergy x D v →
        ‖lifted p (fun _ _ => ordinaryBlock A c) (2+a) (2+b) n u v‖ ≤
          J * ((c.vertex*D)^(d-2) * (1 + |Real.log (c.vertex*D)|)^((d-2)*d+d)) *
            ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} u‖ *
            ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} v‖ := by
  intro d
  obtain ⟨K, hK, hLift⟩ := exists_ordinary_lifted_energyBand a b
  let α : ℝ := (d : ℝ)/2-2
  let β : ℕ := (d-2)*d+d
  have hα : 0 < α := by
    have hdf : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [α]
    linarith
  let C := Real.exp α * β.factorial / α^β
  let H := ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
    (Real.sqrt ((occupationRestMeasure a Set.univ).toReal) *
      Real.sqrt ((occupationRestMeasure b Set.univ).toReal))
  let J := H * (K * 2^d * C)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (Real.exp_pos α).le (Nat.cast_nonneg _)) (pow_nonneg hα.le _)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨J, mul_nonneg hH (mul_nonneg (mul_nonneg hK (by positivity)) hC), ?_⟩
  intro x p A n D u v hD hU hu hv
  let U := c.vertex*D
  let Z := ((K*2^d) * c.vertex^((d : ℝ)/2) * C) * U^α * (1 + |Real.log U|)^β
  have hU₀ : 0 < U := mul_pos (vertex_pos c) hD
  have hvertex : 0 ≤ c.vertex^((d : ℝ)/2) := Real.rpow_nonneg (vertex_pos c).le _
  have hKvertex : 0 ≤ (K*2^d) * c.vertex^((d : ℝ)/2) :=
    mul_nonneg (mul_nonneg hK (by positivity)) hvertex
  have hZ : 0 ≤ Z := mul_nonneg
    (mul_nonneg (mul_nonneg hKvertex hC) (Real.rpow_nonneg hU₀.le _)) (by positivity)
  have hmajor (m : ℝ) (hm : 0 < m) (hmD : m ≤ D) :
      normalizedOrdinaryEnvelope K c d m * m^(a+b) ≤ Z := by
    have hsum : a+b = d-4 := by dsimp only [d]; omega
    have hz : 0 < c.vertex*m := mul_pos (vertex_pos c) hm
    have hzu : c.vertex*m ≤ U := mul_le_mul_of_nonneg_left hmD (vertex_pos c).le
    rw [hsum]
    refine (normalizedOrdinaryEnvelope_mass_budget hK hm c d (by omega) (hzu.trans hU)).trans ?_
    change (K * 2^d) * c.vertex ^ ((d : ℝ)/2) *
      (c.vertex*m)^α * (1+Real.log (1/(c.vertex*m)))^β ≤ Z
    calc
      _ ≤ ((K*2^d) * c.vertex^((d : ℝ)/2)) *
          (C * U^α * (1+|Real.log U|)^β) := by
        rw [mul_assoc ((K*2^d) * c.vertex^((d : ℝ)/2))]
        exact mul_le_mul_of_nonneg_left (rpow_log_mass_le hα hz hzu hU β) hKvertex
      _ = Z := by dsimp only [Z]; ring
  have h := hLift p A n u v D hD.le hu hv Z hZ (fun m hm hmD _ => hmajor m hm hmD)
  have hscale : H * Z * Real.sqrt (D^d) = J * (U^(d-2) * (1+|Real.log U|)^β) := by
    have hs : Real.sqrt (D^d) = D^((d : ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]
      congr 1
      ring
    have hexp : (d : ℝ)/2+α = ((d-2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ d)]
      dsimp only [α]
      push_cast
      ring
    dsimp only [Z, J]
    have hUhalf : U ^ ((d : ℝ)/2) = c.vertex ^ ((d : ℝ)/2) * D ^ ((d : ℝ)/2) :=
      Real.mul_rpow (vertex_pos c).le hD.le
    rw [hs, ← Real.rpow_natCast U (d-2), ← hexp, Real.rpow_add hU₀, hUhalf]
    ring
  rw [← show U = c.vertex*D by rfl, ← show β = (d-2)*d+d by rfl, ← hscale]
  exact h.trans_eq (by dsimp only [H, d]; ring)

end QG.Scalar.Scattering
