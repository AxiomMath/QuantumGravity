import QG.Scalar.Measurements.Stations.Pulses.StationMomentShift

/-! Exact compression of a shifted quadratic on the bare writer columns. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical.StationFlags
open scoped InnerProductSpace Classical Matrix

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] {H K : Hilbert} {a : ℕ}

private theorem stationMomentCompression_entry (ha : 14 ≤ a)
    (V : (ι → ℕ) → K.E → H.E)
    (hV : ∀ m n v z, ⟪V m v,V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (R : AxisIndex ι → Module.End ℂ H.E) (hR : StationMomentLadder V R)
    (q b d : ι → Option Bit)
    (hb : ∀ k, (q k).isSome = (b k).isSome)
    (hd : ∀ k, (q k).isSome = (d k).isSome)
    (v z : K.E) (i j : AxisIndex ι) :
    ⟪stationMomentColumn V a b v, (R i * R j) (stationMomentColumn V a d z)⟫_ℂ =
      (if j.1 = i.1 then stationMomentBase a q j.1 [j.2,i.2] else 0) *
        ⟪stationMomentColumn V a b v,stationMomentColumn V a d z⟫_ℂ := by
  have hOcc (k : ι) : (b k).isSome = (d k).isSome := (hb k).symm.trans (hd k)
  have hWord :
      ⟪stationMomentColumn V a b v, (R i * R j) (stationMomentColumn V a d z)⟫_ℂ =
        (∏ k, stationMomentEntry a (b k) (d k) (stationMomentAt k [j,i])) * ⟪v,z⟫_ℂ := by
    simpa only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      using stationMomentColumns V hV R hR a b d v z [j,i]
  rw [hWord, stationMomentColumnInner hV hR ha b d hOcc]
  by_cases hbd : b = d
  · subst d
    rw [ite_eq_left rfl]
    refine congrArg (fun w : ℂ => w * ⟪v,z⟫_ℂ) ?_
    by_cases hij : j.1 = i.1
    · rw [ite_eq_left hij]
      calc
        _ = stationMomentEntry a (b j.1) (b j.1) (stationMomentAt j.1 [j,i]) := by
          refine Finset.prod_eq_single j.1 (fun k _ hk => ?_) (by simp)
          have hik : i.1 ≠ k := fun he => hk (he.symm.trans hij.symm)
          simp [stationMomentAt, hik, Ne.symm hk, (stationMomentEntry_low ha (b k)).1]
        _ = _ := by
          have hAt : stationMomentAt j.1 [j,i] = [j.2,i.2] := by
            simp [stationMomentAt, hij.symm]
          rw [hAt, stationMomentBase_two ha q b hb]
          rfl
    · rw [ite_eq_right hij]
      apply Finset.prod_eq_zero (Finset.mem_univ j.1)
      simp [stationMomentAt, Ne.symm hij, (stationMomentEntry_low ha (b j.1)).2.1]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp hbd
    have hLength : (stationMomentAt k [j,i]).length ≤ 12 := by
      by_cases hjk : j.1 = k <;> by_cases hik : i.1 = k <;> simp [stationMomentAt, hjk, hik]
    have hZero := stationMomentEntry_off ha (hOcc k) hk hLength
    rw [Finset.prod_eq_zero (Finset.mem_univ k) hZero, ite_eq_right hbd, zero_mul, mul_zero]

/-- On two bare states with the same occupied sites the shifted quadratic
has exactly the scalar matrix entry given by the weighted trace minus the shift. -/
theorem stationMomentCompression {ι σ τ : Type} [Fintype ι] [Fintype σ] [Fintype τ]
    {H K : Hilbert} {a : ℕ} (ha : 14 ≤ a) (V : (ι → ℕ) → K.E → H.E)
    (hV : ∀ m n v z, ⟪V m v,V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (R : AxisIndex ι → Module.End ℂ H.E) (hR : StationMomentLadder V R)
    (q : ι → Option Bit) (b : σ → ι → Option Bit) (d : τ → ι → Option Bit)
    (hb : ∀ t i, (q i).isSome = (b t i).isSome)
    (hd : ∀ t i, (q i).isSome = (d t i).isSome)
    (v : σ → K.E) (z : τ → K.E)
    (M : Matrix (AxisIndex ι) (AxisIndex ι) ℝ) (hM : Mᵀ = M) (μ : ℝ) :
    let u := stationMomentBare V a b v
    let w := stationMomentBare V a d z
    ⟪u, stationMomentShift R M μ w⟫_ℂ =
      (((M * stationMomentWeight a q).trace - μ : ℝ) : ℂ) * ⟪u,w⟫_ℂ := by
  intro u w
  let C := stationMomentQuadratic R (stationMomentBase a q) M
  let c : ℂ := (((M * stationMomentWeight a q).trace - μ : ℝ) : ℂ)
  have hCol (s : σ) (t : τ) :
      ⟪stationMomentColumn V a (b s) (v s), C (stationMomentColumn V a (d t) (z t))⟫_ℂ = 0 := by
    simp only [C, stationMomentQuadratic, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
      inner_smul_right, LinearMap.sub_apply, inner_sub_right, Module.End.one_apply,
      stationMomentCompression_entry ha V hV R hR q (b s) (d t) (hb s) (hd t),
      sub_self, mul_zero, Finset.sum_const_zero]
  have hBare : ⟪u, C w⟫_ℂ = 0 := by
    simp only [u, w, stationMomentBare, map_sum, sum_inner, inner_sum, hCol, Finset.sum_const_zero]
  have hShift : stationMomentShift R M μ = C + c • 1 := by
    rw [stationMomentShift, show C = _ from (stationMomentTrace ha q R M hM).1]
    simp only [c, Complex.ofReal_sub, sub_smul]
    abel
  change ⟪u, stationMomentShift R M μ w⟫_ℂ = c * ⟪u,w⟫_ℂ
  simp only [hShift, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, inner_add_right,
    inner_smul_right, hBare, zero_add]

end QG.Scalar.Measurements.Stations
