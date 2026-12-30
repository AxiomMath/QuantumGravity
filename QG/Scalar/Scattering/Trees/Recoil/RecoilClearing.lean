import QG.Scalar.Scattering.Trees.Recoil.RecoilRational

/-! Polynomial inputs for a denominator-cleared unit-energy recoil calculation. -/

namespace QG.Scalar.Scattering.RecoilClearing
open ScalarModel Polynomial
open scoped Polynomial

variable {R : Type*} [CommRing R]

/-- The common denominator used for each non-singleton propagator and screen. -/
def denominator (r : R) : R := r ^ 2 * (1 - r ^ 2) * (1 + r ^ 2) ^ 2

theorem denominator_pos {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : 0 < denominator r := by
  have h₀ := hr.1
  have h₁ := (recoil_eta_mem hr).1
  unfold denominator
  positivity

/-- Numerator of the inverse pair square after multiplication by the common denominator.
The supplied constants are `1/2` and `1/4` in the coefficient ring. -/
def pairInverseNumer (r half quarter : R) : PairIndex 2 3 → PairIndex 2 3 → R
  | .inl _, .inl _ => -quarter * denominator r
  | .inl _, .inr j | .inr j, .inl _ =>
      if j = 0 then half * r ^ 2 * (1 + r ^ 2) ^ 2 else r ^ 2 * (1 - r ^ 2) * (1 + r ^ 2)
  | .inr i, .inr j =>
      if i = 0 ∨ j = 0 then -half * r ^ 2 * (1 + r ^ 2) ^ 2
      else -quarter * (1 - r ^ 2) * (1 + r ^ 2) ^ 2

private theorem pairInverseNumer_mul (r : ℝ) (a b : PairIndex 2 3) :
    pairInverseNumer r (1 / 2) (1 / 4) a b * recoilPairSquare r a b = denominator r := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [pairInverseNumer, recoilPairSquare] <;> (try split_ifs) <;> simp only [denominator] <;> ring

theorem pairInverseNumer_real {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {a b : PairIndex 2 3} (hab : a ≠ b) :
    pairInverseNumer r (1 / 2) (1 / 4) a b =
      denominator r * (squareMass (fiveShape 1 (1 - r ^ 2)) {a, b})⁻¹ := by
  have hne := fiveShape_pairs 1 (1 - r ^ 2) zero_lt_one (recoil_eta_mem hr) a b hab
  rw [fiveShape_unit_pair_square hr hab] at hne ⊢
  rw [← pairInverseNumer_mul r a b, mul_assoc, mul_inv_cancel₀ hne, mul_one]

private def legs : List (PairIndex 2 3) := [.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]

private theorem mem_legs (a : PairIndex 2 3) : a ∈ legs := by
  rcases a with i | i <;> fin_cases i <;> simp [legs]

/-- The 2-element side of an internal cut, found using the fixed finite leg list. -/
def internalPair (A : Finset (PairIndex 2 3)) : Option (PairIndex 2 3 × PairIndex 2 3) :=
  let B := if A.card = 2 then A else Aᶜ
  (legs.flatMap fun a => legs.map fun b => (a, b)).find? fun (a, b) =>
    decide (a ≠ b ∧ B = {a, b})

private theorem internalPair_exists (A : Finset (PairIndex 2 3))
    (hA : A ∈ internal (PairIndex 2 3)) :
    ∃ a b, internalPair A = some (a, b) ∧ a ≠ b ∧ (if A.card = 2 then A else Aᶜ) = {a, b} := by
  have hcard : Fintype.card (PairIndex 2 3) = 5 := by simp [PairIndex]
  have hB : (if A.card = 2 then A else Aᶜ).card = 2 := by
    split_ifs with h
    · exact h
    · have hbound := (Finset.mem_filter.mp hA).2
      rw [Finset.card_compl]
      omega
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hB
  cases h : internalPair A with
  | none =>
    unfold internalPair at h
    have hn := List.find?_eq_none.mp h (a, b)
      (List.mem_flatMap.mpr ⟨a, mem_legs a, List.mem_map.mpr ⟨b, mem_legs b, rfl⟩⟩)
    exact (hn (decide_eq_true ⟨hab, he⟩)).elim
  | some p =>
    rcases p with ⟨a', b'⟩
    have hp := h
    unfold internalPair at hp
    have hcheck := List.find?_some hp
    exact ⟨a', b', rfl, of_decide_eq_true hcheck⟩

/-- Executable cleared inverse for any internal set. Its value on other sets is immaterial. -/
def internalInverseNumer (r half quarter : R) (A : Finset (PairIndex 2 3)) : R :=
  match internalPair A with
  | some (a, b) => pairInverseNumer r half quarter a b
  | none => 0

theorem internalInverseNumer_real {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (A : Finset (PairIndex 2 3)) (hA : A ∈ internal (PairIndex 2 3)) :
    internalInverseNumer r (1 / 2) (1 / 4) A =
      denominator r * (squareMass (fiveShape 1 (1 - r ^ 2)) A)⁻¹ := by
  obtain ⟨a, b, he, hab, hpair⟩ := internalPair_exists A hA
  rw [internalInverseNumer, he]
  change pairInverseNumer r (1 / 2) (1 / 4) a b = _
  rw [pairInverseNumer_real hr hab, ← hpair]
  split_ifs
  · rfl
  · rw [fiveShape_unit_square_compl hr A]

/-- Raw lower-index signed four-momenta with the half supplied in the coefficient ring. -/
def momentum (r half : R) : PairIndex 2 3 → Index → R :=
  Sum.elim ![![-1, 0, 0, 1], ![-1, 0, 0, -1]]
    ![![1 - r ^ 2, 0, -(1 - r ^ 2), 0],
      ![half * (1 + r ^ 2), -r, half * (1 - r ^ 2), 0],
      ![half * (1 + r ^ 2), r, half * (1 - r ^ 2), 0]]

theorem momentum_real {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (a : PairIndex 2 3) (μ : Index) :
    momentum r (1 / 2) a μ = minkowski (fiveShape 1 (1 - r ^ 2) a) (unit4 μ) := by
  have h := fiveShape_unit_sum_lower hr {a} μ
  simp only [Finset.sum_singleton] at h
  rw [h]
  rcases a with i | i <;> fin_cases i <;> fin_cases μ <;>
    norm_num [momentum, recoilMomentum] <;> ring

private def beamEntry (μ ν : Index) : R := if μ = 3 ∧ ν = 3 then 1 else 0

private def hardAxisNumer (r sign : R) : Index → R := ![0, 1 - r ^ 2, sign * (2 * r), 0]

private def hardMetricNumer (r sign : R) (μ ν : Index) : R :=
  r ^ 2 * (1 - r ^ 2) *
    ((1 + r ^ 2) ^ 2 * beamEntry μ ν - hardAxisNumer r sign μ * hardAxisNumer r sign ν)

/-- Metric seed with its `√2` normalization removed and then multiplied by `D`. -/
def metricNumer (r : R) : PairIndex 2 3 → Index → Index → R :=
  Sum.elim (fun _ _ _ => 0)
    ![fun μ ν => denominator r * (beamEntry μ ν - if μ = 1 ∧ ν = 1 then 1 else 0),
      hardMetricNumer r 1, hardMetricNumer r (-1)]

private theorem spatialPolarization_zero_left (T : Mat3) (j : Index) :
    (spatialPolarization T).1 0 j = 0 := rfl

private theorem spatialPolarization_zero_right (T : Mat3) (i : Index) :
    (spatialPolarization T).1 i 0 = 0 := by refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem spatialPolarization_succ (T : Mat3) (i j : Axis) :
    (spatialPolarization T).1 i.succ j.succ = ↑(T i j) := rfl

private theorem axis_apply (i j : Axis) : axis i j = if j = i then 1 else 0 := by
  simp [axis, PiLp.single_apply]

theorem metricNumer_real {r : ℝ} (hr : 0 ≤ r) (a : PairIndex 2 3) (μ ν : Index) :
    (↑(metricNumer r a μ ν) : ℂ) =
      ↑(denominator r * Real.sqrt 2) * (fiveScreen (1 - r ^ 2) a).1 μ ν := by
  rcases a with i | l
  · simp [metricNumer, fiveScreen, scalarMode]
  rw [fiveScreen_unit_rational hr]
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [spatialPolarization_zero_left, mul_zero]
    fin_cases l <;> simp [metricNumer, hardMetricNumer, beamEntry, hardAxisNumer]
  refine Fin.cases ?_ (fun j => ?_) ν
  · simp only [spatialPolarization_zero_right, mul_zero]
    fin_cases l <;> simp [metricNumer, hardMetricNumer, beamEntry, hardAxisNumer]
  rw [spatialPolarization_succ, ← Complex.ofReal_mul]
  congr 1
  have hd : (1 + r ^ 2) ≠ 0 := by positivity
  have ht : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    norm_num [metricNumer, hardMetricNumer, beamEntry, hardAxisNumer, denominator,
      recoilScreenNumer, recoilScreenDenom, recoilScreenAxisNumer, axis_apply,
      Matrix.of_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] <;>
    field_simp [hd, ht]

section Polynomial
local notation "Xq" => (Polynomial.X : ℚ[X])

noncomputable def denominatorPoly : ℚ[X] := denominator Xq
noncomputable def internalInversePoly (A : Finset (PairIndex 2 3)) : ℚ[X] :=
  internalInverseNumer Xq (C (1 / 2 : ℚ)) (C (1 / 4 : ℚ)) A
noncomputable def momentumPoly (a : PairIndex 2 3) (μ : Index) : ℚ[X] :=
  momentum Xq (C (1 / 2 : ℚ)) a μ
noncomputable def metricPoly (a : PairIndex 2 3) (μ ν : Index) : ℚ[X] := metricNumer Xq a μ ν

theorem denominatorPoly_eval (φ : ℚ →+* R) (r : R) :
    denominatorPoly.eval₂ φ r = denominator r := by
  simp [denominatorPoly, denominator, eval₂_sub, eval₂_mul, eval₂_pow]

theorem map_pairInverseNumer {S : Type*} [CommRing S] (φ : R →+* S)
    (r half quarter : R) (a b : PairIndex 2 3) :
    φ (pairInverseNumer r half quarter a b) = pairInverseNumer (φ r) (φ half) (φ quarter) a b := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [pairInverseNumer] <;> (try split_ifs) <;> simp [denominator]

theorem internalInversePoly_eval (φ : ℚ →+* R) (r : R) (A : Finset (PairIndex 2 3)) :
    (internalInversePoly A).eval₂ φ r = internalInverseNumer r (φ (1 / 2)) (φ (1 / 4)) A := by
  unfold internalInversePoly internalInverseNumer
  cases h : internalPair A with
  | none => simp
  | some p =>
    obtain ⟨a, b⟩ := p
    simpa only [coe_eval₂RingHom, eval₂_X, eval₂_C] using
      map_pairInverseNumer (eval₂RingHom φ r) Xq (C (1 / 2 : ℚ)) (C (1 / 4 : ℚ)) a b

theorem momentumPoly_eval (φ : ℚ →+* R) (r : R) (a : PairIndex 2 3) (μ : Index) :
    (momentumPoly a μ).eval₂ φ r = momentum r (φ (1 / 2)) a μ := by
  rcases a with i | i <;> fin_cases i <;> fin_cases μ <;>
    simp [momentumPoly, momentum, eval₂_sub, eval₂_neg, eval₂_mul]

theorem map_metricNumer {S : Type*} [CommRing S] (φ : R →+* S)
    (r : R) (a : PairIndex 2 3) (μ ν : Index) :
    φ (metricNumer r a μ ν) = metricNumer (φ r) a μ ν := by
  rcases a with i | i
  · simp [metricNumer]
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [metricNumer, hardMetricNumer, beamEntry, hardAxisNumer, denominator, map_ofNat]

theorem metricPoly_eval (φ : ℚ →+* R) (r : R) (a : PairIndex 2 3) (μ ν : Index) :
    (metricPoly a μ ν).eval₂ φ r = metricNumer r a μ ν := by
  simpa only [metricPoly, coe_eval₂RingHom, eval₂_X] using
    map_metricNumer (eval₂RingHom φ r) Xq a μ ν

private theorem degree_sub_sq : (1 - Xq ^ 2).natDegree ≤ 2 :=
  (natDegree_sub_le _ _).trans (by simp)

private theorem degree_add_sq : (1 + Xq ^ 2).natDegree ≤ 2 := by simp

private theorem degree_add_sq_pow : ((1 + Xq ^ 2) ^ 2).natDegree ≤ 4 :=
  natDegree_pow_le_of_le 2 degree_add_sq

private theorem degree_sq : (Xq ^ 2).natDegree ≤ 2 := by simp

theorem denominatorPoly_degree : denominatorPoly.natDegree ≤ 8 :=
  natDegree_mul_le_of_le (natDegree_mul_le_of_le degree_sq degree_sub_sq) degree_add_sq_pow

set_option maxHeartbeats 600000 in
theorem internalInversePoly_degree (A : Finset (PairIndex 2 3)) :
    (internalInversePoly A).natDegree ≤ 8 := by
  have hconst : (C (-(1 / 4) : ℚ) * denominator Xq).natDegree ≤ 8 :=
    (natDegree_C_mul_le _ _).trans denominatorPoly_degree
  have hprod (c : ℚ) : (C c * Xq ^ 2 * (1 + Xq ^ 2) ^ 2).natDegree ≤ 8 :=
    (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans degree_sq) degree_add_sq_pow).trans
      (show 6 ≤ 8 by decide)
  have hhard : (Xq ^ 2 * (1 - Xq ^ 2) * (1 + Xq ^ 2)).natDegree ≤ 8 :=
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le degree_sq degree_sub_sq) degree_add_sq).trans
      (show 6 ≤ 8 by decide)
  have hrecoil : (C (-(1 / 4) : ℚ) * (1 - Xq ^ 2) * (1 + Xq ^ 2) ^ 2).natDegree ≤ 8 :=
    (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans degree_sub_sq) degree_add_sq_pow).trans
      (show 6 ≤ 8 by decide)
  unfold internalInversePoly internalInverseNumer
  cases internalPair A with
  | none => simp
  | some p =>
    obtain ⟨a, b⟩ := p
    rcases a with i | i <;> rcases b with j | j
    · simpa only [pairInverseNumer, ← map_neg] using hconst
    · simp only [pairInverseNumer]
      split_ifs
      · exact hprod (1 / 2)
      · exact hhard
    · simp only [pairInverseNumer]
      split_ifs
      · exact hprod (1 / 2)
      · exact hhard
    · simp only [pairInverseNumer, ← map_neg]
      split_ifs
      · exact hprod (-(1 / 2))
      · exact hrecoil

theorem momentumPoly_degree (a : PairIndex 2 3) (μ : Index) :
    (momentumPoly a μ).natDegree ≤ 2 := by
  rcases a with i | i <;> fin_cases i <;> fin_cases μ <;>
    norm_num [momentumPoly, momentum, natDegree_C_mul, degree_sub_sq]
  all_goals rw [natDegree_sub]; exact degree_sub_sq

private theorem hardAxisNumer_degree (sign : ℚ[X]) (hs : sign.natDegree = 0) (μ : Index) :
    (hardAxisNumer Xq sign μ).natDegree ≤ 2 := by
  fin_cases μ <;> norm_num [hardAxisNumer, degree_sub_sq]
  apply (natDegree_mul_le (p := sign) (q := 2 * Xq)).trans
  rw [hs, zero_add]
  exact (natDegree_mul_le (p := 2) (q := Xq)).trans (by simp)

private theorem hardMetricNumer_degree (sign : ℚ[X]) (hs : sign.natDegree = 0) (μ ν : Index) :
    (hardMetricNumer Xq sign μ ν).natDegree ≤ 8 := by
  unfold hardMetricNumer
  apply natDegree_mul_le_of_le (n := 4) (natDegree_mul_le_of_le degree_sq degree_sub_sq)
  apply (natDegree_sub_le _ _).trans
  exact max_le
    (by unfold beamEntry; split_ifs <;> simp)
    (natDegree_mul_le_of_le (hardAxisNumer_degree sign hs μ) (hardAxisNumer_degree sign hs ν))

theorem metricPoly_degree (a : PairIndex 2 3) (μ ν : Index) : (metricPoly a μ ν).natDegree ≤ 8 := by
  rcases a with i | l
  · simp [metricPoly, metricNumer]
  fin_cases l
  · simp only [metricPoly, metricNumer, Sum.elim_inr]
    have h : (beamEntry μ ν - (if μ = 1 ∧ ν = 1 then 1 else 0) : ℚ[X]).natDegree ≤ 0 := by
      unfold beamEntry
      split_ifs <;> simp
    exact (natDegree_mul_le_of_le denominatorPoly_degree h)
  · exact hardMetricNumer_degree 1 (by simp) μ ν
  · exact hardMetricNumer_degree (-1) (by simp) μ ν

theorem internalInversePoly_real {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (A : Finset (PairIndex 2 3)) (hA : A ∈ internal (PairIndex 2 3)) :
    (internalInversePoly A).eval₂ (algebraMap ℚ ℝ) r =
      denominator r * (squareMass (fiveShape 1 (1 - r ^ 2)) A)⁻¹ := by
  rw [internalInversePoly_eval]
  change internalInverseNumer r (↑(1 / 2 : ℚ)) (↑(1 / 4 : ℚ)) A = _
  push_cast
  exact internalInverseNumer_real hr A hA

theorem momentumPoly_real {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (a : PairIndex 2 3) (μ : Index) :
    (momentumPoly a μ).eval₂ (algebraMap ℚ ℝ) r = minkowski (fiveShape 1 (1 - r ^ 2) a) (unit4 μ) := by
  rw [momentumPoly_eval]
  change momentum r (↑(1 / 2 : ℚ)) a μ = _
  push_cast
  exact momentum_real hr a μ

theorem metricPoly_real {r : ℝ} (hr : 0 ≤ r) (a : PairIndex 2 3) (μ ν : Index) :
    (↑((metricPoly a μ ν).eval₂ (algebraMap ℚ ℝ) r) : ℂ) =
      ↑(denominator r * Real.sqrt 2) * (fiveScreen (1 - r ^ 2) a).1 μ ν := by
  rw [metricPoly_eval, metricNumer_real hr]

theorem map_denominator {S : Type*} [CommRing S] (φ : R →+* S) (r : R) :
    φ (denominator r) = denominator (φ r) := by simp [denominator]

theorem map_internalInverseNumer {S : Type*} [CommRing S] (φ : R →+* S)
    (r half quarter : R) (A : Finset (PairIndex 2 3)) :
    φ (internalInverseNumer r half quarter A) =
      internalInverseNumer (φ r) (φ half) (φ quarter) A := by
  unfold internalInverseNumer
  cases internalPair A with
  | none => simp
  | some p =>
    obtain ⟨a, b⟩ := p
    exact map_pairInverseNumer φ r half quarter a b

theorem map_momentum {S : Type*} [CommRing S] (φ : R →+* S)
    (r half : R) (a : PairIndex 2 3) (μ : Index) :
    φ (momentum r half a μ) = momentum (φ r) (φ half) a μ := by
  rcases a with i | i <;> fin_cases i <;> fin_cases μ <;> simp [momentum]

end Polynomial

end QG.Scalar.Scattering.RecoilClearing
