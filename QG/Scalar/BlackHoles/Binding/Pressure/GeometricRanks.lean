import QG.Scalar.BlackHoles.Records.Histories.ThermalContactLaw
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The lower-tail part of Volume IV's `sp:IV:rapid-rank`, on a supplied finite list of
geometric modes and an independent residual distribution. -/

noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace QG.Scalar.Binding
open Records

/-- The occupation surprisal. On a vacuum mode it is zero almost surely. -/
def geometricInformation (q : ℝ) (k : ℕ) : ℝ := -Real.log (geometricOccupationWeight q k)

@[simp] theorem geometricInformation_zero (k : ℕ) : geometricInformation 0 k = 0 := by
  cases k <;> simp [geometricInformation, geometricOccupationWeight]

private theorem geometricWeight_nonneg {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    0 ≤ geometricOccupationWeight q k :=
  mul_nonneg (sub_nonneg.mpr hq.2.le) (pow_nonneg hq.1 k)

private def tiltedParameter (q u : ℝ) : ℝ := Real.exp ((1 + u) * Real.log q)

/-- The closed log Laplace transform of the negative log probability. -/
def geometricLogLaplace (q u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 - q) - Real.log (1 - tiltedParameter q u)

private def laplaceSlope (q u : ℝ) : ℝ :=
  Real.log (1 - q) + Real.log q * tiltedParameter q u / (1 - tiltedParameter q u)

private def laplaceCurvature (q u : ℝ) : ℝ :=
  (Real.log q) ^ 2 * tiltedParameter q u / (1 - tiltedParameter q u) ^ 2

private theorem tiltedParameter_lt_one {q u : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hu : -1 < u) :
    tiltedParameter q u < 1 := by
  unfold tiltedParameter
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (by linarith) (Real.log_neg hq.1 hq.2))

private theorem tiltedParameter_deriv (q u : ℝ) :
    HasDerivAt (tiltedParameter q) (Real.log q * tiltedParameter q u) u := by
  unfold tiltedParameter
  simpa only [id_eq, one_mul, mul_comm] using
    (((hasDerivAt_id u).const_add (1 : ℝ)).mul_const (Real.log q)).exp

private theorem geometricLogLaplace_deriv {q u : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hu : -1 < u) :
    HasDerivAt (geometricLogLaplace q) (laplaceSlope q u) u := by
  rcases hq.1.eq_or_lt with h | h
  · subst q
    convert hasDerivAt_const u (0 : ℝ) using 1
    · funext x
      simp [geometricLogLaplace, tiltedParameter]
    · simp [laplaceSlope, tiltedParameter]
  have hnormal := sub_pos.mpr (tiltedParameter_lt_one ⟨h, hq.2⟩ hu)
  convert (((hasDerivAt_id u).const_add (1 : ℝ)).mul_const (Real.log (1 - q))).sub
    (((tiltedParameter_deriv q u).const_sub (1 : ℝ)).log hnormal.ne') using 1
  · funext x
    simp [geometricLogLaplace, add_comm 1 x]
  · rw [laplaceSlope, one_mul, neg_div, sub_neg_eq_add]

private theorem laplaceSlope_deriv {q u : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hu : -1 < u) :
    HasDerivAt (laplaceSlope q) (laplaceCurvature q u) u := by
  rcases hq.1.eq_or_lt with h | h
  · subst q
    convert hasDerivAt_const u (0 : ℝ) using 1
    · funext x
      simp [laplaceSlope, tiltedParameter]
    · simp [laplaceCurvature, tiltedParameter]
  have hz := tiltedParameter_deriv q u
  have hnormal := sub_pos.mpr (tiltedParameter_lt_one ⟨h, hq.2⟩ hu)
  convert ((hz.const_mul (Real.log q)).div (hz.const_sub (1 : ℝ)) hnormal.ne').const_add
    (Real.log (1 - q)) using 1
  · rfl
  · rw [laplaceCurvature]
    congr 1
    ring

private theorem laplaceCurvature_le_one {q u : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hu : 0 ≤ u) :
    laplaceCurvature q u ≤ 1 := by
  rcases hq.1.eq_or_lt with h | h
  · subst q
    simp [laplaceCurvature, tiltedParameter]
  let b := -Real.log q
  let y := (1 + u) * b / 2
  have hb : 0 < b := neg_pos.mpr (Real.log_neg h hq.2)
  have hy : 0 ≤ y := by positivity
  have hnorm : 0 < 1 - tiltedParameter q u :=
    sub_pos.mpr (tiltedParameter_lt_one ⟨h, hq.2⟩ (by linarith))
  have hz : Real.exp (-y) ^ 2 = tiltedParameter q u := by
    rw [pow_two, ← Real.exp_add]
    unfold tiltedParameter y b
    congr 1
    ring
  have hyb : b ≤ 2 * y := by
    unfold y
    nlinarith [mul_nonneg hu hb.le]
  have hbound : b * Real.exp (-y) ≤ 1 - tiltedParameter q u := by
    calc
      _ ≤ (2 * y) * Real.exp (-y) := by gcongr
      _ ≤ (2 * Real.sinh y) * Real.exp (-y) := by gcongr; exact Real.self_le_sinh_iff.mpr hy
      _ = _ := by
        have he : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [Real.sinh_eq, show 2 * ((Real.exp y - Real.exp (-y)) / 2) * Real.exp (-y) =
          Real.exp y * Real.exp (-y) - Real.exp (-y) ^ 2 by ring, he, hz]
  have hsq := pow_le_pow_left₀ (show 0 ≤ b * Real.exp (-y) by positivity) hbound 2
  rw [mul_pow, hz, show b ^ 2 = (Real.log q) ^ 2 by simp [b]] at hsq
  exact (div_le_one (pow_pos hnorm 2)).2 hsq

/-- The second derivative is the tilted occupation variance times the squared
log survival parameter. It is uniformly bounded by one, including vacuum. -/
theorem geometricLogLaplace_curvature {q u : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hu : 0 ≤ u) :
    deriv (deriv (geometricLogLaplace q)) u =
      (Real.log q) ^ 2 * Real.exp ((1 + u) * Real.log q) /
        (1 - Real.exp ((1 + u) * Real.log q)) ^ 2 ∧
    deriv (deriv (geometricLogLaplace q)) u ≤ 1 := by
  have hu' : -1 < u := by linarith
  have heq : (deriv (geometricLogLaplace q)) =ᶠ[𝓝 u] laplaceSlope q := by
    filter_upwards [Ioi_mem_nhds hu'] with v hv
    exact (geometricLogLaplace_deriv hq hv).deriv
  have hd := ((laplaceSlope_deriv hq hu').congr_of_eventuallyEq heq).deriv
  exact ⟨hd, hd.trans_le (laplaceCurvature_le_one hq hu)⟩

private theorem monotoneOn_nonneg {f f' : ℝ → ℝ}
    (h : ∀ x ≥ 0, HasDerivAt f (f' x) x) (h' : ∀ x ≥ 0, 0 ≤ f' x) :
    MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt) ?_ ?_
  · intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    exact (h x hx').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    rw [(h x hx').deriv]
    exact h' x hx'

private theorem tiltedParameter_zero {q : ℝ} (hq : 0 < q) : tiltedParameter q 0 = q := by
  simp [tiltedParameter, Real.exp_log hq]

private theorem centeredLogLaplace_le {q u : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hu : 0 ≤ u) :
    geometricLogLaplace q u + u * geometricOccupationEntropy q ≤ u ^ 2 / 2 := by
  rcases hq.1.eq_or_lt with h | h
  · subst q
    simp [geometricLogLaplace, geometricOccupationEntropy, tiltedParameter]
    positivity
  let f (x : ℝ) := x - laplaceSlope q x
  let g (x : ℝ) := x ^ 2 / 2 + x * laplaceSlope q 0 - geometricLogLaplace q x
  have hf : MonotoneOn f (Ici 0) :=
    monotoneOn_nonneg (fun x hx => (hasDerivAt_id x).sub (laplaceSlope_deriv hq (by linarith)))
      (fun x hx => sub_nonneg.mpr (laplaceCurvature_le_one hq hx))
  have hg' (x : ℝ) (hx : 0 ≤ x) : HasDerivAt g (f x - f 0) x := by
    convert (((((hasDerivAt_id x).pow 2).div_const (2 : ℝ)).add
      ((hasDerivAt_id x).mul_const (laplaceSlope q 0))).sub
      (geometricLogLaplace_deriv hq (by linarith))) using 1
    · funext v
      simp only [g, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp only [f, Nat.reduceSub, pow_one, id_eq, Nat.cast_ofNat, one_mul]
      ring
  have hinit : (0 : ℝ) ∈ Ici 0 := show (0 : ℝ) ≤ 0 from le_rfl
  have hg := monotoneOn_nonneg hg' (fun x hx => sub_nonneg.mpr (hf hinit hx hx))
  have hh := hg hinit hu hu
  have hzero : geometricLogLaplace q 0 = 0 := by
    simp [geometricLogLaplace, tiltedParameter_zero h]
  have hs : laplaceSlope q 0 = -geometricOccupationEntropy q := by
    rw [laplaceSlope, tiltedParameter_zero h, geometricOccupationEntropy]
    ring
  simp only [g, hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_mul,
    add_zero, sub_zero, hs] at hh
  linarith

private theorem hasSum_centeredWeight {q u : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (hu : 0 ≤ u) :
    HasSum (fun k => geometricOccupationWeight q k *
      Real.exp (-u * (geometricInformation q k - geometricOccupationEntropy q)))
      (Real.exp (geometricLogLaplace q u + u * geometricOccupationEntropy q)) := by
  rcases hq.1.eq_or_lt with h | h
  · subst q
    simpa [geometricOccupationEntropy, geometricLogLaplace, tiltedParameter] using
      hasSum_geometricOccupationWeight (show (0 : ℝ) ≤ 0 by rfl) (show (0 : ℝ) < 1 by norm_num)
  let A := (1 + u) * Real.log (1 - q) + u * geometricOccupationEntropy q
  have hz₀ : 0 ≤ tiltedParameter q u := Real.exp_nonneg _
  have hz₁ := tiltedParameter_lt_one (q := q) (u := u) ⟨h, hq.2⟩ (by linarith)
  have he : HasSum (fun k : ℕ => Real.exp A * tiltedParameter q u ^ k)
      (Real.exp A / (1 - tiltedParameter q u)) :=
    by simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hz₀ hz₁).mul_left (Real.exp A)
  convert he using 1
  · funext k
    have hp : 0 < geometricOccupationWeight q k := mul_pos (sub_pos.mpr hq.2) (pow_pos h k)
    unfold tiltedParameter
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    unfold geometricInformation
    rw [← Real.exp_log hp, ← Real.exp_add]
    simp only [Real.log_exp]
    unfold A geometricOccupationWeight
    rw [Real.log_mul (sub_pos.mpr hq.2).ne' (pow_ne_zero _ h.ne'), Real.log_pow]
    congr 1
    ring
  · unfold geometricLogLaplace A
    rw [show (1 + u) * Real.log (1 - q) - Real.log (1 - tiltedParameter q u) +
        u * geometricOccupationEntropy q =
        (1 + u) * Real.log (1 - q) + u * geometricOccupationEntropy q -
          Real.log (1 - tiltedParameter q u) by ring,
      Real.exp_sub, Real.exp_log (sub_pos.mpr hz₁)]

set_option maxHeartbeats 1000000 in
private theorem hasSum_finiteProduct {n : ℕ} {w : Fin n → ℕ → ℝ} {z : Fin n → ℝ}
    (hw : ∀ i k, 0 ≤ w i k) (hz : ∀ i, HasSum (w i) (z i)) :
    HasSum (fun k : Fin n → ℕ => ∏ i, w i (k i)) (∏ i, z i) := by
  induction n with
  | zero =>
    have : Unique (Fin 0 → ℕ) := ⟨⟨fun i => Fin.elim0 i⟩, fun k => funext fun i => Fin.elim0 i⟩
    simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    have htail := ih (w := fun i => w i.succ) (z := fun i => z i.succ)
      (fun i => hw i.succ) (fun i => hz i.succ)
    have hnonneg (k : Fin n → ℕ) : 0 ≤ ∏ i, w i.succ (k i) :=
      Finset.prod_nonneg (fun i _ => hw i.succ (k i))
    have hs := (hz 0).summable.mul_of_nonneg htail.summable (hw 0) hnonneg
    have hp := (hz 0).mul htail hs
    rw [← e.hasSum_iff, Fin.prod_univ_succ]
    convert hp using 1
    funext p
    simp [e, Fin.prod_univ_succ]

/-- Product mass on the full occupation alphabet of the listed modes. -/
def geometricProductWeight {n : ℕ} (q : Fin n → ℝ) (k : Fin n → ℕ) : ℝ :=
  ∏ i, geometricOccupationWeight (q i) (k i)

/-- Total information of the listed occupation indices, with vacuum modes contributing zero. -/
def geometricProductInformation {n : ℕ} (q : Fin n → ℝ) (k : Fin n → ℕ) : ℝ :=
  ∑ i, geometricInformation (q i) (k i)

/-- Sum of the Shannon entropies of the listed modes. -/
def geometricProductEntropy {n : ℕ} (q : Fin n → ℝ) : ℝ :=
  ∑ i, geometricOccupationEntropy (q i)

/-- The cumulative mass below or at the given information level. -/
def geometricLowerTail {n : ℕ} (q : Fin n → ℝ) (level : ℝ) : ℝ :=
  open scoped Classical in
  ∑' k, if geometricProductInformation q k ≤ level then geometricProductWeight q k else 0

private theorem geometricProductWeight_nonneg {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) (k : Fin n → ℕ) : 0 ≤ geometricProductWeight q k :=
  Finset.prod_nonneg fun i _ => geometricWeight_nonneg (hq i) (k i)

/-- Product normalization includes the empty list and lists with vacuum modes. -/
theorem hasSum_geometricProductWeight {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) : HasSum (geometricProductWeight q) 1 := by
  unfold geometricProductWeight
  simpa only [Finset.prod_const_one] using
    hasSum_finiteProduct (fun i => geometricWeight_nonneg (hq i))
      (fun i => hasSum_geometricOccupationWeight (hq i).1 (hq i).2)

private theorem hasSum_geometricInformation_weighted {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) :
    HasSum (fun k => geometricOccupationWeight q k * geometricInformation q k)
      (geometricOccupationEntropy q) := by
  rcases hq.1.eq_or_lt with h | h
  · subst q
    simp [geometricOccupationEntropy]
  · convert hasSum_entropyWeight_geometricOccupationWeight h hq.2 using 1
    funext k
    unfold ScalarModel.entropyWeight geometricInformation
    ring

private theorem geometricInformation_nonneg {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    0 ≤ geometricInformation q k := by
  have hn := hasSum_geometricOccupationWeight hq.1 hq.2
  have hle : geometricOccupationWeight q k ≤ 1 :=
    (hn.summable.le_tsum k (fun j _ => geometricWeight_nonneg hq j)).trans_eq hn.tsum_eq
  exact neg_nonneg.mpr (Real.log_nonpos (geometricWeight_nonneg hq k) hle)

set_option maxHeartbeats 1000000 in
/-- The entropy sum is the expected information for the full product law. -/
theorem hasSum_geometricProductInformation {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) :
    HasSum (fun k => geometricProductWeight q k * geometricProductInformation q k)
      (geometricProductEntropy q) := by
  classical
  have hm (i : Fin n) : HasSum (fun k => geometricProductWeight q k * geometricInformation (q i) (k i))
      (geometricOccupationEntropy (q i)) := by
    let w (j : Fin n) (k : ℕ) := geometricOccupationWeight (q j) k *
      (if j = i then geometricInformation (q j) k else 1)
    let z (j : Fin n) := if j = i then geometricOccupationEntropy (q j) else 1
    have hw (j : Fin n) (k : ℕ) : 0 ≤ w j k := by
      refine mul_nonneg (geometricWeight_nonneg (hq j) k) ?_
      split_ifs
      · exact geometricInformation_nonneg (hq j) k
      · exact zero_le_one
    have hz (j : Fin n) : HasSum (w j) (z j) := by
      by_cases h : j = i
      · simpa only [w, z, ite_eq_left h] using hasSum_geometricInformation_weighted (hq j)
      · simpa only [w, z, ite_eq_right h, mul_one] using
          hasSum_geometricOccupationWeight (hq j).1 (hq j).2
    unfold geometricProductWeight
    simpa only [w, z, Finset.prod_mul_distrib, Fintype.prod_ite_eq'] using hasSum_finiteProduct hw hz
  unfold geometricProductInformation geometricProductEntropy
  simpa only [Finset.mul_sum] using hasSum_sum (s := Finset.univ) (fun i _ => hm i)

private theorem geometricProductWeight_eq_exp {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) {k : Fin n → ℕ} (hk : 0 < geometricProductWeight q k) :
    geometricProductWeight q k = Real.exp (-geometricProductInformation q k) := by
  rw [geometricProductInformation, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  have hp : 0 < geometricOccupationWeight (q i) (k i) :=
    lt_of_le_of_ne (geometricWeight_nonneg (hq i) (k i))
      (fun h => hk.ne' (Finset.prod_eq_zero hi h.symm))
  simp [geometricInformation, Real.exp_log hp]

private theorem geometricLowerTail_mono {n : ℕ} {q : Fin n → ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) : Monotone (geometricLowerTail q) := by
  classical
  intro A B hAB
  let w := geometricProductWeight q
  have hs (t : ℝ) : Summable (fun k => if geometricProductInformation q k ≤ t then w k else 0) :=
    (hasSum_geometricProductWeight hq).summable.of_nonneg_of_le
      (fun k => by split_ifs <;> first | exact geometricProductWeight_nonneg hq k | exact le_rfl)
      (fun k => by split_ifs <;> first | exact le_rfl | exact geometricProductWeight_nonneg hq k)
  exact (hs A).tsum_le_tsum (fun k => by
    split_ifs with hA hB
    · exact le_rfl
    · exact (hB (hA.trans hAB)).elim
    · exact geometricProductWeight_nonneg hq k
    · exact le_rfl) (hs B)

set_option maxHeartbeats 1000000 in
/-- The centered exponential moment factors over all listed modes. -/
theorem hasSum_geometricProduct_centered {n : ℕ} {q : Fin n → ℝ} {u : ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) (hu : 0 ≤ u) :
    HasSum (fun k => geometricProductWeight q k * Real.exp
      (-u * (geometricProductInformation q k - geometricProductEntropy q)))
      (Real.exp (∑ i, (geometricLogLaplace (q i) u + u * geometricOccupationEntropy (q i)))) := by
  rw [Real.exp_sum]
  have hp := hasSum_finiteProduct (z := fun i : Fin n =>
    Real.exp (geometricLogLaplace (q i) u + u * geometricOccupationEntropy (q i)))
    (fun i k => mul_nonneg (geometricWeight_nonneg (hq i) k) (Real.exp_nonneg _))
    (fun i => hasSum_centeredWeight (hq i) hu)
  convert hp using 1
  funext k
  unfold geometricProductWeight geometricProductInformation geometricProductEntropy
  rw [Finset.prod_mul_distrib]
  congr 2
  rw [← Real.exp_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]

/-- Markov's estimate for a downward deviation at any nonnegative tilt. -/
theorem geometricProduct_chernoff {n : ℕ} {q : Fin n → ℝ} {u d : ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) (hu : 0 ≤ u) :
    geometricLowerTail q (geometricProductEntropy q - d) ≤
      Real.exp ((n : ℝ) * u ^ 2 / 2 - u * d) := by
  classical
  let P := geometricProductWeight q
  let X := geometricProductInformation q
  let H := geometricProductEntropy q
  let M := ∑ i, (geometricLogLaplace (q i) u + u * geometricOccupationEntropy (q i))
  have hm : HasSum (fun k => Real.exp (-u * d) * (P k * Real.exp (-u * (X k - H))))
      (Real.exp (-u * d) * Real.exp M) := (hasSum_geometricProduct_centered hq hu).mul_left _
  have hcomp (k : Fin n → ℕ) : (if X k ≤ H - d then P k else 0) ≤
      Real.exp (-u * d) * (P k * Real.exp (-u * (X k - H))) := by
    split_ifs with h
    · calc
        _ = P k * Real.exp 0 := by rw [Real.exp_zero, mul_one]
        _ ≤ P k * Real.exp (-u * d + -u * (X k - H)) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (geometricProductWeight_nonneg hq k)
          nlinarith [mul_nonneg hu (show 0 ≤ H - d - X k by linarith)]
        _ = _ := by rw [Real.exp_add]; ring
    · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (geometricProductWeight_nonneg hq k) (Real.exp_nonneg _))
  have hs : Summable (fun k => if X k ≤ H - d then P k else 0) :=
    hm.summable.of_nonneg_of_le (fun k => by
      split_ifs <;> first | exact geometricProductWeight_nonneg hq k | exact le_rfl) hcomp
  have hM : M ≤ (n : ℝ) * u ^ 2 / 2 := by
    calc
      _ ≤ ∑ _ : Fin n, u ^ 2 / 2 := Finset.sum_le_sum fun i _ => centeredLogLaplace_le (hq i) hu
      _ = _ := by simp [div_eq_mul_inv, mul_assoc]
  calc
    _ ≤ _ := (hs.tsum_le_tsum hcomp hm.summable).trans_eq hm.tsum_eq
    _ = Real.exp (-u * d + M) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- The optimal quadratic lower-tail bound for a nonempty list. -/
theorem geometricProduct_lowerTail {n : ℕ} {q : Fin n → ℝ} {d : ℝ}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) (hn : 0 < n) (hd : 0 ≤ d) :
    geometricLowerTail q (geometricProductEntropy q - d) ≤ Real.exp (-(d ^ 2) / (2 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  convert geometricProduct_chernoff hq (d := d) (div_nonneg hd hn'.le) using 1
  congr 1
  field_simp
  ring

/-- Rank testing only uses the diagonal of a positive contraction. The residual
label may have an arbitrary normalized law independent of the selected modes. -/
theorem geometricProduct_rankTest {n : ℕ} {q : Fin n → ℝ} {Ω : Type*}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) (residual : Ω → ℝ)
    (hr₀ : ∀ j, 0 ≤ residual j) (hr₁ : HasSum residual 1)
    (a : (Fin n → ℕ) × Ω → ℝ) (ha : ∀ z, a z ∈ Icc (0 : ℝ) 1)
    (haSum : Summable a) {rank level : ℝ} (hRank : ∑' z, a z ≤ rank) :
    (∑' z, geometricProductWeight q z.1 * residual z.2 * a z) ≤
      geometricLowerTail q level + Real.exp (-level) * rank := by
  classical
  let P := geometricProductWeight q
  let X := geometricProductInformation q
  let bad (k : Fin n → ℕ) := if X k ≤ level then P k else 0
  have hrle (j : Ω) : residual j ≤ 1 := by
    rw [← hr₁.tsum_eq]
    exact hr₁.summable.le_tsum j (fun i _ => hr₀ i)
  have hbad₀ (k : Fin n → ℕ) : 0 ≤ bad k := by
    unfold bad
    split_ifs
    · exact geometricProductWeight_nonneg hq k
    · rfl
  have hbadSum : Summable bad := (hasSum_geometricProductWeight hq).summable.of_nonneg_of_le hbad₀
    (fun k => by unfold bad; split_ifs <;> first | exact le_rfl | exact geometricProductWeight_nonneg hq k)
  have hbadProd := hbadSum.hasSum.mul hr₁ (hbadSum.mul_of_nonneg hr₁.summable hbad₀ hr₀)
  have hgood := haSum.hasSum.mul_left (Real.exp (-level))
  have hsum := hbadProd.add hgood
  have hpoint (z : (Fin n → ℕ) × Ω) :
      P z.1 * residual z.2 * a z ≤ bad z.1 * residual z.2 + Real.exp (-level) * a z := by
    by_cases hX : X z.1 ≤ level
    · rw [show bad z.1 = P z.1 by simp [bad, hX]]
      exact (mul_le_of_le_one_right
        (mul_nonneg (geometricProductWeight_nonneg hq z.1) (hr₀ z.2)) (ha z).2).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) (ha z).1))
    · rw [show bad z.1 = 0 by simp [bad, hX], zero_mul, zero_add]
      have hp := geometricProductWeight_nonneg hq z.1
      have hP : P z.1 ≤ Real.exp (-level) := by
        change geometricProductWeight q z.1 ≤ Real.exp (-level)
        rcases eq_or_lt_of_le hp with hz | hz
        · rw [← hz]
          exact Real.exp_nonneg _
        · rw [geometricProductWeight_eq_exp hq hz]
          exact Real.exp_le_exp.mpr (neg_le_neg (le_of_lt (lt_of_not_ge hX)))
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right hp (hrle z.2)).trans hP) (ha z).1
  have ht := hsum.summable.of_nonneg_of_le (fun z => mul_nonneg
    (mul_nonneg (geometricProductWeight_nonneg hq z.1) (hr₀ z.2)) (ha z).1) hpoint
  calc
    _ ≤ _ := (ht.tsum_le_tsum hpoint hsum.summable).trans_eq hsum.tsum_eq
    _ = geometricLowerTail q level + Real.exp (-level) * ∑' z, a z := by
      simp only [mul_one]
      rfl
    _ ≤ _ := by gcongr

/-- Entropy slack converts the lower tail and the allowed rank into two
exponential errors, uniformly in the listed modes and residual law. -/
theorem geometricProduct_entropySlack {n : ℕ} {q : Fin n → ℝ} {Ω : Type*}
    (hq : ∀ i, q i ∈ Ico (0 : ℝ) 1) (residual : Ω → ℝ)
    (hr₀ : ∀ j, 0 ≤ residual j) (hr₁ : HasSum residual 1)
    (a : (Fin n → ℕ) × Ω → ℝ) (ha : ∀ z, a z ∈ Icc (0 : ℝ) 1)
    (haSum : Summable a) {C R s ε : ℝ} (hC : 0 < C) (hR : 0 < R) (hε : 0 < ε)
    (hCount : (n : ℝ) ≤ C * R ^ 2)
    (hEntropy : (s - ε / 2) * R ^ 2 ≤ geometricProductEntropy q)
    (hRank : ∑' z, a z ≤ Real.exp ((s - ε) * R ^ 2)) :
    (∑' z, geometricProductWeight q z.1 * residual z.2 * a z) ≤
      Real.exp (-(ε ^ 2 * R ^ 2) / (32 * C)) + Real.exp (-(ε * R ^ 2) / 4) := by
  let d := ε * R ^ 2 / 4
  let u := ε / (4 * C)
  let level := (s - 3 * ε / 4) * R ^ 2
  have hlevel : level ≤ geometricProductEntropy q - d := by
    unfold level d
    linarith
  have hu : 0 ≤ u := by positivity
  have ht := (geometricLowerTail_mono hq hlevel).trans (geometricProduct_chernoff hq hu)
  have hquad : (n : ℝ) * u ^ 2 / 2 - u * d ≤ -(ε ^ 2 * R ^ 2) / (32 * C) := by
    calc
      _ ≤ C * R ^ 2 * u ^ 2 / 2 - u * d := by gcongr
      _ = _ := by unfold u d; field_simp [hC.ne']; ring
  have ht' := ht.trans (Real.exp_le_exp.mpr hquad)
  have hr : Real.exp (-level) * Real.exp ((s - ε) * R ^ 2) = Real.exp (-(ε * R ^ 2) / 4) := by
    rw [← Real.exp_add]
    unfold level
    congr 1
    ring
  refine (geometricProduct_rankTest hq residual hr₀ hr₁ a ha haSum (level := level) hRank).trans ?_
  rw [hr]
  gcongr

end QG.Scalar.Binding
