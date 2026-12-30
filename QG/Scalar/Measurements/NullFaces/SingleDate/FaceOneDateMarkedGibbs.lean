import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveCount
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateSitePrices
import QG.Scalar.Measurements.NullFaces.Operators.FaceRelativeFrame
import QG.Scalar.BlackHoles.Records.Memory.ClassicalEntropy
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Weighted Gibbs bounds for the passive occupation list in `sp:V:marked`. -/

noncomputable section

open scoped Classical ComplexConjugate ENNReal InnerProductSpace
namespace QG.Scalar.Laboratory

open MeasureTheory
open QG.Spectral
open QG.Scalar.Binding QG.Scalar.Records QG.ScalarModel QG.Recognition QG.Witness
open private dyad bose dyad_pos bose_nonneg bose_antitone sum_bose_full
  from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDatePassiveCount
open private occupationBox sum_occupationBox_le_partition from QG.Scalar.BlackHoles.Binding.Pressure.FillingCount

private theorem passive_finitePartition_le {N : ℕ} {Mode : Fin N → Type*}
    [∀ j, Fintype (Mode j)] {price : (Σ j, Mode j) → ℝ} {β C : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hC : 0 ≤ C)
    (hprice : ∀ (j : Fin N) i, dyad j ≤ price ⟨j, i⟩)
    (hcard : ∀ j, (Fintype.card (Mode j) : ℝ) ≤ C * dyad j ^ 3) :
    bosonicPartition price β ≤ Real.exp (50 * C * β⁻¹ ^ 3) := by
  have hden (i : Σ j, Mode j) : 0 < 1 - Real.exp (-(β * price i)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (mul_pos hβ ((dyad_pos i.1).trans_le (hprice i.1 i.2)))))
  have hZ : 0 < bosonicPartition price β := Finset.prod_pos fun i _ => inv_pos.mpr (hden i)
  rw [← Real.exp_log hZ, Real.exp_le_exp, bosonicPartition,
    Real.log_prod (fun i _ => inv_ne_zero (hden i).ne'), Fintype.sum_sigma]
  simp only [Real.log_inv]
  change (∑ j : Fin N, ∑ i : Mode j, bose (β * price ⟨j, i⟩)) ≤ _
  calc
    _ ≤ ∑ j : Fin N, C * (dyad j ^ 3 * bose (β * dyad j)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        _ ≤ ∑ _i : Mode j, bose (β * dyad j) :=
          Finset.sum_le_sum fun i _ => bose_antitone (mul_pos hβ (dyad_pos j))
            (mul_le_mul_of_nonneg_left (hprice j i) hβ.le)
        _ = (Fintype.card (Mode j) : ℝ) * bose (β * dyad j) := by simp
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hcard j)
            (bose_nonneg (mul_pos hβ (dyad_pos j)))
    _ = C * ∑ j ∈ Finset.range N, dyad j ^ 3 * bose (β * dyad j) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => dyad j ^ 3 * bose (β * dyad j))]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (sum_bose_full hβ hβ₁ N) hC).trans_eq (by ring)

/-- Each occupation keeps the price of its original mode at every particle. -/
def oneDatePassiveOccupationCost {I : Type*} (price : I → ℝ) (a : I →₀ ℕ) : ℝ :=
  a.sum fun i n => price i * n

private theorem passive_cost_nonneg {I : Type*} {price : I → ℝ}
    (hp : ∀ i, 0 ≤ price i) (a : I →₀ ℕ) : 0 ≤ oneDatePassiveOccupationCost price a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hp _) (Nat.cast_nonneg _)

private theorem passive_finsetWeight_le {I : Type*} (shell : I → ℕ)
    [∀ j : ℕ, Fintype {i // shell i = j}] {price : I → ℝ} {β C : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hC : 0 ≤ C)
    (hprice : ∀ i, (2 : ℝ) ^ shell i ≤ price i)
    (hcard : ∀ j, (Fintype.card {i // shell i = j} : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ 3)
    (s : Finset (I →₀ ℕ)) :
    (∑ a ∈ s, Real.exp (-(β * oneDatePassiveOccupationCost price a))) ≤
      Real.exp (50 * C * β⁻¹ ^ 3) := by
  let N := s.sup (fun a => a.support.sup (fun i => shell i + 1))
  let Mode (j : Fin N) := {i // shell i = j.val}
  let e : (Σ j, Mode j) ↪ I :=
    ⟨fun x => x.2.val, by
      rintro ⟨j,i⟩ ⟨k,l⟩ h
      change i.val = l.val at h
      have hj : j = k := Fin.ext (i.property.symm.trans ((congrArg shell h).trans l.property))
      subst k
      exact congrArg (Sigma.mk j) (Subtype.ext h)⟩
  let k (a : I →₀ ℕ) : (Σ j, Mode j) → ℕ := fun i => a (e i)
  let a' (a : I →₀ ℕ) := a.comapDomain e e.injective.injOn
  have hback {a : I →₀ ℕ} (ha : a ∈ s) : (a' a).embDomain e = a := by
    apply Finsupp.embDomain_comapDomain
    intro i hi
    change i ∈ a.support at hi
    have hn : shell i < N := Nat.lt_of_succ_le
      ((Finset.le_sup (f := fun i => shell i + 1) hi).trans (Finset.le_sup (f := fun a : I →₀ ℕ => a.support.sup (fun i => shell i + 1)) ha))
    exact ⟨⟨⟨shell i, hn⟩, ⟨i, rfl⟩⟩, rfl⟩
  have hk {a b : I →₀ ℕ} (ha : a ∈ s) (hb : b ∈ s) (h : k a = k b) : a = b := by
    have he : a' a = a' b := Finsupp.ext fun i => congrFun h i
    rw [← hback ha, ← hback hb, he]
  let p := price ∘ e
  have hp' (i : Σ j, Mode j) : dyad i.1 ≤ p i := by
    have hi : shell (e i) = i.1.val := i.2.property
    simpa only [dyad, hi, p, Function.comp_apply] using hprice (e i)
  have hp (i : Σ j, Mode j) : 0 < p i := (dyad_pos i.1).trans_le (hp' i)
  have hcost {a : I →₀ ℕ} (ha : a ∈ s) :
      occupationPrice p (k a) = oneDatePassiveOccupationCost price a := by
    unfold oneDatePassiveOccupationCost occupationPrice
    conv_rhs => rw [← hback ha, Finsupp.sum_embDomain,
      Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rfl
  let W := ∑ a ∈ s, oneDatePassiveOccupationCost price a
  have hbox : s.image k ⊆ occupationBox p W := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    have hW : occupationPrice p (k a) ≤ W := by
      rw [hcost ha]
      exact Finset.single_le_sum
        (fun a _ => passive_cost_nonneg (fun i => (pow_nonneg (by norm_num) _).trans (hprice i)) a) ha
    exact (Finset.mem_filter.mp ((mem_affordableOccupations hp).mpr hW)).1
  calc
    _ = ∑ b ∈ s.image k, Real.exp (-(β * occupationPrice p b)) := by
      rw [Finset.sum_image (fun a ha b hb => hk ha hb)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hcost ha]
    _ ≤ ∑ b ∈ occupationBox p W, Real.exp (-(β * occupationPrice p b)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hbox (fun _ _ _ => Real.exp_nonneg _)
    _ ≤ bosonicPartition p β := sum_occupationBox_le_partition hp hβ
    _ ≤ _ := passive_finitePartition_le hβ hβ₁ hC (fun j i => hp' ⟨j,i⟩) (fun j => hcard j)

/-- Summability, the vacuum lower bound, and the cubic-shell partition estimate. -/
theorem oneDatePassiveOccupation_partition {I : Type*} (shell : I → ℕ)
    [∀ j : ℕ, Fintype {i // shell i = j}] {price : I → ℝ} {β C : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hC : 0 ≤ C)
    (hprice : ∀ i, (2 : ℝ) ^ shell i ≤ price i)
    (hcard : ∀ j, (Fintype.card {i // shell i = j} : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ 3) :
    let w := fun a => Real.exp (-(β * oneDatePassiveOccupationCost price a))
    Summable w ∧ 1 ≤ (∑' a, w a) ∧ Real.log (∑' a, w a) ≤ 50 * C * β⁻¹ ^ 3 := by
  intro w
  have hfin := passive_finsetWeight_le shell hβ hβ₁ hC hprice hcard
  have hw : Summable w := summable_of_sum_le (fun _ => Real.exp_nonneg _) hfin
  have hvac : 1 ≤ ∑' a, w a := by
    simpa [w, oneDatePassiveOccupationCost] using hw.le_tsum 0 (fun _ _ => Real.exp_nonneg _)
  refine ⟨hw, hvac, ?_⟩
  simpa only [Real.log_exp] using
    Real.log_le_log (zero_lt_one.trans_le hvac) (hw.tsum_le_of_sum_le hfin)

/-- The Gibbs inequality for a normalized law with summable weighted mean. -/
theorem oneDatePassiveEntropy_le_gibbs {I : Type*} {p cost : I → ℝ} {β : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hprob : HasSum p 1)
    (hmean : Summable (fun i => p i * cost i))
    (hz : Summable (fun i => Real.exp (-(β * cost i))))
    (hZ : 1 ≤ ∑' i, Real.exp (-(β * cost i))) :
    Summable (fun i => entropyWeight (p i)) ∧
      (∑' i, entropyWeight (p i)) ≤
        β * (∑' i, p i * cost i) + Real.log (∑' i, Real.exp (-(β * cost i))) := by
  let Z := ∑' i, Real.exp (-(β * cost i))
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  let q (i : I) := Real.exp (-(β * cost i)) / Z
  have hq (i : I) : 0 < q i := div_pos (Real.exp_pos _) hZpos
  have hqsum : HasSum q 1 := by
    have h : HasSum q (Z / Z) := hz.hasSum.div_const Z
    rwa [div_self hZpos.ne'] at h
  have hlog (i : I) : Real.log (q i) = -(β * cost i) - Real.log Z := by
    dsimp only [q]
    rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hent (i : I) : 0 ≤ entropyWeight (p i) :=
    Real.negMulLog_nonneg (hp i)
      ((hprob.summable.le_tsum i (fun j _ => hp j)).trans_eq hprob.tsum_eq)
  let g (i : I) := q i + β * (p i * cost i) + p i * Real.log Z
  have hg (i : I) : p i + entropyWeight (p i) ≤ g i := by
    have h := add_entropyWeight_le (hp i) (hq i)
    rw [hlog] at h
    exact h.trans_eq (by dsimp [g]; ring)
  have hgsum : HasSum g (1 + β * (∑' i, p i * cost i) + 1 * Real.log Z) :=
    (hqsum.add (hmean.hasSum.mul_left β)).add (hprob.mul_right (Real.log Z))
  have hentsum : Summable (fun i => entropyWeight (p i)) :=
    Summable.of_nonneg_of_le hent (fun i => (le_add_of_nonneg_left (hp i)).trans (hg i))
      hgsum.summable
  refine ⟨hentsum, ?_⟩
  have h := (hprob.add hentsum.hasSum).tsum_eq.symm.trans_le
    (hprob.summable.add hentsum |>.tsum_le_tsum hg hgsum.summable)
  rw [hgsum.tsum_eq] at h
  linarith only [h]

private theorem passive_optimize {C U : ℝ} (hU : 0 ≤ U) :
    let β := (1 + U) ^ (-1/4 : ℝ)
    0 < β ∧ β ≤ 1 ∧ β * U + 50 * C * β⁻¹ ^ 3 ≤
      (1 + 50 * C) * (1 + U) ^ (3/4 : ℝ) := by
  intro β
  have hbase : 1 ≤ 1 + U := le_add_of_nonneg_right hU
  have hpos : 0 < 1 + U := zero_lt_one.trans_le hbase
  have hβ : 0 < β := Real.rpow_pos_of_pos hpos _
  refine ⟨hβ, Real.rpow_le_one_of_one_le_of_nonpos hbase (by norm_num), ?_⟩
  have henergy : β * (1 + U) = (1 + U) ^ (3/4 : ℝ) := by
    dsimp only [β]
    conv_lhs => arg 2; rw [← Real.rpow_one (1 + U)]
    rw [← Real.rpow_add hpos]
    norm_num
  have hscale : β⁻¹ ^ 3 = (1 + U) ^ (3/4 : ℝ) := by
    dsimp only [β]
    rw [← Real.rpow_neg hpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
  rw [hscale, add_mul, one_mul, ← henergy]
  gcongr
  linarith only

/-- Entropy of any occupation law with weighted mean at most `U`. -/
theorem oneDatePassiveOccupation_entropy {I : Type*} (shell : I → ℕ)
    [∀ j : ℕ, Fintype {i // shell i = j}] {price : I → ℝ} {C U : ℝ}
    (hC : 0 ≤ C) (hprice : ∀ i, (2 : ℝ) ^ shell i ≤ price i)
    (hcard : ∀ j, (Fintype.card {i // shell i = j} : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ 3)
    {p : (I →₀ ℕ) → ℝ} (hp : ∀ a, 0 ≤ p a) (hprob : HasSum p 1)
    (hmean : Summable (fun a => p a * oneDatePassiveOccupationCost price a))
    (hU : (∑' a, p a * oneDatePassiveOccupationCost price a) ≤ U) :
    Summable (fun a => entropyWeight (p a)) ∧
      (∑' a, entropyWeight (p a)) ≤ (1 + 50 * C) * (1 + U) ^ (3/4 : ℝ) := by
  have hcost := passive_cost_nonneg
    (fun i => (pow_nonneg (by norm_num) _).trans (hprice i))
  have hU₀ := (tsum_nonneg (fun a => mul_nonneg (hp a) (hcost a))).trans hU
  obtain ⟨hβ, hβ₁, hopt⟩ := passive_optimize (C := C) hU₀
  obtain ⟨hz, hZ, hlog⟩ := oneDatePassiveOccupation_partition shell hβ hβ₁ hC hprice hcard
  obtain ⟨hs, hb⟩ := oneDatePassiveEntropy_le_gibbs hp hprob hmean hz hZ
  exact ⟨hs, hb.trans ((add_le_add (mul_le_mul_of_nonneg_left hU hβ.le) hlog).trans hopt)⟩

private theorem passive_entropy_row {I : Type*} {c w : I → ℝ} {m : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1)
    (hcs : HasSum c 1) (hm : HasSum (fun i => c i * w i) m) :
    (∑' i, ENNReal.ofReal (c i * entropyWeight (w i))) ≤ ENNReal.ofReal (entropyWeight m) := by
  have hnn (i : I) : 0 ≤ c i * w i := mul_nonneg (hc i) (hw i).1
  have hm₀ : 0 ≤ m := hm.tsum_eq ▸ tsum_nonneg hnn
  have he (i : I) : 0 ≤ c i * entropyWeight (w i) :=
    mul_nonneg (hc i) (Real.negMulLog_nonneg (hw i).1 (hw i).2)
  rcases hm₀.eq_or_lt with hzero | hpos
  · have hz (i : I) : c i * w i = 0 := le_antisymm
      ((hm.summable.le_tsum i (fun j _ => hnn j)).trans_eq (hm.tsum_eq.trans hzero.symm)) (hnn i)
    have hterm (i : I) : c i * entropyWeight (w i) = 0 := by
      simp only [entropyWeight, mul_neg, ← mul_assoc, hz i, zero_mul, neg_zero]
    simp [hterm]
  · have hg (i : I) : c i * w i + c i * entropyWeight (w i) ≤
        c i * m - (c i * w i) * Real.log m := by
      simpa only [mul_add, mul_sub, mul_assoc] using
        mul_le_mul_of_nonneg_left (add_entropyWeight_le (hw i).1 hpos) (hc i)
    have hs := (hcs.mul_right m).sub (hm.mul_right (Real.log m))
    have hsum : Summable (fun i => c i * entropyWeight (w i)) :=
      Summable.of_nonneg_of_le he
        (fun i => (le_add_of_nonneg_left (hnn i)).trans (hg i)) hs.summable
    rw [← ENNReal.ofReal_tsum_of_nonneg he hsum]
    apply ENNReal.ofReal_le_ofReal
    have ht := (hm.add hsum.hasSum).tsum_eq.symm.trans_le
      ((hm.summable.add hsum).tsum_le_tsum hg hs.summable)
    rw [hs.tsum_eq] at ht
    calc
      _ ≤ - (m * Real.log m) := by linarith only [ht]
      _ = entropyWeight m := by simp [entropyWeight, neg_mul]

/-- The occupation probabilities of a normal state, from the original rank-one reads. -/
def oneDateOccupationProbability {I : Type} {H : Hilbert}
    (ρ : State H) (b : HilbertBasis I ℂ H.E) (i : I) : ℝ :=
  (ρ.read (outer (b i) (b i))).re

theorem oneDateOccupationProbability_nonneg {I : Type} {H : Hilbert}
    (ρ : State H) (b : HilbertBasis I ℂ H.E) (i : I) :
    0 ≤ oneDateOccupationProbability ρ b i := by
  have h := Complex.hasSum_re (readSum ρ (outer (b i) (b i)))
  simp only [outer, diagonalSquares, Complex.ofReal_re] at h
  exact h.nonneg (fun _ => sq_nonneg _)

theorem oneDateOccupationProbability_sum {I : Type} {H : Hilbert}
    (ρ : State H) (b : HilbertBasis I ℂ H.E) : HasSum (oneDateOccupationProbability ρ b) 1 := by
  refine swapSquares (f := fun n i => ‖⟪b i, ρ.vec n⟫_ℂ‖ ^ 2)
    (fun _ _ => sq_nonneg _) (fun n => basisSquares b (ρ.vec n)) ?_ ρ.trace_one
  intro i
  have h := Complex.hasSum_re (readSum ρ (outer (b i) (b i)))
  simpa only [oneDateOccupationProbability, outer, diagonalSquares, Complex.ofReal_re] using h

/-- Measurement in a complete occupation basis bounds the canonical entropy,
including for an infinite list and arbitrary normal states. -/
theorem oneDateOccupation_vonNeumann_le {I : Type} {H : Hilbert}
    (ρ : State H) (b : HilbertBasis I ℂ H.E) :
    vonNeumann ρ ≤ ∑' i, ENNReal.ofReal (entropyWeight (oneDateOccupationProbability ρ b i)) := by
  apply iSup_le
  rintro ⟨r, hr⟩
  obtain ⟨F⟩ := RelativeVariational.fullFrame_exists r hr.2
  let c (i : I) (j : F.index) := ‖⟪F.basis j, b i⟫_ℂ‖ ^ 2
  have hc (i : I) (j : F.index) : 0 ≤ c i j := sq_nonneg _
  have hcs (i : I) : HasSum (c i) 1 := by
    simpa only [b.orthonormal.1 i, one_pow] using basisSquares F.basis (b i)
  have hct (j : F.index) : HasSum (fun i => c i j) 1 := by
    simpa only [c, norm_inner_symm (F.basis j), F.basis.orthonormal.1 j, one_pow] using
      basisSquares b (F.basis j)
  have hw (j : F.index) : F.weight j ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨F.weight_nonneg j, ?_⟩
    by_cases hj : j ∈ Set.range F.active
    · obtain ⟨a, rfl⟩ := hj
      rw [F.weight_active]
      exact (r.trace_one.summable.le_tsum a.val (fun _ _ => sq_nonneg _)).trans_eq r.trace_one.tsum_eq
    · rw [F.weight_zero _ hj]
      exact zero_le_one
  have hmean (i : I) :
      HasSum (fun j => c i j * F.weight j) (oneDateOccupationProbability ρ b i) := by
    have h := Complex.hasSum_re (F.read_spectral (outer (b i) (b i)))
    rw [← hr.1] at h
    simpa only [oneDateOccupationProbability, outer, diagonalSquares, ← Complex.ofReal_mul,
      Complex.ofReal_re, c, norm_inner_symm (F.basis _), mul_comm] using h
  have hspectral :
      (∑' j, ENNReal.ofReal (entropyWeight (F.weight j))) =
        ∑' n, ENNReal.ofReal (entropyWeight (wt r n)) := by
    rw [RelativeVariational.tsum_ennreal_embedding F.active _
      (fun j hj => by simp [F.weight_zero _ hj, entropyWeight])]
    simp only [F.weight_active]
    let e : RelativeVariational.Active r ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    change _ = ∑' n, ENNReal.ofReal (entropyWeight (wt r n))
    exact (RelativeVariational.tsum_ennreal_embedding e (fun n => ENNReal.ofReal (entropyWeight (wt r n))) (fun n hn => by
      have hv : r.vec n = 0 := by
        by_contra h
        exact hn ⟨⟨n,h⟩,rfl⟩
      simp [wt, hv, entropyWeight])).symm
  rw [← hspectral]
  calc
    _ = ∑' j, ∑' i, ENNReal.ofReal (c i j * entropyWeight (F.weight j)) := by
      refine tsum_congr fun j => ?_
      simp_rw [ENNReal.ofReal_mul (hc _ _), ENNReal.tsum_mul_right,
        ← ENNReal.ofReal_tsum_of_nonneg (fun i => hc i j) (hct j).summable,
        (hct j).tsum_eq, ENNReal.ofReal_one, one_mul]
    _ = ∑' i, ∑' j, ENNReal.ofReal (c i j * entropyWeight (F.weight j)) := ENNReal.tsum_comm
    _ ≤ _ := ENNReal.tsum_le_tsum fun i => passive_entropy_row (hc i) hw (hcs i) (hmean i)

/-- The canonical oscillator entropy at finite weighted mean. -/
theorem oneDatePassiveOccupation_vonNeumann {I : Type} {H : Hilbert} (shell : I → ℕ)
    [∀ j : ℕ, Fintype {i // shell i = j}] {price : I → ℝ} {C U : ℝ}
    (hC : 0 ≤ C) (hprice : ∀ i, (2 : ℝ) ^ shell i ≤ price i)
    (hcard : ∀ j, (Fintype.card {i // shell i = j} : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ 3)
    (ρ : State H) (b : HilbertBasis (I →₀ ℕ) ℂ H.E)
    (hmean : Summable (fun a => oneDateOccupationProbability ρ b a *
      oneDatePassiveOccupationCost price a))
    (hU : (∑' a, oneDateOccupationProbability ρ b a * oneDatePassiveOccupationCost price a) ≤ U) :
    vonNeumann ρ ≤ ENNReal.ofReal ((1 + 50 * C) * (1 + U) ^ (3/4 : ℝ)) := by
  have hp := oneDateOccupationProbability_nonneg ρ b
  have hprob := oneDateOccupationProbability_sum ρ b
  obtain ⟨hs, h⟩ := oneDatePassiveOccupation_entropy shell hC hprice hcard hp hprob hmean hU
  refine (oneDateOccupation_vonNeumann_le ρ b).trans ?_
  have hnonneg (i : I →₀ ℕ) : 0 ≤ entropyWeight (oneDateOccupationProbability ρ b i) :=
    Real.negMulLog_nonneg (hp i)
      ((hprob.summable.le_tsum i (fun j _ => hp j)).trans_eq hprob.tsum_eq)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs]
  exact ENNReal.ofReal_le_ofReal h

/-- An embedding of selected sites retains the literal tagged cube price. -/
theorem oneDatePassiveOccupationCost_tagged {I ι : Type} (labels : I ↪ OneDateSiteLabel ι)
    (q : ι → ℝ) (a : I →₀ ℕ) :
    oneDatePassiveOccupationCost (fun i => q (labels i).1.1) a =
      oneDateTaggedOccupationPrice q (a.embDomain labels) := by
  simp only [oneDatePassiveOccupationCost, oneDateTaggedOccupationPrice, Finsupp.sum_embDomain]

/-- The partition estimate on the selected literal tagged sites. -/
theorem oneDateTaggedPassiveOccupation_partition {I ι : Type}
    (labels : I ↪ OneDateSiteLabel ι) (shell : I → ℕ)
    [∀ j : ℕ, Fintype {i // shell i = j}] {q : ι → ℝ} {C β : ℝ}
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hC : 0 ≤ C)
    (hprice : ∀ i, (2 : ℝ) ^ shell i ≤ q (labels i).1.1)
    (hcard : ∀ j, (Fintype.card {i // shell i = j} : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ 3) :
    let w := fun a : I →₀ ℕ => Real.exp (-(β * oneDateTaggedOccupationPrice q (a.embDomain labels)))
    Summable w ∧ 1 ≤ (∑' a, w a) ∧ Real.log (∑' a, w a) ≤ 50 * C * β⁻¹ ^ 3 := by
  simpa only [← oneDatePassiveOccupationCost_tagged labels q] using
    oneDatePassiveOccupation_partition shell hβ hβ₁ hC hprice hcard

private theorem occupation_mean_series {I : Type} {H : Hilbert}
    (ρ : State H) (b : HilbertBasis I ℂ H.E) {A : Spectrum H} {price : I → ℝ} {U : ℝ}
    (hA : Diagonal A b price) (hp : ∀ a, 0 ≤ price a) (hU : MeanBound ρ A U) :
    Summable (fun a => oneDateOccupationProbability ρ b a * price a) ∧
      (∑' a, oneDateOccupationProbability ρ b a * price a) ≤ U := by
  let p := oneDateOccupationProbability ρ b
  have hp₀ := oneDateOccupationProbability_nonneg ρ b
  have hrow (i : I) : HasSum (fun n => ‖⟪b i, ρ.vec n⟫_ℂ‖ ^ 2) (p i) := by
    simpa only [p, oneDateOccupationProbability, outer, diagonalSquares, Complex.ofReal_re] using
      Complex.hasSum_re (readSum ρ (outer (b i) (b i)))
  have hfinite (s : Finset I) : ∑ a ∈ s, p a * price a ≤ U := by
    obtain ⟨M, hM, hmax⟩ : ∃ M : ℝ, 0 < M ∧ ∀ a ∈ s, price a ≤ M := by
      obtain ⟨v, hv⟩ := (s.image price).bddAbove
      refine ⟨max v 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun a ha => ?_⟩
      exact (hv (Finset.mem_coe.mpr (Finset.mem_image_of_mem price ha))).trans (le_max_left _ _)
    let T := A.bounded (cost M)
    have hcol (n : ℕ) :
        HasSum (fun a => ‖⟪b a, ρ.vec n⟫_ℂ‖ ^ 2 * clip M (price a))
          (⟪ρ.vec n, T (ρ.vec n)⟫_ℂ).re := by
      apply (Complex.hasSum_re (b.hasSum_inner_mul_inner (ρ.vec n) (T (ρ.vec n)))).congr_fun
      intro a
      symm
      change (⟪ρ.vec n,b a⟫_ℂ * ⟪b a,A.bounded (cost M) (ρ.vec n)⟫_ℂ).re = _
      rw [hA.boundedCoeff (costBB hM.le), ← inner_conj_symm (ρ.vec n) (b a), cost,
        mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
        mul_comm]
    have hsum : HasSum (fun a => p a * clip M (price a)) (ρ.read T).re :=
      swapSquares (f := fun n a => ‖⟪b a, ρ.vec n⟫_ℂ‖ ^ 2 * clip M (price a))
        (fun _ _ => mul_nonneg (sq_nonneg _) (clipNonneg _ _)) hcol
        (fun a => (hrow a).mul_right _) (Complex.hasSum_re (readSum ρ T))
    have hread : (ρ.read T).re ≤ U := by
      apply (ENNReal.ofReal_le_ofReal_iff hU.2).mp
      exact (le_iSup (fun t : {r : ℝ // 0 < r} =>
        ENNReal.ofReal (ρ.read (A.bounded (cost t.val))).re) ⟨M,hM⟩).trans hU.1
    calc
      _ = ∑ a ∈ s, p a * clip M (price a) :=
        Finset.sum_congr rfl fun a ha => by rw [clipEq (hp a) (hmax a ha)]
      _ ≤ _ := (hsum.summable.sum_le_tsum s (fun a _ =>
        mul_nonneg (hp₀ a) (clipNonneg _ _))).trans (hsum.tsum_eq.trans_le hread)
  have hnonneg (a : I) : 0 ≤ p a * price a := mul_nonneg (hp₀ a) (hp a)
  exact ⟨summable_of_sum_le hnonneg hfinite, Real.tsum_le_of_sum_le hnonneg hfinite⟩

/-- The Gibbs bound consumes the canonical spectral mean on the given
occupation basis and its original diagonal prices. -/
theorem oneDatePassiveOccupation_vonNeumann_of_mean {I : Type} {H : Hilbert} (shell : I → ℕ)
    [∀ j : ℕ, Fintype {i // shell i = j}] {price : I → ℝ} {C U : ℝ}
    (hC : 0 ≤ C) (hprice : ∀ i, (2 : ℝ) ^ shell i ≤ price i)
    (hcard : ∀ j, (Fintype.card {i // shell i = j} : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ 3)
    (ρ : State H) (b : HilbertBasis (I →₀ ℕ) ℂ H.E) {A : Spectrum H}
    (hA : Diagonal A b (oneDatePassiveOccupationCost price)) (hU : MeanBound ρ A U) :
    vonNeumann ρ ≤ ENNReal.ofReal ((1 + 50 * C) * (1 + U) ^ (3/4 : ℝ)) := by
  obtain ⟨hs, hm⟩ := occupation_mean_series ρ b hA (passive_cost_nonneg
    (fun i => (pow_nonneg (by norm_num) _).trans (hprice i))) hU
  exact oneDatePassiveOccupation_vonNeumann shell hC hprice hcard ρ b hs hm

/-- Conditioning on a sharp event spends at most the original spectral mean
divided by the mass of that event. -/
theorem oneDateSpectralBranch_mean {H : Hilbert} (ρ σ : State H) (A : Spectrum H)
    {D : Set ℝ} (hD : MeasurableSet D) {p U : ℝ} (hp : 0 < p)
    (hU : MeanBound ρ A U)
    (hread : ∀ T, ρ.read (sandwich (A.P D) T) = (p : ℂ) * σ.read T) :
    MeanBound σ A (U / p) := by
  have hnonneg := div_nonneg hU.2 hp.le
  refine ⟨iSup_le fun t => ENNReal.ofReal_le_ofReal ?_, hnonneg⟩
  let f := ind D
  let g := cost t.val
  have hf := indBB hD
  have hg := costBB t.property.le
  have hcomp : sandwich (A.P D) (A.bounded g) = A.bounded (f * (g * f)) := by
    change (A.P D).adjoint.comp ((A.bounded g).comp (A.P D)) = _
    have hself : (A.P D).adjoint = A.P D := A.symm D hD
    have hin : (A.bounded g).comp (A.bounded f) = A.bounded (g * f) :=
      ContinuousLinearMap.ext (boundedMul A hg hf)
    have hout : (A.bounded f).comp (A.bounded (g * f)) = A.bounded (f * (g * f)) :=
      ContinuousLinearMap.ext (boundedMul A hf (bbMul hg hf))
    rw [hself, ← boundedInd _ hD, hin, hout]
  have hmono : (ρ.read (sandwich (A.P D) (A.bounded g))).re ≤
      (ρ.read (A.bounded g)).re := by
    rw [hcomp, readSpectral ρ A (bbMul hf (bbMul hg hf)), readSpectral ρ A hg]
    have he₁ : (∫ x, (f * (g * f)) x ∂stateLaw ρ A).re =
        ∫ x, ((f * (g * f)) x).re ∂stateLaw ρ A :=
      (integral_re (𝕜 := ℂ) (bbInt (stateLaw ρ A) (bbMul hf (bbMul hg hf)))).symm
    have he₂ : (∫ x, g x ∂stateLaw ρ A).re = ∫ x, (g x).re ∂stateLaw ρ A :=
      (integral_re (𝕜 := ℂ) (bbInt (stateLaw ρ A) hg)).symm
    change (∫ x, (f * (g * f)) x ∂stateLaw ρ A).re ≤
      (∫ x, g x ∂stateLaw ρ A).re
    rw [he₁, he₂]
    refine integral_mono (bbInt (stateLaw ρ A) (bbMul hf (bbMul hg hf))).re
      (bbInt (stateLaw ρ A) hg).re fun x => ?_
    by_cases hx : x ∈ D
    · simp [f, ind, hx]
    · simpa [f, g, ind, cost, hx] using clipNonneg t.val x
  have hclip : (ρ.read (A.bounded g)).re ≤ U :=
    (ENNReal.ofReal_le_ofReal_iff hU.2).mp
      ((le_iSup (fun b : {r : ℝ // 0 < r} =>
        ENNReal.ofReal (ρ.read (A.bounded (cost b.val))).re) t).trans hU.1)
  have h := hmono.trans hclip
  rw [hread, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  change (σ.read (A.bounded g)).re ≤ U / p
  exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using h)

/-- The rejected oscillator marginal at the original sharp price cut.
The marginal can be supplied by a joint read with any retained idle. -/
theorem oneDatePassiveOccupation_rejected_vonNeumann {I ι : Type} {H : Hilbert}
    (labels : I ↪ OneDateSiteLabel ι) (shell : I → ℕ)
    [∀ j : ℕ, Fintype {i // shell i = j}] {q : ι → ℝ} {C U R p : ℝ}
    (hC : 0 ≤ C) (hprice : ∀ i, (2 : ℝ) ^ shell i ≤ q (labels i).1.1)
    (hcard : ∀ j, (Fintype.card {i // shell i = j} : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ 3)
    (ρ σ : State H) (b : HilbertBasis (I →₀ ℕ) ℂ H.E) {A : Spectrum H}
    (hA : Diagonal A b (fun a => oneDateTaggedOccupationPrice q (a.embDomain labels)))
    (hU : MeanBound ρ A U) (hp : 0 < p)
    (hread : ∀ T, ρ.read (sandwich (A.P (Set.Ioi R)) T) = (p : ℂ) * σ.read T) :
    vonNeumann σ ≤ ENNReal.ofReal ((1 + 50 * C) * (1 + U / p) ^ (3/4 : ℝ)) := by
  have hcost : Diagonal A b (oneDatePassiveOccupationCost (fun i => q (labels i).1.1)) :=
    (funext (oneDatePassiveOccupationCost_tagged labels q)).symm ▸ hA
  exact oneDatePassiveOccupation_vonNeumann_of_mean shell hC hprice hcard σ b hcost
    (oneDateSpectralBranch_mean ρ σ A measurableSet_Ioi hp hU hread)

/-- The amplified weighted mean uses precisely the oscillator marginal. -/
theorem oneDatePassiveOccupation_mean_of_idle {H : Hilbert} {IdleRef : Type} [Countable IdleRef]
    {ρ : State H} {τ : Density (Idle H IdleRef)} (hm : HasMarginal τ ρ)
    (A : Spectrum H) {U : ℝ} (hU : 0 ≤ U) (h : jointMean τ A ≤ ENNReal.ofReal U) :
    MeanBound ρ A U := by
  rw [idleMean ρ hm A, ← trueMean] at h
  exact ⟨h, hU⟩

/-- The rejected branch of the original amplified operation obeys the same
Gibbs bound after taking the oscillator marginal. -/
theorem oneDatePassiveOccupation_rejected_of_idle {I ι : Type} {H : Hilbert}
    {IdleRef : Type} [Countable IdleRef]
    (labels : I ↪ OneDateSiteLabel ι) (shell : I → ℕ)
    [∀ j : ℕ, Fintype {i // shell i = j}] {q : ι → ℝ} {C U R : ℝ}
    (hC : 0 ≤ C) (hprice : ∀ i, (2 : ℝ) ^ shell i ≤ q (labels i).1.1)
    (hcard : ∀ j, (Fintype.card {i // shell i = j} : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ 3)
    {ρ σ : State H} {τ υ : Density (Idle H IdleRef)}
    (hρ : HasMarginal τ ρ) (hσ : HasMarginal υ σ)
    (b : HilbertBasis (I →₀ ℕ) ℂ H.E) {A : Spectrum H}
    (hA : Diagonal A b (fun a => oneDateTaggedOccupationPrice q (a.embDomain labels)))
    (hU₀ : 0 ≤ U) (hU : jointMean τ A ≤ ENNReal.ofReal U)
    (M : Operation H H) (hM : ∀ T, M.pull T = sandwich (A.P (Set.Ioi R)) T)
    (hbranch : (extendOp IdleRef M).conditionalState τ υ) :
    vonNeumann σ ≤ ENNReal.ofReal
      ((1 + 50 * C) * (1 + U / (extendOp IdleRef M).probability τ) ^ (3/4 : ℝ)) := by
  refine oneDatePassiveOccupation_rejected_vonNeumann (R := R) labels shell hC hprice hcard ρ σ b hA
    (oneDatePassiveOccupation_mean_of_idle hρ A hU₀ hU) hbranch.1 fun T => ?_
  have h := hbranch.2 (amplify IdleRef T)
  rw [extendedTest M hρ T, hM, marginalIff.mp hσ T, Complex.real_smul] at h
  exact h

end QG.Scalar.Laboratory
