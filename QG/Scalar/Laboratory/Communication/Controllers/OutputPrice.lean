import QG.Scalar.Laboratory.Communication.Controllers.PriceGraph
import QG.Scalar.Laboratory.Communication.Controllers.CostPrice
import QG.Canonical.Calibrations
import QG.Witness.Frames
import QG.Scalar.Laboratory.Paths.PathPeak

/-! Fixed-order prices on every reduced physical presentation of the
bare wait and the two flagged openings. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal InnerProductSpace ComplexOrder

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open private QG.Scalar.Measurements.Laboratory.jointLaw_lintegral from QG.Scalar.Laboratory.Communication.Controllers.PriceGraph

open private QG.Scalar.Laboratory.PathPeak.positive_iff_quadratic
  QG.Scalar.Laboratory.PathPeak.channel_positive QG.Scalar.Laboratory.PathPeak.ev_rankOne_self
  from QG.Scalar.Laboratory.Paths.PathPeak

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private def priceSpectrum (x : Realized c) : Spectrum x.H :=
  (⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ : Sectors x.H).jointEnergy (c.hbar / c.mass) 1

private def priceWeight (m : ℕ) (e : ℝ) : ℝ := (1 + e)^(2*m)

private theorem priceWeight_measurable (m : ℕ) : Measurable (priceWeight m) := by
  unfold priceWeight
  fun_prop

private theorem priceWeight_nonneg (m : ℕ) (e : ℝ) : 0 ≤ priceWeight m e := by
  rw [priceWeight, pow_mul]
  exact pow_nonneg (sq_nonneg _) _

private theorem priceSq_lintegral (m : ℕ) (v : x.H.E) :
    priceSq x m v = ∫⁻ e, ENNReal.ofReal (priceWeight m e) ∂(priceSpectrum x).law v := by
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  change priceSq x m v = ∫⁻ e, ENNReal.ofReal (priceWeight m e) ∂(S.jointEnergy _ 1).law v
  rw [QG.Scalar.Measurements.Laboratory.jointLaw_lintegral S (c.hbar / c.mass) v (priceWeight_measurable m).ennreal_ofReal, priceSq]
  apply tsum_congr
  intro n
  apply lintegral_congr
  intro k
  have he : (shellEnergy (c.hbar / c.mass) 1).value n k =
      (n : ℝ) + (freeTotal c.hbar k).1 / c.mass := by
    simp only [shellEnergy_value, freeTotal_time, mul_one, Finset.sum_div]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, ← ENNReal.ofReal_mul (priceWeight_nonneg m _)]
  simp only [S, priceWeight, add_assoc]

private theorem statePrice_lintegral (m : ℕ) (σ : State x.H) :
    (∑' i, priceSq x m (x.J.symm (σ.vec i))) =
      ∫⁻ e, ENNReal.ofReal (priceWeight m e)
        ∂Witness.stateLaw (Witness.inFrame x.J.symm σ) (priceSpectrum x) := by
  rw [Witness.stateLaw, lintegral_sum_measure]
  exact tsum_congr fun i => priceSq_lintegral m (x.J.symm (σ.vec i))

/-- Total price depends only on the normal readings of the physical state. -/
theorem statePrice_congr (m : ℕ) {ρ σ : State x.H} (h : SameState ρ σ) :
    (∑' i, priceSq x m (x.J.symm (ρ.vec i))) =
      ∑' i, priceSq x m (x.J.symm (σ.vec i)) := by
  have hf : SameState (Witness.inFrame x.J.symm ρ) (Witness.inFrame x.J.symm σ) := by
    intro B
    rw [Witness.pushed, Witness.pushed, h]
  rw [statePrice_lintegral, statePrice_lintegral, Witness.sameLaw _ hf]

private theorem bareColumn_mass (ρ : State x.H) (j : ℕ) (a : ℝ) :
    (∑' i, ENNReal.ofReal (‖bareColumn ρ j a i‖^2)) = 1 := by
  simp only [bareColumn, LinearIsometryEquiv.norm_map]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ρ.trace_one.summable,
    ρ.trace_one.tsum_eq, ENNReal.ofReal_one]

private theorem bareColumn_read {ρ σ : State x.H} {j : ℕ} {a : ℝ}
    (h : Reduced (waitMap x ((a+physicalS j)*c.length)) ρ σ) :
    SameState σ (Witness.inFrame (x.wait (c.length*(a+physicalS j))) ρ) := by
  intro B
  rw [h B, Witness.pushed]
  simp only [waitMap, mul_comm c.length]

/-- Every physical presentation of the bare wait has the fixed-order
cost cap on its free columns, including at both endpoints. -/
theorem before_priceSq_le {w : Field x} {ι : Type} {A : OscFrame w ι}
    {j m q : ℕ} {ε t a : ℝ} (U : Canonical.Timing.StockBand A j ε)
    (hj : 2 ≤ j) (hm : m ≤ q) {ρ τ σ : State x.H}
    (hBefore : Canonical.Timing.before U q t ρ τ)
    (ha : a ∈ Set.Icc (-physicalS j) t)
    (hOut : Reduced (waitMap x ((a+physicalS j)*c.length)) ρ σ) :
    (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤ ENNReal.ofReal ((costPricePolynomial m j)^2) := by
  rw [statePrice_congr m (bareColumn_read hOut)]
  have hMass : (∑' i, ENNReal.ofReal (‖bareColumn ρ j a i‖^2)) ≤ ENNReal.ofReal ((1 : ℝ)^2) := by
    rw [bareColumn_mass]
    norm_num
  change (∑' i, priceSq x m (x.J.symm (bareColumn ρ j a i))) ≤ _
  simpa only [abs_one, max_self, mul_one] using costThrough_priceSq_le U hj hm (hBefore a ha) hMass

private def boundedWeight (m k : ℕ) (e : ℝ) : ℝ := min (priceWeight m e) k

private theorem boundedWeight_nonneg (m k : ℕ) (e : ℝ) : 0 ≤ boundedWeight m k e :=
  le_min (priceWeight_nonneg m e) (Nat.cast_nonneg k)

private theorem boundedWeight_measurable (m k : ℕ) : Measurable (boundedWeight m k) :=
  (priceWeight_measurable m).min measurable_const

private theorem boundedWeight_borel (m k : ℕ) :
    IsBoundedBorel (fun e => (boundedWeight m k e : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp (boundedWeight_measurable m k), k, fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (boundedWeight_nonneg m k e)]
  exact min_le_right _ _

private theorem boundedWeight_integrable (m k : ℕ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (boundedWeight m k) μ := by
  apply Integrable.of_bound (C := (k : ℝ)) (boundedWeight_measurable m k).aestronglyMeasurable
  exact ae_of_all _ fun e => by
    rw [Real.norm_of_nonneg (boundedWeight_nonneg m k e)]
    exact min_le_right _ _

private def priceTest (x : Realized c) (m k : ℕ) : Op x.H :=
  (priceSpectrum x).bounded (fun e => (boundedWeight m k e : ℂ))

private theorem priceTest_diag (m k : ℕ) (v : x.H.E) :
    ev v (priceTest x m k) = ↑(∫ e, boundedWeight m k e ∂(priceSpectrum x).law v) := by
  rw [ev, priceTest, boundedDiag _ (boundedWeight_borel m k), integral_complex_ofReal]

private theorem columnTest_le_price (m k : ℕ) (v : x.H.E) :
    ENNReal.ofReal (∫ e, boundedWeight m k e ∂(priceSpectrum x).law v) ≤ priceSq x m v := by
  let μ := (priceSpectrum x).law v
  let _ := (priceSpectrum x).finite v
  rw [priceSq_lintegral, ofReal_integral_eq_lintegral_ofReal (boundedWeight_integrable m k μ)
    (ae_of_all _ (boundedWeight_nonneg m k))]
  exact lintegral_mono fun e => ENNReal.ofReal_le_ofReal (min_le_left _ _)

private theorem priceTest_sum_le (m k : ℕ) (v : ℕ → x.H.E) {B : ℝ}
    (h : (∑' i, priceSq x m (v i)) ≤ ENNReal.ofReal (B^2)) :
    let d (i : ℕ) := ∫ e, boundedWeight m k e ∂(priceSpectrum x).law (v i)
    Summable d ∧ (∑' i, d i) ≤ B^2 := by
  dsimp only
  let d (i : ℕ) := ∫ e, boundedWeight m k e ∂(priceSpectrum x).law (v i)
  have hn (i : ℕ) : 0 ≤ d i := integral_nonneg (boundedWeight_nonneg m k)
  have hb : (∑' i, ENNReal.ofReal (d i)) ≤ ENNReal.ofReal (B^2) :=
    (ENNReal.tsum_le_tsum fun i => columnTest_le_price m k (v i)).trans h
  have hs : Summable d := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs] at hb
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hb⟩

private theorem statePrice_le_of_tests (m : ℕ) (σ : State x.H) {B : ℝ}
    (h : ∀ k, ((Witness.inFrame x.J.symm σ).read (priceTest x m k)).re ≤ B^2) :
    (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤ ENNReal.ofReal (B^2) := by
  let σf := Witness.inFrame x.J.symm σ
  let μ := Witness.stateLaw σf (priceSpectrum x)
  let f (k : ℕ) (e : ℝ) := ENNReal.ofReal (boundedWeight m k e)
  have hf : ∀ k : ℕ, Measurable (f k) := fun k => (boundedWeight_measurable m k).ennreal_ofReal
  have hm : Monotone f := fun _ _ h e => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h))
  have he (e : ℝ) : ENNReal.ofReal (priceWeight m e) = ⨆ k, f k e := by
    refine le_antisymm ?_ (iSup_le fun k => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨k, hk⟩ := exists_nat_ge (priceWeight m e)
    exact le_iSup_of_le k (by simpa only [f, boundedWeight, min_eq_left hk] using le_rfl)
  rw [statePrice_lintegral]
  change (∫⁻ e, ENNReal.ofReal (priceWeight m e) ∂μ) ≤ _
  simp_rw [he]
  rw [lintegral_iSup hf hm]
  apply iSup_le
  intro k
  have hr : σf.read (priceTest x m k) = ↑(∫ e, boundedWeight m k e ∂μ) := by
    rw [priceTest, Witness.readSpectral _ _ (boundedWeight_borel m k), integral_complex_ofReal]
  rw [show (∫⁻ e, f k e ∂μ) =
      ENNReal.ofReal ((σf.read (priceTest x m k)).re) by
        rw [hr, Complex.ofReal_re]
        exact (ofReal_integral_eq_lintegral_ofReal (boundedWeight_integrable m k μ)
          (ae_of_all _ (boundedWeight_nonneg m k))).symm]
  exact ENNReal.ofReal_le_ofReal (h k)

private theorem positive_register_read_le {β : Type} [Fintype β]
    (input : State (Register β)) (A : Op (Register β)) (hA : A.IsPositive) {D : ℝ}
    (hD : ∀ l : β, (ev (ket l) A).re ≤ D) :
    (input.read A).re ≤ (Fintype.card β : ℝ) * D := by
  have hvec (v : (Register β).E) :
      (ev v A).re ≤ (∑ i : β, (ev (ket i) A).re) * ‖v‖ ^ 2 := by
    obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1 hA
    have he (z : (Register β).E) :
        (ev z (∑ i, InnerProductSpace.rankOne ℂ (u i) (u i))).re =
          ∑ i, ‖⟪u i, z⟫_ℂ‖ ^ 2 := by
      simp only [ev, sum_apply, inner_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => QG.Scalar.Laboratory.PathPeak.ev_rankOne_self z (u i)
    simp only [he]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin m)))]
    simp only [ket, (EuclideanSpace.basisFun β ℂ).sum_sq_norm_inner_left, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hTrace : (∑ i : β, (ev (ket i) A).re) ≤ (Fintype.card β : ℝ) * D := by
    simpa using (Finset.sum_le_sum fun i _ => hD i :
      (∑ i : β, (ev (ket i) A).re) ≤ ∑ _ : β, D)
  rw [Density.read]
  rw [Complex.re_tsum (readSum input A).summable]
  refine ((Complex.reCLM.summable (readSum input A).summable).tsum_le_tsum
    (fun i => (hvec _).trans (mul_le_mul_of_nonneg_right hTrace (sq_nonneg _)))
    (input.trace_one.summable.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, input.trace_one.tsum_eq, mul_one]

private theorem split_twoFlags_inner {β : Type} [Fintype β] {K : Hilbert}
    (J : Split x.H (Register (Option β)) K) (l : β) (B : Op x.H)
    (u v : x.H.E) :
    ev (J.pair u (ket none) + J.pair v (ket (some l))) (J.left.pull B) = ev u B + ev v B := by
  have hk (f g : Option β) : ⟪ket f, ket g⟫_ℂ = if f = g then 1 else 0 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Option β) ℂ).orthonormal f g
  simp only [ev, map_add, inner_add_left, inner_add_right, J.first, J.inner, hk,
    ite_true, show (none : Option β) ≠ some l by simp, Option.some_ne_none, ite_false, mul_zero, mul_one,
    add_zero, zero_add]

private theorem split_twoFlags_mass {β : Type} [Fintype β] {K : Hilbert}
    (supply : Supply β x.H K) (J : Split x.H (Register (Option β)) K)
    (l : β) (v u₀ u₁ : x.H.E)
    (he : supply.enter l v = J.pair u₀ (ket none) + J.pair u₁ (ket (some l))) :
    ‖u₀‖^2 + ‖u₁‖^2 = ‖v‖^2 := by
  have h := congrArg Complex.re (split_twoFlags_inner J l 1 u₀ u₁)
  rw [← he, J.left.total] at h
  simp only [ev, one_apply_eq_self, Complex.add_re,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re, LinearIsometry.norm_map] at h
  exact h.symm

private theorem flaggedOutput_priceSq_le {w : Field x} {ι β : Type} [Fintype β]
    {A : OscFrame w ι} {K : Hilbert} {j m q : ℕ} {ε t a : ℝ}
    (U : Canonical.Timing.StockBand A j ε) (hj : 2 ≤ j) (hm : m ≤ q)
    (supply : Supply β x.H K) (J : Split x.H (Register (Option β)) K)
    (b₀ b₁ : β → Op x.H)
    (hEnter : ∀ l v, supply.enter l v = J.pair (b₀ l v) (ket none) + J.pair (b₁ l v) (ket (some l)))
    {ρ : State x.H} {σ : State x.H} {input : State (Register β)}
    (hStock : Reduced (waitMap x ((t+physicalS j)*c.length)) ρ supply.stock)
    (hOut : Reduced (supply.output.pull ∘ J.left.pull ∘ waitMap x (c.length*(a-t))) input σ)
    (hCost₀ : ∀ l, ∃ u, Canonical.Timing.costThrough U q a
      (fun i => x.wait (c.length*(a-t)) (b₀ l (bareColumn ρ j t i))) u)
    (hCost₁ : ∀ l, ∃ u, Canonical.Timing.costThrough U q a
      (fun i => x.wait (c.length*(a-t)) (b₁ l (bareColumn ρ j t i))) u) :
    (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤
      ENNReal.ofReal ((2 * ((Fintype.card β : ℝ) + 1) * costPricePolynomial m j)^2) := by
  let W := x.wait (c.length*(a-t))
  let P := costPricePolynomial m j
  let v (b : β → Op x.H) (l : β) (i : ℕ) := W (b l (bareColumn ρ j t i))
  have hMass (l : β) (i : ℕ) :
      ‖v b₀ l i‖^2 + ‖v b₁ l i‖^2 = ‖bareColumn ρ j t i‖^2 := by
    simp only [v, LinearIsometryEquiv.norm_map]
    exact split_twoFlags_mass supply J l _ _ _ (hEnter l _)
  have hBranch (b : β → Op x.H) (l : β)
      (hNorm : ∀ i, ‖v b l i‖^2 ≤ ‖bareColumn ρ j t i‖^2)
      (hCost : ∃ u, Canonical.Timing.costThrough U q a (v b l) u) :
      (∑' i, priceSq x m (x.J.symm (v b l i))) ≤ ENNReal.ofReal (P^2) := by
    obtain ⟨u, hu⟩ := hCost
    have hB : (∑' i, ENNReal.ofReal (‖v b l i‖^2)) ≤ ENNReal.ofReal ((1 : ℝ)^2) := by
      calc
        _ ≤ ∑' i, ENNReal.ofReal (‖bareColumn ρ j t i‖^2) :=
          ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (hNorm i)
        _ = _ := by rw [bareColumn_mass]; norm_num
    simpa only [P, abs_one, max_self, mul_one] using costThrough_priceSq_le U hj hm hu hB
  have h₀ (l : β) : (∑' i, priceSq x m (x.J.symm (v b₀ l i))) ≤ ENNReal.ofReal (P^2) :=
    hBranch b₀ l (fun i => (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hMass l i)) (hCost₀ l)
  have h₁ (l : β) : (∑' i, priceSq x m (x.J.symm (v b₁ l i))) ≤ ENNReal.ofReal (P^2) :=
    hBranch b₁ l (fun i => (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (hMass l i)) (hCost₁ l)
  apply statePrice_le_of_tests
  intro k
  let B := priceTest x m k
  let C := pullOp W (pullOp x.J.symm B)
  let T := supply.output.pull (J.left.pull C)
  have hB (z : x.H.E) : 0 ≤ ev z B := by
    rw [priceTest_diag]
    exact_mod_cast integral_nonneg (boundedWeight_nonneg m k)
  have hC (z : x.H.E) : ev z C = ev (x.J.symm (W z)) B := by
    simp only [C, ev, ← Witness.rotationPull, Witness.rotationInner]
  have hT : T.IsPositive :=
    QG.Scalar.Laboratory.PathPeak.channel_positive supply.output
      (QG.Scalar.Laboratory.PathPeak.channel_positive J.left
        ((QG.Scalar.Laboratory.PathPeak.positive_iff_quadratic C).mpr fun z => (hC z).trans_ge (hB _)))
  have hStock' := bareColumn_read hStock
  have hDiag (l : β) : (ev (ket l) T).re ≤ P^2 + P^2 := by
    have hTest₀ := priceTest_sum_le m k (fun i => x.J.symm (v b₀ l i)) (h₀ l)
    have hTest₁ := priceTest_sum_le m k (fun i => x.J.symm (v b₁ l i)) (h₁ l)
    let d (b : β → Op x.H) (i : ℕ) := ∫ e, boundedWeight m k e ∂(priceSpectrum x).law (x.J.symm (v b l i))
    change (⟪ket l, supply.output.pull (J.left.pull C) (ket l)⟫_ℂ).re ≤ _
    rw [supply.independent, hStock', Density.read]
    have he (i : ℕ) :
        ⟪bareColumn ρ j t i, (supply.enter l).toContinuousLinearMap.adjoint
          ((J.left.pull C) (supply.enter l (bareColumn ρ j t i)))⟫_ℂ =
            ((d b₀ i + d b₁ i : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ev (supply.enter l (bareColumn ρ j t i)) (J.left.pull C) = _
      rw [hEnter, split_twoFlags_inner, hC, hC, priceTest_diag, priceTest_diag, Complex.ofReal_add]
    change (∑' i, ⟪bareColumn ρ j t i, (supply.enter l).toContinuousLinearMap.adjoint
      ((J.left.pull C) (supply.enter l (bareColumn ρ j t i)))⟫_ℂ).re ≤ _
    simp only [he, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [hTest₀.1.tsum_add hTest₁.1]
    exact add_le_add hTest₀.2 hTest₁.2
  change ((Witness.inFrame x.J.symm σ).read B).re ≤ _
  rw [Witness.pushed, hOut]
  change (input.read T).re ≤ _
  refine (positive_register_read_le input T hT hDiag).trans ?_
  let d := (Fintype.card β : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  calc
    d * (P^2 + P^2) = (2*d) * P^2 := by ring
    _ ≤ (2 * (d + 1))^2 * P^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg P)
      nlinarith [sq_nonneg d]
    _ = (2 * (d + 1) * P)^2 := by ring

/-- Fixed-order price on every presentation of the main opening's
local field output, for arbitrary mixed register input. -/
theorem operated_priceSq_le {w : Field x} {ι : Type} {A : OscFrame w ι}
    {L : Pilot ι} {o : Opening A} {D : Dials A L} {j m q n : ℕ}
    {ε t a stop : ℝ} {tag : ℤ} (U : Canonical.Timing.StockBand A j ε)
    (hj : 2 ≤ j) (hm : m ≤ q) {ρ τ σ : State x.H} {input : State (Register ScalarModel.Lab.Letter)}
    {E : Compared U.D o D n (physicalS j) tag t}
    (hOperated : Canonical.Timing.operated U q stop ρ τ E)
    (ha : a ∈ Set.Icc t stop)
    (hStock : Reduced (waitMap x ((t+physicalS j)*c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.localOutput (a-t)) input σ) :
    (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤
      ENNReal.ofReal ((2 * ((Fintype.card ScalarModel.Lab.Letter : ℝ) + 1) * costPricePolynomial m j)^2) := by
  have hOut' : Reduced
      (o.supply.output.pull ∘ o.split.left.pull ∘ waitMap x (c.length*(a-t))) input σ := by
    simpa only [Opening.localOutput, mul_comm c.length] using hOut
  refine flaggedOutput_priceSq_le U hj hm o.supply o.split (fun l => branch o l none)
    (fun l => branch o l (some l)) (fun l z => ?_) hStock hOut'
    (fun l => ⟨_, (hOperated l none a ha).1⟩)
    (fun l => ⟨_, (hOperated l (some l) a ha).1⟩)
  simp only [branch, ite_true]
  exact o.branches l z

/-- Fixed-order price on every presentation of the supplementary
offer's field output, for arbitrary mixed register input. -/
theorem trialOperated_priceSq_le {w : Field x} {ι β : Type} [Fintype β]
    {A : OscFrame w ι} {L : Pilot ι} {press : β → (ι → ℕ) → ι → ℕ}
    {o : Canonical.Timing.Fresh A press} {D : Dials A L} {j m q n : ℕ}
    {ε t a stop : ℝ} {tag : ℤ} (U : Canonical.Timing.StockBand A j ε)
    (hj : 2 ≤ j) (hm : m ≤ q) {ρ τ σ : State x.H} {input : State (Register β)}
    {E : Canonical.Timing.ComparedTrial U.D o D n (physicalS j) tag t}
    (hOperated : Canonical.Timing.trialOperated U q stop ρ τ E)
    (ha : a ∈ Set.Icc t stop)
    (hStock : Reduced (waitMap x ((t+physicalS j)*c.length)) ρ o.supply.stock)
    (hOut : Reduced (o.output (a-t)) input σ) :
    (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤
      ENNReal.ofReal ((2 * ((Fintype.card β : ℝ) + 1) * costPricePolynomial m j)^2) := by
  refine flaggedOutput_priceSq_le U hj hm o.supply o.split
    (fun l => Canonical.Timing.freshBranch o l none)
    (fun l => Canonical.Timing.freshBranch o l (some l)) (fun l z => ?_) hStock hOut
    (fun l => ⟨_, (hOperated l none a ha).1⟩)
    (fun l => ⟨_, (hOperated l (some l) a ha).1⟩)
  simp only [Canonical.Timing.freshBranch, ite_true]
  exact o.offer l z

/-- Apply the main bound using the opening stock from the actual
program debit. -/
theorem programDebit_output_priceSq_le {w : Field x} {ι : Type} [Fintype ι]
    {T : Installation w ι} {s : Program} {L : Pilot ι} {D : Dials T.modes L}
    {j m q n : ℕ} {ε t a stop : ℝ} {tag : ℤ} (U : Canonical.Timing.StockBand T.modes j ε)
    (hj : 2 ≤ j) (hm : m ≤ q) {τ σ : State x.H} {input : State (Register ScalarModel.Lab.Letter)}
    {E : Compared U.D (T.openAt s t) D n (physicalS j) tag t}
    (hOperated : Canonical.Timing.operated U q stop (T.install s) τ E)
    (ha : a ∈ Set.Icc t stop) (hDebit : Canonical.Timing.programDebit T s j n ε t)
    (hOut : Reduced ((T.openAt s t).localOutput (a-t)) input σ) :
    (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤
      ENNReal.ofReal ((2 * ((Fintype.card ScalarModel.Lab.Letter : ℝ) + 1) * costPricePolynomial m j)^2) :=
  operated_priceSq_le U hj hm hOperated ha hDebit.1 hOut

/-- Apply the trial bound using the stock from the selected offer at
its actual opening time. -/
theorem offerAt_output_priceSq_le {w : Field x} {ι β : Type} [Fintype ι] [Fintype β]
    {T : Installation w ι} {L : Pilot ι} {D : Dials T.modes L}
    {press : β → (ι → ℕ) → ι → ℕ} {o : Canonical.Timing.Fresh T.modes press}
    {j m q n : ℕ} {ε t a stop : ℝ} {tag : ℤ} (U : Canonical.Timing.StockBand T.modes j ε)
    (hj : 2 ≤ j) (hm : m ≤ q) {ρ τ σ : State x.H} {input : State (Register β)}
    {E : Canonical.Timing.ComparedTrial U.D o D n (physicalS j) tag t}
    (hOperated : Canonical.Timing.trialOperated U q stop ρ τ E)
    (ha : a ∈ Set.Icc t stop) {z : Canonical.Timing.Check} {direct : Bool} {axes : Set ι}
    {zero : β} {inputs : Set (State (Register β))} {grid : Canonical.Timing.TrialGrid T.modes}
    (hOffer : Canonical.Timing.offerAt T z direct ρ j n ε axes zero inputs grid t o)
    (hOut : Reduced (o.output (a-t)) input σ) :
    (∑' i, priceSq x m (x.J.symm (σ.vec i))) ≤
      ENNReal.ofReal ((2 * ((Fintype.card β : ℝ) + 1) * costPricePolynomial m j)^2) :=
  trialOperated_priceSq_le U hj hm hOperated ha hOffer.2.2.1 hOut

end QG.Scalar.Measurements.Laboratory
