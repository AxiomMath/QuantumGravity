import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedLoad

/-! Rapid annular bounds for the free part of the exact coefficient and rate fields. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private partialD_spatialDilate from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular
open private entry_scaleRates from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation

private theorem norm_axis_eq_one (i : Axis) : ‖axis i‖ = 1 := by simp [axis, PiLp.norm_single]

private theorem norm_partialD_le_iterated_one (f : Function3) (i : Axis) (x : Space3) :
    ‖partialD f i x‖ ≤ ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [show partialD f i x = iteratedFDeriv ℝ 1 f x (fun _ => axis i) by
    rw [iteratedFDeriv_one_apply]; rfl]
  exact ContinuousMultilinearMap.unit_le_opNorm _ ((pi_norm_le_iff_of_nonneg zero_le_one).2
    (fun _ => (norm_axis_eq_one i).le))

private theorem norm_partialD₂_le_iterated_two (f : Function3) (hf : ContDiff ℝ 2 f)
    (i k : Axis) (x : Space3) : ‖partialD (partialD f i) k x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have he :
      iteratedFDeriv ℝ 1 (partialD f i) x (fun _ => axis k) =
        iteratedFDeriv ℝ 2 f x (Fin.snoc (fun _ : Fin 1 => axis k) (axis i)) := by
    let E := ContinuousLinearMap.apply ℝ ℝ (axis i)
    have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by rfl)
    change iteratedFDeriv ℝ 1 (E ∘ fderiv ℝ f) x (fun _ => axis k) = _
    rw [E.iteratedFDeriv_comp_left hfd.contDiffAt le_rfl,
      iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
    rfl
  rw [iteratedFDeriv_one_apply] at he
  rw [show partialD (partialD f i) k x = fderiv ℝ (partialD f i) x (axis k) from rfl, he]
  exact ContinuousMultilinearMap.unit_le_opNorm _ ((pi_norm_le_iff_of_nonneg zero_le_one).2
    (fun n => by
      refine Fin.lastCases ?_ (fun j => ?_) n
      · rw [Fin.snoc_last, norm_axis_eq_one]
      · rw [Fin.snoc_castSucc, norm_axis_eq_one]))

private def freeMetricValue : (Component → ℝ) →L[ℝ] ValueCoordinates :=
  (ContinuousLinearMap.pi fun i : Axis => ContinuousLinearMap.pi fun k : Axis =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Component => ℝ) (tt i k)).prod 0

private theorem densityValuePerturbation_free (c : Constants) (y : Amp) (x : Space3) :
    densityValuePerturbation (baseDensityValues c y 0 x) =
      c.kappa • freeMetricValue (fun k => position y k x) := by
  have hm : (baseDensityValues c y 0 x).metric =
      Matrix.of (fun i k => kr i k + c.kappa * position y (tt i k) x) := by
    change (Energy.data y).metric c (Energy.potentials 0) x = _
    rw [Energy.metric_data]
    simp [spatialMetric]
  ext i j
  · simp only [densityValuePerturbation, hm, Matrix.of_apply, Matrix.one_apply, freeMetricValue,
      Prod.smul_fst, Pi.smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, kr]
    ring
  · simp [densityValuePerturbation, baseDensityValues, densityValues, Energy.multipliers, freeMetricValue]
  · simp [densityValuePerturbation, baseDensityValues, densityValues, Energy.multipliers, freeMetricValue]

private theorem norm_partialD₃_le_iterated_three {f : Function3} (hf : ContDiff ℝ 3 f)
    (i j k : Axis) (x : Space3) :
    ‖partialD (partialD (partialD f i) j) k x‖ ≤ ‖iteratedFDeriv ℝ 3 f x‖ := by
  have he₁ : partialD (partialD (partialD f i) j) k x =
      iteratedFDeriv ℝ 2 (partialD f i) x (Fin.snoc (fun _ : Fin 1 => axis k) (axis j)) := by
    rw [iteratedFDeriv_two_apply]
    -- Evaluate the two directions through the continuous linear evaluation map.
    let E := ContinuousLinearMap.apply ℝ ℝ (axis j)
    have hh := partialD_smooth (m := 2) hf i
    change fderiv ℝ (E ∘ fderiv ℝ (partialD f i)) x (axis k) = _
    rw [fderiv_comp x E.differentiableAt ((hh.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero x),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
    simp [E, Fin.snoc]
  have he₂ : ∀ m : Fin 2 → Space3, iteratedFDeriv ℝ 2 (partialD f i) x m =
      iteratedFDeriv ℝ 3 f x (Fin.snoc m (axis i)) := by
    intro m
    let E := ContinuousLinearMap.apply ℝ ℝ (axis i)
    have hh : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by decide)
    change iteratedFDeriv ℝ 2 (E ∘ fderiv ℝ f) x m = _
    rw [E.iteratedFDeriv_comp_left hh.contDiffAt le_rfl, iteratedFDeriv_succ_apply_right,
      Fin.init_snoc, Fin.snoc_last]
    rfl
  rw [he₁, he₂]
  apply ContinuousMultilinearMap.unit_le_opNorm
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun n => ?_
  refine Fin.lastCases ?_ (fun l => ?_) n
  · rw [Fin.snoc_last, norm_axis_eq_one]
  · rw [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun n => ?_) l
    · rw [Fin.snoc_last, norm_axis_eq_one]
    · rw [Fin.snoc_castSucc, norm_axis_eq_one]

/-- The free value coordinates, scaled rates, and their first two Cartesian
derivatives have arbitrarily fast annular decay, uniformly over phase for
each fixed carrier and frequency. -/
theorem CarrierEntranceSlice.rapid_dilatedFree_second {c : Constants} {S Q B : ℝ} {u : CarrierData}
    {a : ℝ → Aux} (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u)
    {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t r : ℝ) (x : Space3), 0 < r → η ≤ ‖x‖ →
      let Z₀ := fun p => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • p))
      let D₀ := fun p => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • p))
      ContDiff ℝ 2 Z₀ ∧
      (∀ i, ContDiff ℝ 2 (fun p => (D₀ p).entry i)) ∧
      r ^ m * ‖Z₀ x‖ ≤ C ∧
      (∀ k : Axis, r ^ m * ‖fderiv ℝ Z₀ x (axis k)‖ ≤ C) ∧
      (∀ k l : Axis, r ^ m * ‖fderiv ℝ (fun y => fderiv ℝ Z₀ y (axis k)) x (axis l)‖ ≤ C) ∧
      (∀ i, r ^ m * ‖(D₀ x).entry i‖ ≤ C) ∧
      (∀ i k, r ^ m * ‖partialD (fun p => (D₀ p).entry i) k x‖ ≤ C) ∧
      (∀ i k l, r ^ m * ‖partialD (partialD (fun p => (D₀ p).entry i) k) l x‖ ≤ C) := by
  classical
  let q (t r : ℝ) (i : Component) : Function3 := fun p => alongCarrier Q t (u.q i) (r • p)
  let p (t r : ℝ) (i : Component) : Function3 := fun z => alongCarrier Q t (u.p i) (r • z)
  choose Aq hAq bq using fun (i : Component) (n : Fin 4) =>
    rapid_annular_iteratedFDeriv (hu.2 i).1 (u.regular i).1 Q hη m (n : ℕ) 0
  choose Ap hAp bp using fun (i : Component) (n : Fin 3) =>
    rapid_annular_iteratedFDeriv (hu.2 i).2 (u.regular i).2 Q hη m (n : ℕ) 1
  let K := (∑ i, ∑ n, Aq i n) + ∑ i, ∑ n, Ap i n
  have hK : 0 ≤ K := add_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun n _ => hAq i n)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun n _ => hAp i n)
  have bAq (i : Component) (n : Fin 4) : Aq i n ≤ K :=
    (Finset.single_le_sum (fun l _ => hAq i l) (Finset.mem_univ n)).trans
      ((Finset.single_le_sum (f := fun l => ∑ j, Aq l j)
        (fun l _ => Finset.sum_nonneg fun j _ => hAq l j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => hAp l j)))
  have bAp (i : Component) (n : Fin 3) : Ap i n ≤ K :=
    (Finset.single_le_sum (fun l _ => hAp i l) (Finset.mem_univ n)).trans
      ((Finset.single_le_sum (f := fun l => ∑ j, Ap l j)
        (fun l _ => Finset.sum_nonneg fun j _ => hAp l j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => hAq l j)))
  let L := 1 + |c.kappa| + |c.kappa⁻¹| + |c.kappa| * ‖freeMetricValue‖
  have hLast : 0 ≤ |c.kappa| * ‖freeMetricValue‖ := by positivity
  have hL₀ : 1 ≤ L := by dsimp [L]; linarith [abs_nonneg c.kappa, abs_nonneg c.kappa⁻¹]
  have hL₁ : |c.kappa| ≤ L := by dsimp [L]; linarith [abs_nonneg c.kappa⁻¹]
  have hL₂ : |c.kappa⁻¹| ≤ L := by dsimp [L]; linarith [abs_nonneg c.kappa]
  have hL₃ : |c.kappa| * ‖freeMetricValue‖ ≤ L := by dsimp [L]; linarith [abs_nonneg c.kappa, abs_nonneg c.kappa⁻¹]
  have hL : 0 ≤ L := zero_le_one.trans hL₀
  refine ⟨L * K, by positivity, fun t r x hr hx => ?_⟩
  dsimp only
  let Z₀ := fun z => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • z))
  let D₀ := fun z => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • z))
  let v : Space3 → Component → ℝ := fun z i => q t r i z
  let P (i : Component) : Function3 := fun z => r * p t r i z
  have hq (i : Component) : ContDiff ℝ 3 (q t r i) := by
    obtain ⟨g,hg⟩ := (hu.2 i).1.trace (u.regular i).1 Q t
    change ContDiff ℝ 3 (fun z => alongCarrier Q t (u.q i) (r • z))
    rw [← hg]
    exact (g.smooth'.of_le (by simp)).comp
      (show ContDiff ℝ 3 (fun z : Space3 => r • z) from contDiff_id.const_smul r)
  have hp (i : Component) : ContDiff ℝ 2 (p t r i) := by
    obtain ⟨g,hg⟩ := (hu.2 i).2.trace (u.regular i).2 Q t
    change ContDiff ℝ 2 (fun z => alongCarrier Q t (u.p i) (r • z))
    rw [← hg]
    exact (g.smooth'.of_le (by simp)).comp
      (show ContDiff ℝ 2 (fun z : Space3 => r • z) from contDiff_id.const_smul r)
  have qB (i : Component) : r ^ m * ‖q t r i x‖ ≤ K := by
    have h := (bq i 0 t r x hr hx).trans (bAq i 0)
    simpa only [Fin.val_zero, add_zero, norm_iteratedFDeriv_zero] using h
  have qD (i : Component) (k : Axis) : r ^ m * ‖partialD (q t r i) k x‖ ≤ K := by
    refine (mul_le_mul_of_nonneg_left (norm_partialD_le_iterated_one _ _ _) (pow_nonneg hr.le _)).trans ?_
    exact (bq i 1 t r x hr hx).trans (bAq i 1)
  have qDD (i : Component) (k l : Axis) :
      r ^ m * ‖partialD (partialD (q t r i) k) l x‖ ≤ K := by
    refine (mul_le_mul_of_nonneg_left (norm_partialD₂_le_iterated_two _ ((hq i).of_le (by decide)) _ _ _) (pow_nonneg hr.le _)).trans ?_
    exact (bq i 2 t r x hr hx).trans (bAq i 2)
  have qDDD (i : Component) (k l n : Axis) :
      r ^ m * ‖partialD (partialD (partialD (q t r i) k) l) n x‖ ≤ K := by
    refine (mul_le_mul_of_nonneg_left (norm_partialD₃_le_iterated_three (hq i) _ _ _ _) (pow_nonneg hr.le _)).trans ?_
    exact (bq i 3 t r x hr hx).trans (bAq i 3)
  have pB (i : Component) : r ^ m * ‖P i x‖ ≤ K := by
    simpa only [P, norm_mul, Real.norm_of_nonneg hr.le, ← mul_assoc, ← pow_succ, Fin.val_zero,
      norm_iteratedFDeriv_zero] using (bp i 0 t r x hr hx).trans (bAp i 0)
  have pD (i : Component) (k : Axis) : r ^ m * ‖partialD (P i) k x‖ ≤ K := by
    simp only [P, partialD_scale, norm_mul, Real.norm_of_nonneg hr.le, ← mul_assoc, ← pow_succ]
    exact (mul_le_mul_of_nonneg_left (norm_partialD_le_iterated_one _ _ _) (pow_nonneg hr.le _)).trans
      ((bp i 1 t r x hr hx).trans (bAp i 1))
  have pDD (i : Component) (k l : Axis) :
      r ^ m * ‖partialD (partialD (P i) k) l x‖ ≤ K := by
    simp only [P, partialD_scale, norm_mul, Real.norm_of_nonneg hr.le, ← mul_assoc, ← pow_succ]
    exact (mul_le_mul_of_nonneg_left (norm_partialD₂_le_iterated_two _ (hp i) _ _ _)
      (pow_nonneg hr.le _)).trans ((bp i 2 t r x hr hx).trans (bAp i 2))
  have lift_norm {z : Component → ℝ} (hz : ∀ i, r ^ m * ‖z i‖ ≤ K) :
      r ^ m * ‖c.kappa • freeMetricValue z‖ ≤ L * K := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (freeMetricValue.le_opNorm z)
      (abs_nonneg _)) (pow_nonneg hr.le _)).trans ?_
    have hz' : r ^ m * ‖z‖ ≤ K := by
      rw [← Real.norm_of_nonneg (pow_nonneg hr.le m), ← norm_smul]
      refine (pi_norm_le_iff_of_nonneg hK).mpr fun i => ?_
      simpa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le m)] using hz i
    calc
      _ = (|c.kappa| * ‖freeMetricValue‖) * (r ^ m * ‖z‖) := by ring
      _ ≤ L * K := mul_le_mul hL₃ hz' (by positivity) hL
  have hZeq : Z₀ = fun z => c.kappa • freeMetricValue (v z) := by
    funext z
    dsimp only [Z₀]
    rw [densityValuePerturbation_free]
    congr 2
    funext i
    exact congrFun (E.data t i).1 (r • z)
  have hv : ContDiff ℝ 2 v := contDiff_pi.mpr fun i => (hq i).of_le (by decide)
  have hZ : ContDiff ℝ 2 Z₀ := by
    rw [hZeq]
    exact (freeMetricValue.contDiff.comp hv).const_smul c.kappa
  have hZx : r ^ m * ‖Z₀ x‖ ≤ L * K := by
    rw [congrFun hZeq x]
    exact lift_norm qB
  have hCLM (w : Space3 → Component → ℝ) (y : Space3) (hw : DifferentiableAt ℝ w y) (k : Axis) :
      fderiv ℝ (fun z => c.kappa • freeMetricValue (w z)) y (axis k) =
        c.kappa • freeMetricValue (fderiv ℝ w y (axis k)) := by
    rw [show (fun z => c.kappa • freeMetricValue (w z)) =
      c.kappa • (freeMetricValue ∘ w) from rfl,
      fderiv_const_smul (freeMetricValue.differentiableAt.comp y hw), smul_apply,
      fderiv_comp y freeMetricValue.differentiableAt hw, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply]
  have hZdEq (k : Axis) : (fun y => fderiv ℝ Z₀ y (axis k)) =
      fun y => c.kappa • freeMetricValue (fun i => partialD (q t r i) k y) := by
    funext y
    rw [hZeq, hCLM _ _ ((hv.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero y),
      show fderiv ℝ v y (axis k) = _ from ?_]
    rw [fderiv_pi (fun i => ((hq i).of_le (by decide : (1 : WithTop ℕ∞) ≤ 3)).differentiable one_ne_zero y)]
    rfl
  have hZd (k : Axis) : r ^ m * ‖fderiv ℝ Z₀ x (axis k)‖ ≤ L * K := by
    rw [congrFun (hZdEq k) x]
    exact lift_norm (fun i => qD i k)
  have hZd₂ (k l : Axis) : r ^ m * ‖fderiv ℝ (fun y => fderiv ℝ Z₀ y (axis k)) x (axis l)‖ ≤ L * K := by
    have hw (i : Component) : DifferentiableAt ℝ (partialD (q t r i) k) x :=
      (partialD_smooth (m := 1) ((hq i).of_le (by decide)) k).differentiable one_ne_zero x
    rw [hZdEq, hCLM _ _ (differentiableAt_pi.mpr hw), fderiv_pi hw]
    exact lift_norm (fun i => qDD i k l)
  have hQ₁ (i k : Axis) : (fun z => (baseDensityValues c (E.amplitude t) 0 z).metric i k) =
      fun z => kr i k + c.kappa * position (E.amplitude t) (tt i k) z := by
    funext z
    change (Energy.data (E.amplitude t)).metric c (Energy.potentials 0) z i k = _
    rw [Energy.metric_data]
    simp [spatialMetric]
  have hdq (k : Component) (i : Axis) (z : Space3) :
      r * partialD (position (E.amplitude t) k) i (r • z) = partialD (q t r k) i z := by
    rw [show q t r k = fun z => position (E.amplitude t) k (r • z) from
      (congrArg (fun f : Function3 => fun z => f (r • z)) (E.data t k).1).symm,
      partialD_spatialDilate ((Energy.position_smooth (E.slice t).smooth k).of_le (by simp))]
    rfl
  have e₁ (i j k : Axis) : (fun z => (D₀ z).entry (.inl (i,j,k))) =
      fun z => c.kappa * partialD (q t r (tt j k)) i z := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * partialD (fun y => (baseDensityValues c (E.amplitude t) 0 y).metric j k) i (r • z) = _
    rw [hQ₁, ← hdq, show partialD (fun y => kr j k + c.kappa * position (E.amplitude t) (tt j k) y) i =
      partialD (fun y => c.kappa * position (E.amplitude t) (tt j k) y) i from
        funext fun y => by simp only [partialD, fderiv_const_add],
      partialD_scale]
    ring
  have e₂ (i k : Axis) : (fun z => (D₀ z).entry (.inr (.inl (i,k)))) =
      fun z => c.kappa⁻¹ * P (tt i k) z := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * (Energy.data (E.amplitude t)).momentum c (Energy.potentials 0) (r • z) i k = _
    rw [Energy.momentum_data]
    simp only [spatialMomentum, Matrix.of_apply, P, p, (E.data t (tt i k)).2,
      show (0 : Aux).1.2 = 0 from rfl, Pi.zero_apply, partialD_zero,
      Finset.sum_const_zero, add_zero, mul_zero, sub_zero]
    ring
  have e₃ : (fun z => (D₀ z).entry (.inr (.inr (.inl ())))) = P sc := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * velocity (E.amplitude t) sc (r • z) = _
    rw [(E.data t sc).2]
  have e₄ (i : Axis) : (fun z => (D₀ z).entry (.inr (.inr (.inr (.inl i))))) =
      partialD (q t r sc) i := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    exact hdq sc i z
  have e₅ (i : Axis) : (fun z => (D₀ z).entry (.inr (.inr (.inr (.inr (.inl i)))))) = 0 := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * partialD 0 i (r • z) = 0
    rw [partialD_zero, Pi.zero_apply, mul_zero]
  have e₆ (i k : Axis) : (fun z => (D₀ z).entry (.inr (.inr (.inr (.inr (.inr (i,k))))))) = 0 := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * partialD 0 i (r • z) = 0
    rw [partialD_zero, Pi.zero_apply, mul_zero]
  have const_bound (w s : ℝ) (hw : |w| ≤ L) (hs : r ^ m * ‖s‖ ≤ K) :
      r ^ m * ‖w * s‖ ≤ L * K := by
    rw [norm_mul, Real.norm_eq_abs w, mul_left_comm]
    exact mul_le_mul hw hs (by positivity) (hL)
  have weak_bound (w : ℝ) (hw : r ^ m * ‖w‖ ≤ K) : r ^ m * ‖w‖ ≤ L * K :=
    hw.trans (le_mul_of_one_le_left hK hL₀)
  refine ⟨hZ, ?_, hZx, hZd, hZd₂, ?_, ?_, ?_⟩
  · rintro (⟨i,j,k⟩ | ⟨i,k⟩ | ⟨⟩ | i | i | ⟨i,k⟩)
    · rw [e₁]
      exact contDiff_const.mul (partialD_smooth (m := 2) (hq _) i)
    · rw [e₂]
      exact contDiff_const.mul (contDiff_const.mul (hp _))
    · rw [e₃]
      exact contDiff_const.mul (hp _)
    · rw [e₄]
      exact partialD_smooth (m := 2) (hq _) i
    · rw [e₅]
      exact contDiff_const
    · rw [e₆]
      exact contDiff_const
  · rintro (⟨i,j,k⟩ | ⟨i,k⟩ | ⟨⟩ | i | i | ⟨i,k⟩)
    · rw [congrFun (e₁ i j k) x]
      exact const_bound _ _ hL₁ (qD _ _)
    · rw [congrFun (e₂ i k) x]
      exact const_bound _ _ hL₂ (pB _)
    · rw [congrFun e₃ x]
      exact weak_bound _ (pB _)
    · rw [congrFun (e₄ i) x]
      exact weak_bound _ (qD _ _)
    · rw [congrFun (e₅ i) x, Pi.zero_apply, norm_zero, mul_zero]
      positivity
    · rw [congrFun (e₆ i k) x, Pi.zero_apply, norm_zero, mul_zero]
      positivity
  · rintro (⟨i,j,k⟩ | ⟨i,k⟩ | ⟨⟩ | i | i | ⟨i,k⟩) l
    · rw [e₁, partialD_scale]
      exact const_bound _ _ hL₁ (qDD _ _ _)
    · rw [e₂, partialD_scale]
      exact const_bound _ _ hL₂ (pD _ _)
    · rw [e₃]
      exact weak_bound _ (pD _ _)
    · rw [e₄]
      exact weak_bound _ (qDD _ _ _)
    · rw [e₅, partialD_zero, Pi.zero_apply, norm_zero, mul_zero]
      positivity
    · rw [e₆, partialD_zero, Pi.zero_apply, norm_zero, mul_zero]
      positivity

  · rintro (⟨i,j,k⟩ | ⟨i,k⟩ | ⟨⟩ | i | i | ⟨i,k⟩) l n
    · rw [e₁, partialD_scale, partialD_scale]
      exact const_bound _ _ hL₁ (qDDD _ _ _ _)
    · rw [e₂, partialD_scale, partialD_scale]
      exact const_bound _ _ hL₂ (pDD _ _ _)
    · rw [e₃]
      exact weak_bound _ (pDD _ _ _)
    · rw [e₄]
      exact weak_bound _ (qDDD _ _ _ _)
    · rw [e₅, partialD_zero, partialD_zero, Pi.zero_apply, norm_zero, mul_zero]
      positivity
    · rw [e₆, partialD_zero, partialD_zero, Pi.zero_apply, norm_zero, mul_zero]
      positivity

/-- The free value coordinates, scaled rates, and their first Cartesian
derivatives have arbitrarily fast annular decay, uniformly over phase for
each fixed carrier and frequency. -/
theorem CarrierEntranceSlice.rapid_dilatedFree {c : Constants} {S Q B : ℝ} {u : CarrierData}
    {a : ℝ → Aux} (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u)
    {η : ℝ} (hη : 0 < η) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t r : ℝ) (x : Space3), 0 < r → η ≤ ‖x‖ →
      let Z₀ := fun p => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • p))
      let D₀ := fun p => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • p))
      DifferentiableAt ℝ Z₀ x ∧
      (∀ i, DifferentiableAt ℝ (fun p => (D₀ p).entry i) x) ∧
      r ^ m * ‖Z₀ x‖ ≤ C ∧
      (∀ k : Axis, r ^ m * ‖fderiv ℝ Z₀ x (axis k)‖ ≤ C) ∧
      (∀ i, r ^ m * ‖(D₀ x).entry i‖ ≤ C) ∧
      (∀ i k, r ^ m * ‖partialD (fun p => (D₀ p).entry i) k x‖ ≤ C) := by
  obtain ⟨C,hC,h⟩ := E.rapid_dilatedFree_second hu hη m
  refine ⟨C,hC,fun t r x hr hx => ?_⟩
  obtain ⟨hZ,hD,hv,hv₁,_,hd,hd₁,_⟩ := h t r x hr hx
  exact ⟨(hZ.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero x,
    fun i => ((hD i).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero x,
    hv,hv₁,hd,hd₁⟩

/-- On every fixed shell of positive inner radius, the actual dilated
vacuum operator has a quadratic gradient cost and its coefficient on the
auxiliary Hessian is proportional to the auxiliary values plus a rapid
error. The smallness radius and load constant depend only on the physical
coefficients. The rapid error constant is fixed at the given carrier. -/
theorem CarrierEntranceSlice.annularLoad_bound (c : Constants) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {S Q B : ℝ} {u : CarrierData} {a : ℝ → Aux}
      (_E : CarrierEntranceSlice c Q u a) (_hu : CarrierInput S Q B u)
      {η : ℝ}, 0 < η → ∀ m : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (t r : ℝ) (x : Space3), 0 < r → η ≤ ‖x‖ →
      let b := dilatedAux (a t) r
      let F := A / r ^ m
      ∀ {V G H : ℝ}, 0 ≤ V → 0 ≤ G → 0 ≤ H → V + F < δ →
      (∀ j, ‖auxiliarySlot b j x‖ ≤ V) →
      (∀ j k, ‖partialD (auxiliarySlot b j) k x‖ ≤ G) →
      (∀ j k l, ‖partialD (partialD (auxiliarySlot b j) l) k x‖ ≤ H) →
      ∀ j, ‖divergence (fun i p => physicalVacuumFlux c b p i j) x‖ ≤
        C * ((G + F) ^ 2 + (V + F) * (H + F)) := by
  obtain ⟨δ,C,hδ,hC,hLoad⟩ := CarrierEntranceSlice.dilatedLoad_bound c
  refine ⟨δ,C,hδ,hC, fun E hu η hη m => ?_⟩
  obtain ⟨A,hA,hfree⟩ := E.rapid_dilatedFree hu hη m
  refine ⟨A,hA,fun t r x hr hx => ?_⟩
  dsimp only
  intro V G H hV hG hH hsmall hv hg hh j
  obtain ⟨hZ,hD,hZv,hZg,hDv,hDg⟩ := hfree t r x hr hx
  have bound (a : ℝ) (ha : r ^ m * a ≤ A) : a ≤ A / r ^ m :=
    (le_div_iff₀ (pow_pos hr m)).mpr (by simpa only [mul_comm a] using ha)
  exact hLoad E hu t r x hV hG hH (by positivity) hsmall hZ hD hv hg hh
    (bound _ hZv) (fun k => bound _ (hZg k)) (fun i => bound _ (hDv i))
    (fun i k => bound _ (hDg i k)) j

end QG.Scalar.Geometry.AuxiliaryPrice
