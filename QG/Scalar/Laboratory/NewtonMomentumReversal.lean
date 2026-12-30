import QG.Scalar.Laboratory.NewtonTimeParity
import QG.Scalar.Fields.Returns.Laws.ScalarParity
import QG.Canonical.RecoverMetric

/-! Momentum reversal of the stationary unit-end action and its signed flow. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson QG.Geometry QG.Scalar.Geometry QG.Canonical.BH.RegularFlow
open QG.Canonical
open QG.Canonical.Energy

private theorem mate_smul_real (a : ℝ) (y : Amp) :
    realMate (a • y) = a • realMate y := by
  funext k i
  simp [realMate, Complex.real_smul]

private theorem mate_sub (y z : Amp) : realMate (y - z) = realMate y - realMate z := by
  funext k i
  simp [realMate]

private theorem mate_xWeight (m : ℕ) (y : Amp) :
    realMate (xWeight m y) = xWeight m (realMate y) := by
  funext k i
  simp [xWeight, weightedAmp, realMate, ScalarModel.bracket, Complex.real_smul]

private theorem x_mate {m : ℕ} {y : Amp} (h : X m y) : X m (realMate y) := by
  rw [X, ← mate_xWeight]
  exact mate_valid h

private theorem normAmp_mate (y : Amp) : normAmp (realMate y) = normAmp y := by
  simp [normAmp, mate_pair]

private theorem xNorm_mate (m : ℕ) (y : Amp) : xNorm m (realMate y) = xNorm m y := by
  rw [xNorm, ← mate_xWeight, normAmp_mate]
  rfl

private theorem inBall_mate {r : ℝ} {y : Amp} (h : inBall r y) : inBall r (realMate y) :=
  ⟨x_mate h.1, by simpa only [xNorm_mate] using h.2⟩

private theorem smooth_mate {y : Amp} (h : SmoothEnergy y) : SmoothEnergy (realMate y) :=
  fun m => x_mate (h m)

private theorem position_mate (y : Amp) (i : Component) :
    position (realMate y) i = position y i := by
  unfold position
  rw [mate_involutive]
  simp_rw [add_comm (realMate y _ _)]

private theorem velocity_mate (y : Amp) (i : Component) :
    velocity (realMate y) i = -velocity y i := by
  unfold velocity
  rw [mate_involutive]
  have h (f : Space3 → ℂ) : inverseReal (-f) = -inverseReal f := by
    funext k
    simp only [inverseReal, Pi.neg_apply, mul_neg, integral_neg, Complex.neg_re]
  rw [← h]
  congr 1
  funext k
  simp only [Pi.neg_apply, ← mul_neg, ← neg_div, neg_sub]

private def reverseAux (a : Aux) : Aux := ((a.1.1, -a.1.2), a.2.1, -a.2.2)

private theorem reverseAux_involutive (a : Aux) : reverseAux (reverseAux a) = a := by
  simp [reverseAux]

private theorem reverseAux_add_smul (a v : Aux) (s : ℝ) :
    reverseAux (a + s • v) = reverseAux a + s • reverseAux v := by
  simp [reverseAux, smul_neg, add_comm]

private theorem spatialMetric_mate (c : Constants) (y : Amp) (a : Aux) :
    spatialMetric c (realMate y) (reverseAux a) = spatialMetric c y a := by
  funext x
  unfold ScalarModel.spatialMetric
  simp only [reverseAux, position_mate]

private theorem spatialMomentum_mate (c : Constants) (y : Amp) (a : Aux) :
    spatialMomentum c (realMate y) (reverseAux a) = -spatialMomentum c y a := by
  funext x
  ext i j
  simp only [spatialMomentum, reverseAux, velocity_mate, Pi.neg_apply, partialD_neg,
    Matrix.of_apply, Matrix.neg_apply, Finset.sum_neg_distrib, neg_div, mul_neg]
  ring

variable (c : Constants) (y : Amp) (a : Aux)

private theorem metric_mate :
    (data (realMate y)).metric c (potentials (reverseAux a)) =
      (data y).metric c (potentials a) := by
  rw [metric_data, metric_data, spatialMetric_mate]

private theorem momentum_mate :
    (data (realMate y)).momentum c (potentials (reverseAux a)) =
      -(data y).momentum c (potentials a) := by
  rw [momentum_data, momentum_data, spatialMomentum_mate]

private theorem bulk_mate : bulk c (data (realMate y)) (potentials (reverseAux a)) =
    bulk c (data y) (potentials a) := by
  funext x
  have hphi : (data (realMate y)).phi = (data y).phi := position_mate y sc
  have hpi : (data (realMate y)).pi = -(data y).pi := velocity_mate y sc
  simp only [bulk, Fields.kinetic, metric_mate, momentum_mate, hphi, hpi, Pi.neg_apply,
    Matrix.mul_neg, Matrix.neg_mul,
    Parity.dot3_neg_left, Parity.dot3_neg_right, neg_neg, neg_sq]

private theorem lapse_mate :
    lapse c (data (realMate y)) (potentials (reverseAux a)) (multipliers (reverseAux a)).u =
      lapse c (data y) (potentials a) (multipliers a).u := by
  funext x
  simp only [lapse, bulk_mate, metric_mate]
  rfl

private theorem shift_mate (i : Axis) :
    Energy.shift c (data (realMate y)) (potentials (reverseAux a)) i
      ((Energy.multipliers (reverseAux a)).Y i) =
      Energy.shift c (data y) (potentials a) i ((Energy.multipliers a).Y i) := by
  have hv (h P : Metric3) (k : Axis) : momentumVector h (-P) i k = -momentumVector h P i k := by
    funext x
    simp only [momentumVector, Pi.neg_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  funext x
  have hphi : (data (realMate y)).phi = (data y).phi := position_mate y sc
  have hpi : (data (realMate y)).pi = -(data y).pi := velocity_mate y sc
  have hV : (Energy.multipliers (reverseAux a)).Y i = -((Energy.multipliers a).Y i) := rfl
  simp only [Energy.shift, metric_mate, momentum_mate, hv, hV, hphi, hpi, Pi.neg_apply,
    Matrix.neg_apply, partialD_neg, neg_mul_neg]
  simp only [neg_mul, Finset.sum_neg_distrib, ← neg_add, mul_neg, neg_neg]

private theorem source_zero : Energy.source c y 0 a = 0 :=
  funext fun x => source_off c y 0 a x rfl

private theorem action_mate : Energy.action c (realMate y) 0 (reverseAux a) = Energy.action c y 0 a := by
  simp only [Energy.action, functional, bulk_mate, lapse_mate, shift_mate, source_zero]

private theorem finite_mate : finite c (realMate y) 0 (reverseAux a) ↔ finite c y 0 a := by
  simp only [finite, bulk_mate, lapse_mate, shift_mate, source_zero]

private theorem assemble_det_neg_shift (h : Mat3) (N : ℝ) (V : Axis → ℝ) :
    (assemble h N (-V)).det = (assemble h N V).det := by
  let s : Index → ℝ := Fin.cases (-1) (fun _ => 1)
  let D := Matrix.diagonal s
  have hd : D.det = -1 := by simp [D, s, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hconj : assemble h N (-V) = D * assemble h N V * D := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [D, s, Matrix.diagonal_mul, Matrix.mul_diagonal, ScalarModel.assemble, Finset.sum_neg_distrib]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, hd]
  ring

private theorem auxFields_reverse {a : Aux} {f : Function3} (hf : f ∈ auxFields (reverseAux a)) :
    f ∈ auxFields a ∨ -f ∈ auxFields a := by
  simp only [auxFields, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_ofFn, reverseAux, Pi.neg_apply] at hf ⊢
  rcases hf with ((h | h) | ⟨i, h⟩) | ⟨i, h⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inr (Or.inl (Or.inr ⟨i, by rw [← h, neg_neg]⟩))
  · exact Or.inr (Or.inr ⟨i, by rw [← h, neg_neg]⟩)

private theorem variation_reverse {a : Aux} (ha : variation a) : variation (reverseAux a) := by
  intro f hf
  rcases auxFields_reverse hf with hm | hm
  · exact ha f hm
  · obtain ⟨hs, hd⟩ := ha (-f) hm
    refine ⟨by simpa only [neg_neg] using hs.neg, fun n => ?_⟩
    have hdiff : ContDiff ℝ n (-(-f)) := (hd n).neg
    simpa only [neg_neg] using hdiff

private theorem stationary_mate {c : Constants} {y : Amp} {a : Aux}
    (h : Energy.Stationary c y 0 a) : Energy.Stationary c (realMate y) 0 (reverseAux a) := by
  refine ⟨?_, ?_, ?_, (finite_mate c y a).mpr h.defined, ?_, ?_⟩
  · intro f hf
    rcases auxFields_reverse hf with hm | hm
    · exact h.regular f hm
    · obtain ⟨hs, hd, hi⟩ := h.regular (-f) hm
      have hd' : Tendsto (-(-f)) (Bornology.cobounded _) (𝓝 (-0)) := hd.neg
      refine ⟨fun n => ?_, by simpa only [neg_neg, neg_zero] using hd', fun i => ?_⟩
      · have hs' : ContDiff ℝ n (-(-f)) := (hs n).neg
        simpa only [neg_neg] using hs'
      · simpa only [partialD_neg, neg_neg] using (hi i).neg
  · intro f hf
    rcases auxFields_reverse hf with hm | hm
    · exact h.dirichlet f hm
    · simpa only [neg_neg] using (h.dirichlet (-f) hm).neg
  · intro x
    obtain ⟨hh, hN, _, hdet⟩ := h.margins x
    simp only [Pi.zero_apply, add_zero, liftMetric, spatialBlock_assemble] at hdet ⊢
    rw [spatialMetric_mate]
    exact ⟨hh, hN, hh, (assemble_det_neg_shift _ _ _).trans_lt hdet⟩
  · intro v hv
    have he (t : ℝ) : Energy.action c (realMate y) 0 (reverseAux a + t • v) =
        Energy.action c y 0 (a + t • reverseAux v) := by
      rw [← action_mate c y (a + t • reverseAux v), reverseAux_add_smul, reverseAux_involutive]
    simpa only [he] using h.critical (reverseAux v) (variation_reverse hv)
  · intro v w hv hw
    have he (t : ℝ × ℝ) : reverseAux (a + t.1 • reverseAux v + t.2 • reverseAux w) =
        reverseAux a + t.1 • v + t.2 • w := by
      simp only [reverseAux_add_smul, reverseAux_involutive]
    obtain ⟨hf, hc⟩ := h.planes (reverseAux v) (reverseAux w)
      (variation_reverse hv) (variation_reverse hw)
    refine ⟨hf.mono fun t ht => ?_, ?_⟩
    · change finite c (realMate y) 0 (reverseAux a + t.1 • v + t.2 • w)
      rw [← he t, finite_mate]
      exact ht
    · have hm (t : ℝ × ℝ) : Energy.action c (realMate y) 0
          (reverseAux a + t.1 • v + t.2 • w) =
          Energy.action c y 0 (a + t.1 • reverseAux v + t.2 • reverseAux w) := by
        rw [← he t, action_mate]
      simpa only [Function.comp_def, hm] using hc

private theorem derivative_reverse (a : Aux) (p : SmallBranch.AuxCoordinate) :
    SmallBranch.derivative (reverseAux a) p = SmallBranch.derivative a p ∨
      SmallBranch.derivative (reverseAux a) p = -SmallBranch.derivative a p := by
  rcases p with ⟨i, v⟩
  fin_cases i <;> simp [SmallBranch.derivative, auxFields, reverseAux, spatialDerivative_neg]

private theorem smallAux_reverse {r : ℝ} {a : Aux} (h : SmallBranch.smallAux r a) :
    SmallBranch.smallAux r (reverseAux a) := by
  have hm (p : SmallBranch.AuxCoordinate) : MemLp (SmallBranch.derivative (reverseAux a) p) 2 volume := by
    rcases derivative_reverse a p with hp | hp
    · rw [hp]
      exact h.1 p
    · rw [hp]
      exact (h.1 p).neg
  refine ⟨hm, ?_⟩
  have he : SmallBranch.auxNorm (reverseAux a) = SmallBranch.auxNorm a := by
    unfold SmallBranch.auxNorm
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [SmallBranch.auxCoordinates, dite_eq_left (hm p), dite_eq_left (h.1 p)]
    rcases derivative_reverse a p with hp | hp
    · congr 1
      exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq hp)
    · have heq : (hm p).toLp _ = -(h.1 p).toLp _ := by
        rw [← MemLp.toLp_neg]
        exact MemLp.toLp_congr _ _ (EventuallyEq.of_eq hp)
      rw [heq, norm_neg]
  rw [he]
  exact h.2

section Flow

variable {c : Constants} {C : Chart c} (e : QG.Canonical.Evolution C)

private theorem energy_mate {y : Amp} (hy : inBall e.radius y) (hs : SmoothEnergy y) :
    e.E (realMate y) = e.E y := by
  have hr := e.constrained (realMate y) (inBall_mate hy) (smooth_mate hs)
  have h := e.constrained y hy hs
  have hlift := e.stationaryBranch.unique _ (inBall_mate hy) (smooth_mate hs) _
    (stationary_mate h.1) (smallAux_reverse (e.stationaryBranch.chosen y hy hs))
  rw [hr.2.2.1, ← hlift, action_mate, h.2.2.1]

private theorem gradient_mate {y : Amp} (hy : inBall e.radius y) (hs : SmoothEnergy y) :
    e.grad (realMate y) =ᵐ[volume] realMate (e.grad y) := by
  have hgy := (e.analytic y hy).1
  have hgm := (e.analytic (realMate y) (inBall_mate hy)).1
  have hx : X 2 (e.grad (realMate y) - realMate (e.grad y)) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      x_add hgm (x_smul (-1 : ℝ) (x_mate hgy))
  suffices h : e.grad (realMate y) - realMate (e.grad y) =ᵐ[volume] 0 by
    exact h.mono fun k hk => sub_eq_zero.mp hk
  apply energyData_separates c hx
  intro z
  let w := energyData c z
  have hw : SmoothEnergy w := CarrierLabels.smoothLabels c z
  have hmw := smooth_mate hw
  have hnear : (fun t : ℝ => e.E (realMate y + t • w)) =ᶠ[𝓝 0]
      (fun t : ℝ => e.E (y + t • realMate w)) := by
    filter_upwards [energy_ray_ball hy (hmw 2)] with t ht
    have h := energy_mate e ht (fun m => x_add (hs m) (x_smul t (hmw m)))
    rw [mate_add_apply, mate_smul_real, mate_involutive] at h
    exact h
  have hder := ((e.slope _ hy _ (hmw 2)).1.congr_of_eventuallyEq hnear).unique
    (e.slope _ (inBall_mate hy) _ (hw 2)).1
  have hp := congrArg Complex.re (mate_pair (e.grad y) (realMate w))
  rw [mate_involutive, Complex.conj_re] at hp
  change (pairAmp (e.grad (realMate y) - realMate (e.grad y)) w).re = 0
  have hzero {u : Amp} (hu : X 2 u) : Amplitude u := by
    have he : xWeight 0 u = u := by
      funext k
      simp only [xWeight, weightedAmp, pow_zero, one_smul]
    have h := (lower_X (show 0 ≤ 2 by decide) hu).1
    rwa [X, he] at h
  rw [sub_eq_add_neg, pair_add_left (hzero hgm) (amplitude_neg (mate_valid (hzero hgy)))
    (hzero (hw 2)), ← neg_one_smul ℂ (realMate (e.grad y)), pair_smul_left]
  simp only [map_neg, map_one, neg_mul, one_mul, Complex.add_re, Complex.neg_re, hp]
  linarith only [hder]

private theorem mate_vectorField (y : Amp) :
    realMate (vectorField y) = -vectorField (realMate y) := by
  funext k i
  simp [realMate, vectorField, mul_assoc]

private theorem tendsto_neg_punctured :
    Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [neg_zero] using
      (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [mem_compl_iff, mem_singleton_iff, neg_eq_zero] using ht

private theorem l2Limit_neg_mate {l : Filter ℝ} {f : ℝ → Amp} {g : Amp}
    (h : L2Limit l f g) : L2Limit l (fun t => -realMate (f t)) (-realMate g) := by
  refine ⟨amplitude_neg (mate_valid h.1), h.2.1.mono fun t ht => amplitude_neg (mate_valid ht), ?_⟩
  have hn (y : Amp) : normAmp (-y) = normAmp y := by
    rw [normAmp, normAmp, ← neg_one_smul ℂ y, pair_smul_left, pair_smul_right]
    simp
  have he (t : ℝ) : -realMate (f t) - -realMate g = -realMate (f t - g) := by
    rw [mate_sub]
    abel
  simp only [he, hn, normAmp_mate]
  exact h.2.2

private theorem solves_mate {y : Amp} {f : ℝ → Amp} {T : ℝ}
    (h : solves e.radius e.grad y f T) :
    solves e.radius e.grad (realMate y) (fun t => realMate (f (-t))) T := by
  refine ⟨by simpa only [neg_zero] using realMate_congr h.1, ?_⟩
  intro t ht
  obtain ⟨hb, hs, hlim⟩ := h.2 (-t) ⟨neg_le_neg ht.2, by linarith only [ht.1]⟩
  refine ⟨inBall_mate hb, smooth_mate hs, fun m => ?_⟩
  obtain ⟨hg, hf, hl⟩ := hlim m
  have hneg := l2Limit_neg_mate (show L2Limit (𝓝[≠] (0 : ℝ))
      (fun u => xWeight m ((-u)⁻¹ • (f (-t + -u) - f (-t))))
      (xWeight m (vectorField (e.grad (f (-t))))) from
    ⟨hg, tendsto_neg_punctured.eventually hf, hl.comp tendsto_neg_punctured⟩)
  have hx (v : Amp) : xWeight m (-v) = -xWeight m v := by
    funext k
    simp [xWeight, weightedAmp]
  refine QG.Scalar.Fields.ScalarParity.l2Limit_congr hneg (Eventually.of_forall fun u => ?_) ?_
  · have he : -t + -u = -(t + u) := by ring
    change -realMate (xWeight m ((-u)⁻¹ • (f (-t + -u) - f (-t)))) =ᵐ[volume]
      xWeight m (u⁻¹ • (realMate (f (-(t + u))) - realMate (f (-t))))
    rw [he, mate_xWeight, mate_smul_real, mate_sub, inv_neg, neg_smul, hx, neg_neg]
  · have hg' := gradient_mate e hb hs
    rw [mate_xWeight, mate_vectorField, hx, neg_neg]
    filter_upwards [hg'] with k hk
    funext i
    simp [xWeight, weightedAmp, vectorField, hk]

end Flow

/-- The canonical small-data flow is reversed by reversing all momenta
and the elapsed time on its full admissible interval. -/
theorem newtonFlowMomentumReversal (B : QG.Canonical.Background x) : NewtonFlowMomentumReversal B := by
  intro y δ t hy hsize hδ ht
  have hs := solves_mate B (B.evolution y δ hy hsize hδ).1
  have hr := B.evolution (realMate y) δ (smooth_mate hy)
    (by simpa only [xNorm_mate] using hsize) hδ
  exact (hr.2.1 _ hs t ht).symm

end QG.Scalar.Laboratory
