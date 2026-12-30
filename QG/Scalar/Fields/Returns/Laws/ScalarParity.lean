import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Scalar.Geometry.Normalization.Vacuum
import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Geometry.Flow.Composition

/-! Scalar sign reflection of the actual first-order action and canonical histories. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Fields.ScalarParity

open ScalarModel Canonical
open scoped Classical

def reflect (y : Amp) : Amp := fun k =>
  Sum.elim (fun ij => y k (.inl ij)) (fun _ => -y k sc)

@[simp] theorem reflect_tt (y : Amp) (k : Space3) (i j : Axis) :
    reflect y k (tt i j) = y k (tt i j) := rfl

@[simp] theorem reflect_sc (y : Amp) (k : Space3) :
    reflect y k sc = -y k sc := rfl

@[simp] theorem reflect_involutive (y : Amp) : reflect (reflect y) = y := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · rfl
  · change -(-y k sc) = y k sc
    exact neg_neg _

@[simp] theorem reflect_zero : reflect 0 = 0 := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · rfl
  · exact neg_zero

@[simp] theorem reflect_add (y z : Amp) : reflect (y + z) = reflect y + reflect z := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · rfl
  · change -(y k sc + z k sc) = -y k sc + -z k sc
    exact neg_add _ _

@[simp] theorem reflect_sub (y z : Amp) : reflect (y - z) = reflect y - reflect z := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · rfl
  · change -(y k sc - z k sc) = -y k sc - -z k sc
    ring

@[simp] theorem reflect_smul (a : ℝ) (y : Amp) : reflect (a • y) = a • reflect y := by
  funext k i
  rcases i with ⟨i, j⟩ | ⟨⟩
  · rfl
  · change -(a • y k sc) = a • (-y k sc)
    exact (smul_neg a (y k sc)).symm

theorem reflect_congr {y z : Amp} (h : y =ᵐ[volume] z) :
    reflect y =ᵐ[volume] reflect z := by
  filter_upwards [h] with k hk
  change y k = z k at hk
  simp only [reflect, hk]

theorem amplitude_reflect {y : Amp} (h : Amplitude y) : Amplitude (reflect y) := by
  refine ⟨fun a => ?_, ?_⟩
  · rcases a with ⟨i, j⟩ | ⟨⟩
    · exact h.1 (tt i j)
    · exact (h.1 sc).neg
  · filter_upwards [h.2] with k hk
    simpa only [Screen, reflect_tt] using hk

@[simp] theorem pairAmp_reflect (y z : Amp) :
    pairAmp (reflect y) (reflect z) = pairAmp y z := by
  apply integral_congr_ae
  filter_upwards with k
  apply Finset.sum_congr rfl
  intro a _
  rcases a with ⟨i, j⟩ | ⟨⟩
  · rfl
  · change conj (-y k sc) * (-z k sc) = conj (y k sc) * z k sc
    simp only [map_neg, neg_mul_neg]

@[simp] theorem normAmp_reflect (y : Amp) : normAmp (reflect y) = normAmp y := by
  simp only [normAmp, pairAmp_reflect]

theorem reflect_weightedAmp (y : Amp) (w : Space3 → ℝ) :
    reflect (weightedAmp y w) = weightedAmp (reflect y) w := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · rfl
  · change -(w k • y k sc) = w k • (-y k sc)
    exact (smul_neg (w k) (y k sc)).symm

@[simp] theorem reflect_xWeight (m : ℕ) (y : Amp) :
    reflect (xWeight m y) = xWeight m (reflect y) := reflect_weightedAmp _ _

@[simp] theorem reflect_toEnergy (c : Constants) (y : Amp) :
    reflect (toEnergy c y) = toEnergy c (reflect y) := reflect_weightedAmp _ _

@[simp] theorem reflect_toAmp (c : Constants) (y : Amp) :
    reflect (toAmp c y) = toAmp c (reflect y) := reflect_weightedAmp _ _

theorem x_reflect {m : ℕ} {y : Amp} (hy : X m y) : X m (reflect y) := by
  rw [X, ← reflect_xWeight]
  exact amplitude_reflect hy

@[simp] theorem xNorm_reflect (m : ℕ) (y : Amp) : xNorm m (reflect y) = xNorm m y := by
  rw [xNorm, ← reflect_xWeight, normAmp_reflect]
  rfl

theorem smooth_reflect {y : Amp} (hy : SmoothEnergy y) : SmoothEnergy (reflect y) :=
  fun m => x_reflect (hy m)

theorem inBall_reflect {r : ℝ} {y : Amp} (hy : inBall r y) : inBall r (reflect y) :=
  ⟨x_reflect hy.1, by simpa only [xNorm_reflect] using hy.2⟩

@[simp] theorem reflect_vectorField (y : Amp) :
    reflect (vectorField y) = vectorField (reflect y) := by
  funext k a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · rfl
  · exact (mul_neg _ _).symm

section Action

@[simp] theorem position_reflect_tt (y : Amp) (i j : Axis) :
    position (reflect y) (tt i j) = position y (tt i j) := rfl

@[simp] theorem velocity_reflect_tt (y : Amp) (i j : Axis) :
    velocity (reflect y) (tt i j) = velocity y (tt i j) := rfl

private theorem inverseReal_neg (f : Space3 → ℂ) : inverseReal (-f) = -inverseReal f := by
  funext x
  simp only [inverseReal, Pi.neg_apply, mul_neg, integral_neg, Complex.neg_re]

@[simp] theorem position_reflect_sc (y : Amp) :
    position (reflect y) sc = -position y sc := by
  unfold position
  rw [← inverseReal_neg]
  congr 1
  funext k
  simp only [reflect_sc, realMate, map_neg, ← neg_add, neg_div, Pi.neg_apply]

@[simp] theorem velocity_reflect_sc (y : Amp) :
    velocity (reflect y) sc = -velocity y sc := by
  unfold velocity
  rw [← inverseReal_neg]
  congr 1
  funext k
  simp only [reflect_sc, realMate, map_neg, Pi.neg_apply]
  rw [show -y k sc - -(conj (y (-k) sc)) = -(y k sc - conj (y (-k) sc)) by ring]
  rw [mul_neg, neg_div]

@[simp] theorem spatialMetric_reflect (c : Constants) (y : Amp) (a : Aux) :
    spatialMetric c (reflect y) a = spatialMetric c y a := rfl

@[simp] theorem liftMetric_reflect (c : Constants) (y : Amp) (a : Aux) :
    liftMetric c (reflect y) a = liftMetric c y a := rfl

open QG.Geometry

private theorem kinetic_reflect (c : Constants) (y : Amp) (p : Potentials) (x : Space3) :
    (Energy.data (reflect y)).kinetic c p x = (Energy.data y).kinetic c p x := by
  simp only [Fields.kinetic, Fields.metric, Fields.momentum, Energy.data,
    position_reflect_tt, velocity_reflect_tt, position_reflect_sc, velocity_reflect_sc,
    partialD_neg, Pi.neg_apply, neg_sq, mul_neg, neg_mul, neg_neg]

theorem bulk_reflect (c : Constants) (y : Amp) (p : Potentials) :
    Energy.bulk c (Energy.data (reflect y)) p = Energy.bulk c (Energy.data y) p := by
  funext x
  unfold Energy.bulk
  rw [kinetic_reflect]
  rfl

theorem lapse_reflect (c : Constants) (y : Amp) (p : Potentials) (n : Function3) :
    Energy.lapse c (Energy.data (reflect y)) p n = Energy.lapse c (Energy.data y) p n := by
  funext x
  unfold Energy.lapse
  rw [bulk_reflect]
  rfl

theorem shift_reflect (c : Constants) (y : Amp) (p : Potentials) (i : Axis) (v : Function3) :
    Energy.shift c (Energy.data (reflect y)) p i v = Energy.shift c (Energy.data y) p i v := by
  funext x
  have hm : (Energy.data (reflect y)).metric c p = (Energy.data y).metric c p := rfl
  have hp : (Energy.data (reflect y)).momentum c p = (Energy.data y).momentum c p := rfl
  unfold Energy.shift
  dsimp only
  rw [hm, hp]
  simp only [Energy.data, position_reflect_sc, velocity_reflect_sc, partialD_neg, Pi.neg_apply,
    neg_mul_neg]

theorem scalarHamiltonian_reflect (y : Amp) (g : Tensor) (x : Space3) :
    scalarHamiltonian (reflect y) g x = scalarHamiltonian y g x := by
  simp only [scalarHamiltonian, position_reflect_sc, velocity_reflect_sc, partialD_neg,
    Pi.neg_apply, neg_sq, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib]

theorem source_reflect (c : Constants) (y : Amp) (r : Space3 → Tensor) (a : Aux) :
    Energy.source c (reflect y) r a = Energy.source c y r a := by
  funext x
  simp only [Energy.source, liftMetric_reflect, scalarHamiltonian_reflect]

theorem action_reflect (c : Constants) (y : Amp) (r : Space3 → Tensor) (a : Aux) :
    Energy.action c (reflect y) r a = Energy.action c y r a := by
  simp only [Energy.action, Energy.functional, bulk_reflect, lapse_reflect, shift_reflect,
    source_reflect]

theorem finite_reflect (c : Constants) (y : Amp) (r : Space3 → Tensor) (a : Aux) :
    Energy.finite c (reflect y) r a ↔ Energy.finite c y r a := by
  simp only [Energy.finite, bulk_reflect, lapse_reflect, shift_reflect, source_reflect]

theorem stationary_reflect {c : Constants} {y : Amp} {r : Space3 → Tensor} {a : Aux}
    (h : Energy.Stationary c y r a) : Energy.Stationary c (reflect y) r a := by
  refine ⟨h.regular, h.dirichlet, h.margins, (finite_reflect c y r a).mpr h.defined, ?_, ?_⟩
  · intro v hv
    simpa only [action_reflect] using h.critical v hv
  · intro v w hv hw
    simpa only [finite_reflect, Function.comp_def, action_reflect] using h.planes v w hv hw

end Action

section Evolution

open QG.Scalar.Geometry QG.Boson
variable {c : Constants} {C : Chart c} (e : Canonical.Evolution C)

theorem lift_reflect {y : Amp} (hy : inBall e.radius y) (hs : SmoothEnergy y) :
    e.lift (reflect y) = e.lift y :=
  (e.stationaryBranch.unique _ (inBall_reflect hy) (smooth_reflect hs) _
    (stationary_reflect (e.constrained y hy hs).1) (e.stationaryBranch.chosen y hy hs)).symm

theorem energy_reflect {y : Amp} (hy : inBall e.radius y) (hs : SmoothEnergy y) :
    e.E (reflect y) = e.E y := by
  rw [(e.constrained (reflect y) (inBall_reflect hy) (smooth_reflect hs)).2.2.1,
    lift_reflect e hy hs, action_reflect, (e.constrained y hy hs).2.2.1]

theorem gradient_reflect {y : Amp} (hy : inBall e.radius y) (hs : SmoothEnergy y) :
    e.grad (reflect y) =ᵐ[volume] reflect (e.grad y) := by
  have hgy := (e.analytic y hy).1
  have hgr := (e.analytic (reflect y) (inBall_reflect hy)).1
  suffices h : e.grad (reflect y) - reflect (e.grad y) =ᵐ[volume] 0 by
    filter_upwards [h] with k hk
    exact sub_eq_zero.mp hk
  have hx : X 2 (e.grad (reflect y) - reflect (e.grad y)) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      x_add hgr (x_smul (-1 : ℝ) (x_reflect hgy))
  apply energyData_separates c hx
  intro z
  let w := energyData c z
  have hw : SmoothEnergy w := Canonical.CarrierLabels.smoothLabels c z
  have hrw := smooth_reflect hw
  have hnear : (fun t : ℝ => e.E (reflect y + t • w)) =ᶠ[𝓝 0]
      (fun t : ℝ => e.E (y + t • reflect w)) := by
    filter_upwards [energy_ray_ball hy (hrw 2)] with t ht
    have h := energy_reflect e ht (fun m => x_add (hs m) (x_smul t (hrw m)))
    simpa only [reflect_add, reflect_smul, reflect_involutive] using h
  have hder := ((e.slope _ hy _ (hrw 2)).1.congr_of_eventuallyEq hnear).unique
    (e.slope _ (inBall_reflect hy) _ (hw 2)).1
  have hpair : pairAmp (reflect (e.grad y)) w = pairAmp (e.grad y) (reflect w) := by
    simpa only [reflect_involutive] using pairAmp_reflect (e.grad y) (reflect w)
  have hzero {u : Amp} (hu : X 2 u) : Amplitude u := by
    have he : xWeight 0 u = u := by
      funext k
      simp only [xWeight, weightedAmp, pow_zero, one_smul]
    have hv := (lower_X (show 0 ≤ 2 by decide) hu).1
    rwa [X, he] at hv
  change (pairAmp (e.grad (reflect y) - reflect (e.grad y)) w).re = 0
  rw [sub_eq_add_neg, pair_add_left (hzero hgr) (amplitude_neg (amplitude_reflect (hzero hgy)))
    (hzero (hw 2)), ← neg_one_smul ℂ (reflect (e.grad y)), pair_smul_left]
  simp only [map_neg, map_one, neg_mul, one_mul, Complex.add_re, Complex.neg_re, hpair]
  nlinarith only [hder]

end Evolution

private theorem amplitude_congr {y z : Amp} (h : y =ᵐ[volume] z) :
    Amplitude y ↔ Amplitude z := by
  refine and_congr (forall_congr' fun a => memLp_congr_ae (h.fun_comp fun u => u a)) ?_
  exact eventually_congr (h.mono fun k hk => by rw [hk])

private theorem normAmp_congr {y z : Amp} (h : y =ᵐ[volume] z) :
    normAmp y = normAmp z := by
  rw [normAmp, normAmp, Boson.realFrame_pair_congr h h]

theorem l2Limit_reflect {ι : Type} {l : Filter ι} {f : ι → Amp} {g : Amp}
    (h : L2Limit l f g) : L2Limit l (fun t => reflect (f t)) (reflect g) := by
  refine ⟨amplitude_reflect h.1, h.2.1.mono fun t ht => amplitude_reflect ht, ?_⟩
  simpa only [← reflect_sub, normAmp_reflect] using h.2.2

theorem l2Limit_congr {ι : Type} {l : Filter ι} {f g : ι → Amp} {u v : Amp}
    (h : L2Limit l f u) (hfg : ∀ᶠ t in l, f t =ᵐ[volume] g t) (huv : u =ᵐ[volume] v) :
    L2Limit l g v := by
  refine ⟨(amplitude_congr huv).mp h.1, ?_, ?_⟩
  · filter_upwards [h.2.1, hfg] with t ha ht
    exact (amplitude_congr ht).mp ha
  · exact h.2.2.congr' (hfg.mono fun _ ht => normAmp_congr (ht.sub huv))

section Flow

variable {c : Constants} {C : Chart c} (e : Canonical.Evolution C)

theorem solves_reflect {y : Amp} {f : ℝ → Amp} {T : ℝ}
    (h : solves e.radius e.grad y f T) :
    solves e.radius e.grad (reflect y) (fun t => reflect (f t)) T := by
  refine ⟨reflect_congr h.1, ?_⟩
  intro t ht
  obtain ⟨hb, hs, hlim⟩ := h.2 t ht
  refine ⟨inBall_reflect hb, smooth_reflect hs, fun m => ?_⟩
  have hr := l2Limit_reflect (hlim m)
  simp only [reflect_xWeight, reflect_smul, reflect_sub, reflect_vectorField] at hr
  refine l2Limit_congr hr (Eventually.of_forall fun _ => EventuallyEq.rfl) ?_
  filter_upwards [gradient_reflect e hb hs] with k hk
  change e.grad (reflect (f t)) k = reflect (e.grad (f t)) k at hk
  unfold xWeight weightedAmp vectorField
  rw [show (fun a => -(Complex.I) * (‖k‖ : ℂ) * reflect (e.grad (f t)) k a) =
    (fun a => -(Complex.I) * (‖k‖ : ℂ) * e.grad (reflect (f t)) k a) by rw [hk]]

theorem flow_reflect {y : Amp} {δ t : ℝ} (hy : SmoothEnergy y)
    (hδ : δ ∈ Set.Ioc 0 e.small) (hsize : xNorm 6 y ≤ δ) (ht : |t| ≤ e.time / δ) :
    e.flow (reflect y) t =ᵐ[volume] reflect (e.flow y t) := by
  have hs := solves_reflect e (e.evolution y δ hy hsize hδ).1
  have hr := e.evolution (reflect y) δ (smooth_reflect hy)
    (by simpa only [xNorm_reflect] using hsize) hδ
  exact (hr.2.1 _ hs t ht).symm

end Flow

section History

open QG.Scalar.Geometry
variable {c : Constants} {C : Chart c} (e : Canonical.Evolution C)

private theorem reflect_energyData_scaled {z : Label} (hz : ScalarOnly (amplitude c.hbar z))
    (b : ℝ) : reflect (energyData c (b • z)) =ᵐ[volume] energyData c ((-b) • z) := by
  rw [energyData_smul, energyData_smul, reflect_smul]
  filter_upwards [hz] with k hk
  funext a
  rcases a with ⟨i, j⟩ | ⟨⟩
  · have h : energyData c z k (tt i j) = 0 := by
      change Real.sqrt (c.hbar * ‖k‖) • amplitude c.hbar z k (tt i j) = 0
      rw [hk i j, smul_zero]
    change b • energyData c z k (tt i j) = (-b) • energyData c z k (tt i j)
    rw [h, smul_zero, smul_zero]
  · change b • (-energyData c z k sc) = (-b) • energyData c z k sc
    rw [smul_neg, neg_smul]

private theorem regular_append_left {d a : History} (h : Canonical.Regular e (d ++ a)) :
    Canonical.Regular e d := by
  intro i
  have hi : (i : ℕ) < (d ++ a).length := by simp; omega
  have he : Canonical.restart e (d ++ a) i = Canonical.restart e d i := by
    simp only [Canonical.restart, List.take_append_of_le_length i.isLt.le,
      List.getElem?_append_left i.isLt]
  obtain ⟨hs, δ, hδ, hn, hsmall, ht⟩ := h ⟨i, hi⟩
  change |(d ++ a)[(i : ℕ)].2| * δ + 0 ≤ e.time at ht
  rw [List.getElem_append_left i.isLt] at ht
  rw [he] at hs hn
  exact ⟨hs, δ, hδ, hn, hsmall, ht⟩

private theorem scaled_append_singleton (b : ℝ) (d : History) (a : Label × ℝ) :
    scaled b (d ++ [a]) = scaled b d ++ [(b • a.1, a.2)] := by
  simp [scaled]

/-- Reversing the size of scalar kicks reflects the exit of the actual
signed history, provided its starts and waits qualify for canonical evolution. -/
theorem follow_scaled_reflect (d : History) (b : ℝ) (hd : scalarList c d)
    (hreg : Canonical.Regular e (scaled b d)) :
    Canonical.follow e (scaled (-b) d) =ᵐ[volume] reflect (Canonical.follow e (scaled b d)) := by
  induction d using List.reverseRecOn with
  | nil =>
    simpa only [scaled, List.map_nil, Canonical.follow, List.foldl_nil, reflect_zero]
      using (EventuallyEq.rfl : (0 : Amp) =ᵐ[volume] 0)
  | append_singleton d a ih =>
    rw [scaled_append_singleton] at hreg
    have hp := ih (fun u hu => hd u (List.mem_append_left _ hu)) (regular_append_left e hreg)
    have ha := reflect_energyData_scaled (hd a (List.mem_append_right _ (by simp))) b
    obtain ⟨hy, δ, hδ, hsize, ht⟩ := qualifiedAppendWait e hreg
    let y := Canonical.follow e (scaled b d) + energyData c (b • a.1)
    let z := Canonical.follow e (scaled (-b) d) + energyData c ((-b) • a.1)
    have he : reflect y =ᵐ[volume] z := by
      rw [show reflect y =
          reflect (Canonical.follow e (scaled b d)) + reflect (energyData c (b • a.1)) from
        reflect_add _ _]
      exact hp.symm.add ha
    rw [scaled_append_singleton, scaled_append_singleton, followAppendWait, followAppendWait]
    change e.flow z a.2 =ᵐ[volume] reflect (e.flow y a.2)
    exact (flowCongr e (smooth_reflect hy) hδ
      (by simpa only [xNorm_reflect] using hsize) he ht).symm.trans
      (flow_reflect e hy hδ hsize ht)

end History

end QG.Scalar.Fields.ScalarParity
