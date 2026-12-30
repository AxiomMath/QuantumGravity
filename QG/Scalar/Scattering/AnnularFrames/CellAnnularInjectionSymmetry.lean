import QG.Scalar.Scattering.AnnularFrames.CellAnnularInjection
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkAllSlots

/-! Charge, rest-rotation, sign and reversal equivariance of the annular injection. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame QG.Scalar.Binding
open BindingSourceRotation (spinMix wave_boost_rest)

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open private preserve_withDensity from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkAllSlots

variable {c : Constants} (x : Realized c)

private def Diagonal (T : Op x.H) (f : ∀ n, Shell n → ℂ) : Prop :=
  ∀ n v, ∀ᵐ k ∂volume, x.F.wave n (T v) k = f n k • x.F.wave n v k

private theorem sign_diagonal {T : Op x.H} {f : ∀ n, Shell n → ℂ} (h : Diagonal x T f) :
    ∀ v, T (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (T v) := by
  intro v
  apply wave_extensionality x.F
  intro n
  filter_upwards [h n (x.θ.boundary.symmetry.sign v), h n v,
    RowSign.wave_sign x.θ.boundary.symmetry n v,
    RowSign.wave_sign x.θ.boundary.symmetry n (T v)] with k h₁ h₂ h₃ h₄
  funext s
  rw [congrFun h₁ s, h₄ s, Pi.smul_apply, smul_eq_mul, h₃ s, congrFun h₂ s,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem mate_diagonal {T : Op x.H} {f : ∀ n, Shell n → ℂ} (h : Diagonal x T f)
    (hf : ∀ n k, conj (f n (-k)) = f n k) :
    ∀ v, T (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (T v) := by
  intro v
  apply wave_extensionality x.F
  intro n
  have hn : MeasurePreserving (Neg.neg : Shell n → Shell n) volume volume :=
    volume_preserving_pi (f := fun _ : Fin n => (Neg.neg : Space3 → Space3))
      (fun _ => Measure.measurePreserving_neg _)
  filter_upwards [h n (x.θ.boundary.symmetry.mate v), hn.quasiMeasurePreserving.ae (h n v),
    vacancyFock_wave_mate x.F x.θ.boundary.symmetry v n,
    vacancyFock_wave_mate x.F x.θ.boundary.symmetry (T v) n] with k h₁ h₂ h₃ h₄
  change x.F.wave n (T v) (-k) = _ at h₂
  funext s
  simp only [h₁, h₄, Pi.smul_apply, h₃, Boson.mateSector, h₂, smul_eq_mul, map_mul, hf]

private theorem rotation_diagonal {T : Op x.H} {f : ∀ n, Shell n → ℂ} (h : Diagonal x T f)
    (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (hf : ∀ n k, f n (vacancyShellIsometry (vacancyLorentzRotation A hA).val.symm n k) = f n k) :
    ∀ v, T (x.F.boost A v) = x.F.boost A (T v) := by
  intro v
  apply wave_extensionality x.F
  intro n
  let R := (vacancyLorentzRotation A hA).val
  filter_upwards [h n (x.F.boost A v), wave_boost_rest x.F A hA n v,
    wave_boost_rest x.F A hA n (T v),
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae (h n v)]
      with k h₁ h₂ h₃ h₄
  change x.F.wave n (T v) (vacancyShellIsometry R.symm n k) = _ at h₄
  funext s
  rw [congrFun h₁ s, Pi.smul_apply, smul_eq_mul, h₂ s, h₃ s, h₄, hf]
  simp only [spinMix, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem threeCut_diagonal (massFloor : ℝ) :
    Diagonal x (threeCut x massFloor) (fun n k =>
      if n = 3 ∧ freeTotal c.hbar k ∈ massEvent (c := c) massFloor then 1 else 0) := by
  intro n v
  have h₁ := x.F.count {(3 : ℝ)} (measurableSet_singleton _) n (massCut x massFloor v)
  have h₂ := x.F.particles (massEvent (c := c) massFloor)
    (massEvent_measurable (c := c) massFloor) n v
  filter_upwards [h₁, h₂] with k h₁ h₂
  change x.F.wave n (threeCut x massFloor v) k = _ at h₁
  change x.F.wave n (massCut x massFloor v) k = _ at h₂
  rw [h₁, h₂]
  by_cases hn : n = 3
  · subst n
    split_ifs <;> simp_all
  · have hnr : (n : ℝ) ≠ 3 := by exact_mod_cast hn
    simp [hn, hnr]

private def weightedOp (massFloor high : ℝ) (W : AnnularProfile) (u : Space3) : Op x.H :=
  x.F.energy.bounded (fun e => (W.atEnergy (e / c.mass) u : ℂ)) * sourceCut x massFloor high

private theorem weightedOp_diagonal (massFloor high : ℝ) (W : AnnularProfile) (C : ℝ)
    (hC : ∀ E, |W.χ E| ≤ C) (u : Space3) :
    Diagonal x (weightedOp x massFloor high W u) (fun _ k =>
      if freeTotal c.hbar k ∈ massEvent (c := c) massFloor ∩
        Prod.fst ⁻¹' highEvent (c := c) high
      then (W.atEnergy ((freeTotal c.hbar k).1 / c.mass) u : ℂ) else 0) := by
  intro n v
  have hs := (massEvent_measurable (c := c) massFloor).inter
    (measurable_fst (highEvent_measurable (c := c) high))
  have hp := x.F.particles _ hs n v
  rw [← sourceCut_charge] at hp
  filter_upwards [hp, fock_energy_bounded_wave x.F (weightBorel_of_bound W C hC c.mass u)
    n (sourceCut x massFloor high v)] with k h₁ h₂
  change x.F.wave n (weightedOp x massFloor high W u v) k = _ at h₂
  rw [h₂, h₁]
  split_ifs <;> simp

private theorem freeTotal_neg {n : ℕ} (k : Shell n) :
    freeTotal c.hbar (-k) = ((freeTotal c.hbar k).1, -(freeTotal c.hbar k).2) := by
  apply Prod.ext <;> simp [freeTotal, Prod.fst_sum, Prod.snd_sum, smul_neg]

private theorem freeTotal_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) {n : ℕ} (k : Shell n) :
    freeTotal c.hbar (vacancyShellIsometry R n k) =
      ((freeTotal c.hbar k).1, R (freeTotal c.hbar k).2) := by
  apply Prod.ext <;> simp [freeTotal, vacancyShellIsometry_apply, Prod.fst_sum, Prod.snd_sum, map_sum]

private theorem mass_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) :
    invariantMass (p.1, R p.2) = invariantMass p := by
  simp [invariantMass, minkowski]

private theorem atEnergy_radial (W : AnnularProfile) (E : ℝ) {u v : Space3} (h : ‖u‖ = ‖v‖) :
    W.atEnergy E u = W.atEnergy E v := by
  unfold AnnularProfile.atEnergy
  simp only [W.radial _ u v h]

private theorem velocityMeasure_isometry (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving R velocityMeasure velocityMeasure := by
  let D (u : Space3) := ENNReal.ofReal (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹
  have hD : Measurable D := by unfold D; fun_prop
  have h := preserve_withDensity R.measurePreserving hD
  have hEq : D ∘ R = D := by funext u; simp [D]
  rw [hEq] at h
  exact h

private theorem velocityMeasure_neg :
    MeasurePreserving (Neg.neg : Space3 → Space3) velocityMeasure velocityMeasure := by
  have h := velocityMeasure_isometry (LinearIsometryEquiv.neg ℝ (E := Space3))
  exact h

private theorem threeCut_sign (massFloor : ℝ) (v : x.H.E) :
    threeCut x massFloor (x.θ.boundary.symmetry.sign v) =
      x.θ.boundary.symmetry.sign (threeCut x massFloor v) :=
  sign_diagonal x (threeCut_diagonal x massFloor) v

private theorem threeCut_mate (massFloor : ℝ) (v : x.H.E) :
    threeCut x massFloor (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (threeCut x massFloor v) := by
  apply mate_diagonal x (threeCut_diagonal x massFloor) _ v
  intro n k
  simp only [freeTotal_neg, massEvent, Set.mem_ofPred_eq]
  have hm : invariantMass ((freeTotal c.hbar k).1, -(freeTotal c.hbar k).2) =
      invariantMass (freeTotal c.hbar k) := by
    simp [invariantMass, minkowski]
  rw [hm]
  split_ifs <;> simp

private theorem threeCut_rotate (massFloor : ℝ) (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (v : x.H.E) :
    threeCut x massFloor (x.F.boost A v) = x.F.boost A (threeCut x massFloor v) := by
  apply rotation_diagonal x (threeCut_diagonal x massFloor) A hA _ v
  intro n k
  simp [freeTotal_rotate, massEvent, mass_rotate]

private theorem weightedOp_sign (massFloor high : ℝ) (W : AnnularProfile) (C : ℝ)
    (hC : ∀ E, |W.χ E| ≤ C) (u : Space3) (v : x.H.E) :
    weightedOp x massFloor high W u (x.θ.boundary.symmetry.sign v) =
      x.θ.boundary.symmetry.sign (weightedOp x massFloor high W u v) :=
  sign_diagonal x (weightedOp_diagonal x massFloor high W C hC u) v

private theorem weightedOp_mate (massFloor high : ℝ) (W : AnnularProfile) (C : ℝ)
    (hC : ∀ E, |W.χ E| ≤ C) (u : Space3) (v : x.H.E) :
    weightedOp x massFloor high W u (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (weightedOp x massFloor high W u v) := by
  apply mate_diagonal x (weightedOp_diagonal x massFloor high W C hC u) _ v
  intro n k
  simp only [freeTotal_neg, Set.mem_inter_iff, Set.mem_preimage, massEvent, Set.mem_ofPred_eq]
  have hm : invariantMass ((freeTotal c.hbar k).1, -(freeTotal c.hbar k).2) =
      invariantMass (freeTotal c.hbar k) := by
    simp [invariantMass, minkowski]
  rw [hm]
  split_ifs <;> simp

private theorem weightedOp_rotate (massFloor high : ℝ) (W : AnnularProfile) (C : ℝ)
    (hC : ∀ E, |W.χ E| ≤ C) (u : Space3) (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (v : x.H.E) :
    weightedOp x massFloor high W u (x.F.boost A v) =
      x.F.boost A (weightedOp x massFloor high W u v) := by
  apply rotation_diagonal x (weightedOp_diagonal x massFloor high W C hC u) A hA _ v
  intro n k
  simp [freeTotal_rotate, massEvent, mass_rotate]

private theorem weightedOp_radial (massFloor high : ℝ) (W : AnnularProfile)
    {u v : Space3} (h : ‖u‖ = ‖v‖) :
    weightedOp x massFloor high W u = weightedOp x massFloor high W v := by
  simp only [weightedOp, atEnergy_radial W _ h]

variable {x} {massFloor : ℝ} (K : VelocityChart x massFloor)
  (high : ℝ) (W : AnnularProfile) (C : ℝ) (hC : ∀ E, |W.χ E| ≤ C)
  (starts : (2 : ℝ)^(W.firstLayer + 1) ≤ high)

private theorem injectionMap_weightedOp (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, K.chart (injectionMap K high W C hC starts v) u =
      weightedOp x massFloor high W u v :=
  value_weighted K high W C hC starts v

theorem injectionMap_sign : Commute (injectionMap K high W C hC starts)
    (unitaryOp x.θ.boundary.symmetry.sign) := by
  apply ContinuousLinearMap.ext
  intro v
  let J := injectionMap K high W C hC starts
  let T := x.θ.boundary.symmetry.sign
  change J (T v) = T (J v)
  apply chart_eq_of_fixed K (value_fixed K high W C hC starts _)
  · rw [threeCut_sign, show threeCut x massFloor (J v) = J v from value_fixed K high W C hC starts _]
  apply Lp.ext
  filter_upwards [K.chartParity (J v), injectionMap_weightedOp K high W C hC starts v,
    injectionMap_weightedOp K high W C hC starts (T v)] with u hu h₁ h₂
  change K.chart (J (T v)) u = K.chart (T (J v)) u
  rw [h₂, hu, h₁]
  exact weightedOp_sign x massFloor high W C hC u v

theorem injectionMap_mate (v : x.H.E) :
    injectionMap K high W C hC starts (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (injectionMap K high W C hC starts v) := by
  let J := injectionMap K high W C hC starts
  let T := x.θ.boundary.symmetry.mate
  change J (T v) = T (J v)
  apply chart_eq_of_fixed K (value_fixed K high W C hC starts _)
  · rw [threeCut_mate, show threeCut x massFloor (J v) = J v from value_fixed K high W C hC starts _]
  apply Lp.ext
  filter_upwards [K.chartReversal (J v),
    velocityMeasure_neg.quasiMeasurePreserving.ae (injectionMap_weightedOp K high W C hC starts v),
    injectionMap_weightedOp K high W C hC starts (T v)] with u hu h₁ h₂
  change K.chart (J v) (-u) = weightedOp x massFloor high W (-u) v at h₁
  change K.chart (J (T v)) u = K.chart (T (J v)) u
  rw [h₂, hu, h₁, weightedOp_radial x massFloor high W (norm_neg u)]
  exact weightedOp_mate x massFloor high W C hC u v

theorem injectionMap_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0)) :
    Commute (injectionMap K high W C hC starts) (unitaryOp (x.F.boost A)) := by
  apply ContinuousLinearMap.ext
  intro v
  let J := injectionMap K high W C hC starts
  let T := x.F.boost A
  let R := (vacancyLorentzRotation A hA).val.symm
  change J (T v) = T (J v)
  apply chart_eq_of_fixed K (value_fixed K high W C hC starts _)
  · rw [threeCut_rotate x massFloor A hA,
      show threeCut x massFloor (J v) = J v from value_fixed K high W C hC starts _]
  apply Lp.ext
  filter_upwards [K.chartBoost A (J v), (velocityMeasure_isometry R).quasiMeasurePreserving.ae
    (injectionMap_weightedOp K high W C hC starts v),
    injectionMap_weightedOp K high W C hC starts (T v)] with u hu h₁ h₂
  change K.chart (J v) (R u) = weightedOp x massFloor high W (R u) v at h₁
  rw [vacancyLorentzRotation_inverse_apply A hA] at hu
  change K.chart (T (J v)) u = T (K.chart (J v) (R u)) at hu
  change K.chart (J (T v)) u = K.chart (T (J v)) u
  rw [h₂, hu, h₁, weightedOp_radial x massFloor high W (R.norm_map u)]
  exact weightedOp_rotate x massFloor high W C hC u A hA v

/-- Assemble every field of the literal injection from the chart supplier and
a bounded annular profile. -/
def injectionOfChart : Injection x massFloor high where
  profile := W
  starts := starts
  chart := K.chart
  chartNorm := K.chartNorm
  chartRange := K.chartRange
  chartCharge := K.chartCharge
  chartBoost := K.chartBoost
  chartParity := K.chartParity
  chartReversal := K.chartReversal
  map := injectionMap K high W C hC starts
  metric := injectionMap_metric K high W C hC starts
  three := injectionMap_three K high W C hC starts
  charge := injectionMap_charge K high W C hC starts
  equivariant := ⟨fun _ hB => injectionMap_charge K high W C hC starts _ (measurable_snd hB),
    injectionMap_rotate K high W C hC starts, injectionMap_sign K high W C hC starts,
    injectionMap_mate K high W C hC starts⟩
  weightBorel := weightBorel_of_bound W C hC _
  weighted := value_weighted K high W C hC starts

/-- The physical annuli require only a positive radius ceiling at each layer
and the literal three-particle chart. -/
def physicalInjectionOfChart (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) (hhigh : (2 : ℝ)^(first+1) ≤ high) : Injection x massFloor high :=
  injectionOfChart K high (profile first hfirst ε hε) 1 chi_abs_le_one hhigh

end QG.Scalar.Scattering.AnnularFrame
