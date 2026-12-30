import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceAtomRead
import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceClockPrice
import QG.Boson.Cone

/-! The empty-output price in the joint physical total-energy and clock spectrum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexConjugate
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson QG.Recognition
open QG.ScalarModel.BH.IdleLaw (carrierE carrierP clockParticles projectBetween)
open QG.Scalar.Microscopic (clockProjection_boundedCommutes)

namespace QG.Scalar.Evaporation

open private clockCharge clockCharge_measurable clockCharge_perm clockCharge_update_tt
  clockFockSectors from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceClockSpectrum
open private boundedAdd from QG.Spectral.Continuous

private def totalClockLabel (c : Constants) (R : ℝ) {n : ℕ} (k : Shell n) (j : Spins n) :
    ℝ × Four := ((freeTotal c.hbar k).1, clockCharge c R k j)

private theorem totalClockLabel_measurable (c : Constants) (R : ℝ) {n : ℕ} (j : Spins n) :
    Measurable (fun k : Shell n => totalClockLabel c R k j) := by
  refine Measurable.prodMk ?_ (clockCharge_measurable c R j)
  simp only [freeTotal_time]
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i).norm

private theorem totalClockLabel_perm (c : Constants) (R : ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) (j : Spins n) :
    totalClockLabel c R (k ∘ σ) (j ∘ σ) = totalClockLabel c R k j := by
  simp only [totalClockLabel, clockCharge_perm, freeTotal_time, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => c.hbar * ‖k i‖)]

private def totalClockMask (c : Constants) (R : ℝ) (S : Set (ℝ × Four)) {n : ℕ}
    (v : Sector n) : Sector n :=
  fun k j => if totalClockLabel c R k j ∈ S then v k j else 0

private theorem totalClockMask_valid (c : Constants) (R : ℝ) {S : Set (ℝ × Four)}
    (hS : MeasurableSet S) {n : ℕ} {v : Sector n} (hv : SymmetricSector v) :
    SymmetricSector (totalClockMask c R S v) := by
  refine ⟨fun j => ?_, fun σ => ?_, ?_⟩
  · exact (hv.1 j).indicator ((totalClockLabel_measurable c R j) hS).nullMeasurableSet
  · filter_upwards [hv.2.1 σ] with k hk j
    simp only [totalClockMask, totalClockLabel_perm, hk]
  · filter_upwards [hv.2.2] with k hk j i
    have he (p q : Fin 3) :
        totalClockLabel c R k (Function.update j i (tt p q)) =
          totalClockLabel c R k (Function.update j i (tt 0 0)) :=
      congrArg (fun a => ((freeTotal c.hbar k).1, a)) (clockCharge_update_tt c R k j i p q 0 0)
    have h := hk j i
    unfold Screen totalClockMask at *
    simp_rw [he]
    split_ifs
    · exact h
    · simp

private theorem totalClockMask_exists {c : Constants} (x : Realized c) (R : ℝ)
    (S : Set (ℝ × Four)) (hS : MeasurableSet S) (v : x.H.E) :
    ∃ w, ∀ n, x.F.wave n w =ᵐ[volume] totalClockMask c R S (x.F.wave n v) := by
  let hu n := totalClockMask_valid c R hS (x.F.valid n v)
  apply x.F.full _ hu
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    (Complex.hasSum_re (x.F.inner v v)).summable
  · rw [← sectorMass_univ (hu n)]
    exact measureReal_nonneg
  · rw [← sectorMass_univ (hu n), ← sectorMass_univ (x.F.valid n v),
      sectorMass_real (hu n) MeasurableSet.univ, sectorMass_real (x.F.valid n v) MeasurableSet.univ,
      Measure.restrict_univ]
    exact integral_mono (sectorMass_integrable (hu n)) (sectorMass_integrable (x.F.valid n v))
      fun k => Finset.sum_le_sum fun j _ => by
        by_cases hk : totalClockLabel c R k j ∈ S <;> simp [totalClockMask, hk]

private theorem totalClockSpectrum_exists {c : Constants} (x : Realized c) (R : ℝ) :
    ∃ P : Spectral x.H (ℝ × Four), ∀ S, MeasurableSet S → ∀ v n, ∀ᵐ k ∂volume, ∀ j,
      x.F.wave n (P.P S v) k j = if totalClockLabel c R k j ∈ S then x.F.wave n v k j else 0 := by
  let Q := clockFockSectors x
  let label (q : WaveIndex) (k : Shell q.1) := totalClockLabel c R k q.2
  obtain ⟨P, hP⟩ := QG.Spectral.sectorSpectral waveMeasure Q.coordinate Q.coordinate_sum label
    (fun q => totalClockLabel_measurable c R q.2) (by
      intro S hS v
      obtain ⟨w, hw⟩ := totalClockMask_exists x R S hS v
      refine ⟨w, fun q => ?_⟩
      filter_upwards [Q.coordinate_ae q w, Q.coordinate_ae q v, hw q.1] with k hW hV hm
      rw [hW, hV]
      change x.F.wave q.1 w k q.2 = _
      rw [hm]
      rfl)
  refine ⟨P, fun S hS v n => ae_all_iff.mpr fun j => ?_⟩
  filter_upwards [hP S hS v ⟨n,j⟩, Q.coordinate_ae ⟨n,j⟩ (P.P S v),
    Q.coordinate_ae ⟨n,j⟩ v] with k h hw hv
  rw [hw, hv] at h
  exact h

/-- Joint resolution of the actual total energy and the actual carrier clock charge. -/
def balanceTotalClockSpectrum {c : Constants} (x : Realized c) (R : ℝ) :
    Spectral x.H (ℝ × Four) :=
  (totalClockSpectrum_exists x R).choose

theorem balanceTotalClockSpectrum_event {c : Constants} (x : Realized c) (R : ℝ)
    (S : Set (ℝ × Four)) (hS : MeasurableSet S) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, ∀ j,
      x.F.wave n ((balanceTotalClockSpectrum x R).P S v) k j =
        if ((freeTotal c.hbar k).1, (carrierE c R k j, carrierP c R k j)) ∈ S
        then x.F.wave n v k j else 0 :=
  (totalClockSpectrum_exists x R).choose_spec S hS v n

/-- The first marginal is exactly the total energy of the supplied Fock realization. -/
theorem balanceTotalClockSpectrum_total {c : Constants} (x : Realized c) (R : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (balanceTotalClockSpectrum x R).P (Prod.fst ⁻¹' S) = x.F.energy.P S := by
  rw [x.F.totalEnergy S hS]
  apply ContinuousLinearMap.ext
  intro v
  apply (clockFockSectors x).ext
  intro n
  filter_upwards [balanceTotalClockSpectrum_event x R _ (measurable_fst hS) v n,
    x.F.particles _ (measurable_fst hS) n v] with k hjoint htotal
  funext j
  change x.F.wave n ((balanceTotalClockSpectrum x R).P (Prod.fst ⁻¹' S) v) k j =
    x.F.wave n (x.F.charge.P (Prod.fst ⁻¹' S) v) k j
  rw [hjoint, htotal]
  by_cases h : (freeTotal c.hbar k).1 ∈ S <;> simp [h]

/-- The second marginal is exactly the canonical carrier clock resolution. -/
theorem balanceTotalClockSpectrum_clock {c : Constants} (x : Realized c) (R : ℝ)
    {S : Set Four} (hS : MeasurableSet S) :
    (balanceTotalClockSpectrum x R).P (Prod.snd ⁻¹' S) = (balanceClockSpectrum x R).P S := by
  apply ContinuousLinearMap.ext
  intro v
  apply (clockFockSectors x).ext
  intro n
  filter_upwards [balanceTotalClockSpectrum_event x R _ (measurable_snd hS) v n,
    balanceClockSpectrum_event x R S hS v n] with k hjoint hclock
  funext j
  exact (hjoint j).trans (hclock j).symm

private theorem total_div_mass (c : Constants) {n : ℕ} (k : Shell n) :
    (freeTotal c.hbar k).1 / c.mass = Body.energy c k := by
  have hmul : c.mass * c.length = c.hbar := by
    unfold Constants.mass Constants.length
    rw [← Real.sqrt_mul (div_nonneg c.quantum.le c.gravity.le),
      show c.hbar / c.G * (c.G * c.hbar) = c.hbar ^ 2 by field_simp [c.gravity.ne'],
      Real.sqrt_sq c.quantum.le]
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  rw [freeTotal_time, Body.energy, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  change c.hbar * ‖k i‖ / c.mass = c.length * ‖k i‖
  rw [← hmul]
  field_simp [hm.ne']

private theorem carrierE_bounds (c : Constants) (R : ℝ) {n : ℕ} (k : Shell n) (j : Spins n) :
    0 ≤ carrierE c R k j ∧ carrierE c R k j ≤ (freeTotal c.hbar k).1 / c.mass := by
  have hfreq (i : Fin n) : 0 ≤ frequency c (k i) :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [total_div_mass]
  exact ⟨Finset.sum_nonneg (fun i _ => hfreq i),
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hfreq i)⟩

/-- The price identity holds on this region of the joint energy and clock labels. -/
def balanceEmptyEnergyWindow (c : Constants) (R : ℝ) : Set (ℝ × Four) :=
  {y | 0 ≤ y.2.1 ∧ y.2.1 ≤ y.1 / c.mass ∧ y.1 / c.mass ≤ R^5}

theorem balanceEmptyEnergyWindow_measurable (c : Constants) (R : ℝ) :
    MeasurableSet (balanceEmptyEnergyWindow c R) := by
  have hc : Measurable (fun y : ℝ × Four => y.2.1) := measurable_fst.comp measurable_snd
  have ht : Measurable (fun y : ℝ × Four => y.1 / c.mass) := measurable_fst.div_const c.mass
  exact (measurableSet_le measurable_const hc).inter
    ((measurableSet_le hc ht).inter (measurableSet_le ht measurable_const))

private def nonclockClip (c : Constants) (R : ℝ) (y : ℝ × Four) : ℝ :=
  min (R^5) (max 0 (y.1 / c.mass - y.2.1))

private theorem nonclockClip_measurable (c : Constants) (R : ℝ) : Measurable (nonclockClip c R) :=
  measurable_const.min (measurable_const.max
    ((measurable_fst.div_const c.mass).sub (measurable_fst.comp measurable_snd)))

private theorem nonclockClip_bounds (c : Constants) {R : ℝ} (hR : 0 ≤ R) (y : ℝ × Four) :
    0 ≤ nonclockClip c R y ∧ nonclockClip c R y ≤ R^5 :=
  ⟨le_min (pow_nonneg hR _) (le_max_left _ _), min_le_left _ _⟩

private theorem nonclockClip_borel (c : Constants) {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedBorel (fun y => (nonclockClip c R y : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (nonclockClip_measurable c R), R^5, fun y => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (nonclockClip_bounds c hR y).1]
  exact (nonclockClip_bounds c hR y).2

private theorem nonclockClip_root_borel (c : Constants) {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedBorel (fun y => (Real.sqrt (nonclockClip c R y) : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (nonclockClip_measurable c R)),
    Real.sqrt (R^5), fun y => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (nonclockClip_bounds c hR y).2

namespace BalanceRanges

variable {H : Hilbert} {ι : Type} (A : BalanceRanges H ι)

private theorem emptyProjection : IsStarProjection A.empty :=
  ⟨A.empty_project.2, A.empty_project.1⟩

/-- An event reducing each level-zero atom reduces their strong sum. -/
theorem empty_commutes_of_atoms (U : Op H) (h : ∀ s, Commute (A.atom s 0) U) :
    Commute A.empty U := by
  apply ContinuousLinearMap.ext
  intro v
  change A.empty (U v) = U (A.empty v)
  apply (A.released (U v)).unique
  refine ((A.released v).mapL U).congr_fun fun s => ?_
  exact DFunLike.congr_fun (h s).eq v

/-- An operator annihilating each level-zero atom annihilates the empty range. -/
theorem annihilate_empty_of_atoms (U : Op H) (h : ∀ s, U * A.atom s 0 = 0) :
    U * A.empty = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change U (A.empty v) = 0
  exact (((A.released v).mapL U).congr_fun fun s =>
    (DFunLike.congr_fun (h s) v).symm).unique hasSum_zero

theorem empty_after : A.empty * A.after = A.empty := by
  have h := congrArg star A.after_empty
  simpa only [star_mul, A.after_project.1.star_eq, A.empty_project.1.star_eq] using h

variable {c : Constants} {x : Realized c} (Aₓ : BalanceRanges x.H ι)

/-- The physical nonclock energy, clipped before compression to the empty range. -/
def balanceEmptyPrice (R : ℝ) : Op x.H :=
  (balanceTotalClockSpectrum x R).bounded (fun y => (nonclockClip c R y : ℂ)) * Aₓ.empty

theorem balanceEmptyPrice_actual (R : ℝ) :
    Aₓ.balanceEmptyPrice R = (balanceTotalClockSpectrum x R).bounded
      (fun y => (↑(min (R^5) (max 0 (y.1 / c.mass - y.2.1))) : ℂ)) * Aₓ.empty := rfl

theorem balanceEmptyPrice_supported (R : ℝ) :
    Aₓ.balanceEmptyPrice R * Aₓ.empty = Aₓ.balanceEmptyPrice R := by
  rw [balanceEmptyPrice, mul_assoc, Aₓ.empty_project.2]

/-- The clipped physical price is positive, supported on the after range, and bounded by R⁵. -/
theorem balanceEmptyPrice_read_of_empty {R : ℝ} (hR : 0 ≤ R)
    (hcut : ∀ S, MeasurableSet S → Commute Aₓ.empty ((balanceTotalClockSpectrum x R).P S)) :
    projectBetween (Aₓ.balanceEmptyPrice R) Aₓ.after (R^5) := by
  let σ := balanceTotalClockSpectrum x R
  let f : ℝ × Four → ℂ := fun y => nonclockClip c R y
  let g : ℝ × Four → ℂ := fun y => Real.sqrt (nonclockClip c R y)
  let C := σ.bounded f
  let D := σ.bounded g
  have hf : IsBoundedBorel f := nonclockClip_borel c hR
  have hg : IsBoundedBorel g := nonclockClip_root_borel c hR
  have hcomm : Commute Aₓ.empty C :=
    clockProjection_boundedCommutes σ Aₓ.emptyProjection hcut hf
  have hroot : D.adjoint * D = C := by
    have hsq : star g * g = f := by
      funext y
      change conj (↑(Real.sqrt (nonclockClip c R y)) : ℂ) * ↑(Real.sqrt (nonclockClip c R y)) =
        ↑(nonclockClip c R y)
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (nonclockClip_bounds c hR y).1]
    apply ContinuousLinearMap.ext
    intro v
    change D.adjoint (D v) = C v
    rw [show D.adjoint = σ.bounded (star g) from boundedAdj σ hg,
      boundedMul σ (bbStar hg) hg, hsq]
  have hfactor : (D * Aₓ.empty).adjoint * (D * Aₓ.empty) = Aₓ.balanceEmptyPrice R := by
    change star (D * Aₓ.empty) * (D * Aₓ.empty) = C * Aₓ.empty
    rw [star_mul, Aₓ.empty_project.1.star_eq]
    calc
      _ = (Aₓ.empty * (D.adjoint * D)) * Aₓ.empty := by
        change (Aₓ.empty * D.adjoint) * (D * Aₓ.empty) = _
        rw [mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [hroot, hcomm.eq, mul_assoc, Aₓ.empty_project.2]
  have hp : (Aₓ.balanceEmptyPrice R).IsPositive :=
    hfactor ▸ ContinuousLinearMap.isPositive_adjoint_comp_self (D * Aₓ.empty)
  refine ⟨hp.isSelfAdjoint, ContinuousLinearMap.nonneg_iff_isPositive.mpr hp, ?_, ?_⟩
  · rw [balanceEmptyPrice, mul_assoc, Aₓ.empty_after]
  have hC : ‖C‖ ≤ R^5 := by
    refine boundedNorm σ hf (pow_nonneg hR _) (fun y => ?_)
    change ‖(nonclockClip c R y : ℂ)‖ ≤ R^5
    rw [Complex.norm_real, Real.norm_of_nonneg (nonclockClip_bounds c hR y).1]
    exact (nonclockClip_bounds c hR y).2
  change ‖C * Aₓ.empty‖ ≤ R^5
  exact (norm_mul_le _ _).trans
    (((mul_le_mul_of_nonneg_left Aₓ.emptyProjection.norm_le (norm_nonneg C)).trans_eq (mul_one _)).trans hC)

/-- Reduction on the level-zero atoms suffices for the canonical price bounds. -/
theorem balanceEmptyPrice_read {R : ℝ} (hR : 0 ≤ R)
    (hcut : ∀ s S, MeasurableSet S →
      Commute (Aₓ.atom s 0) ((balanceTotalClockSpectrum x R).P S)) :
    projectBetween (Aₓ.balanceEmptyPrice R) Aₓ.after (R^5) :=
  Aₓ.balanceEmptyPrice_read_of_empty hR
    (fun S hS => Aₓ.empty_commutes_of_atoms _ (fun s => hcut s S hS))

/-- The joint support bound gives the cap in the original total-energy spectrum. -/
theorem balanceEmptyPrice_totalCap {R : ℝ}
    (hcap : (balanceTotalClockSpectrum x R).P (balanceEmptyEnergyWindow c R)ᶜ * Aₓ.empty = 0) :
    x.F.energy.P {e | R^5 < e / c.mass} * Aₓ.empty = 0 := by
  let σ := balanceTotalClockSpectrum x R
  let S : Set ℝ := {e | R^5 < e / c.mass}
  let U : Set (ℝ × Four) := Prod.fst ⁻¹' S
  let E := (balanceEmptyEnergyWindow c R)ᶜ
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_id.div_const c.mass)
  have hU : MeasurableSet U := measurable_fst hS
  have hE : MeasurableSet E := (balanceEmptyEnergyWindow_measurable c R).compl
  have hsubset : U ⊆ E := fun _ hy hz => (not_le_of_gt hy) hz.2.2
  have hinter : σ.P U * σ.P E = σ.P U := by
    rw [← σ.inter _ _ hU hE, inter_eq_left.mpr hsubset]
  rw [← balanceTotalClockSpectrum_total x R hS]
  change σ.P U * Aₓ.empty = 0
  rw [← hinter, mul_assoc, hcap, mul_zero]

private def clippedTotal (c : Constants) (R : ℝ) (y : ℝ) : ℂ :=
  (min (R^5) (max 0 (y / c.mass)) : ℝ)

private theorem clippedTotal_borel (c : Constants) {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedBorel (clippedTotal c R) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    (measurable_const.min (measurable_const.max (measurable_id.div_const c.mass))),
      R^5, fun y => ?_⟩
  unfold clippedTotal
  rw [Complex.norm_real, Real.norm_of_nonneg (le_min (pow_nonneg hR _) (le_max_left _ _))]
  exact min_le_left _ _

private theorem marginal_price {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (σ : Spectral H X) (τ : Spectral H Y) {q : X → Y} (hq : Measurable q)
    (hP : ∀ S, MeasurableSet S → σ.P (q ⁻¹' S) = τ.P S) {f : Y → ℂ}
    (hf : IsBoundedBorel f) (v : H.E) :
    σ.bounded (f ∘ q) v = τ.bounded f v := by
  rw [← marginalBounded σ hq hf]
  exact QG.Spectral.transportBounded
    (QG.Spectral.transportMarginal (U := LinearIsometryEquiv.refl ℂ H.E) hq
      (fun S hS u => DFunLike.congr_fun (hP S hS) u)) hf v

open private clockClip_borel from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceClockPrice

/-- The canonical identity on the empty range follows from the joint event
whose complement annihilates that range. -/
theorem balanceEmptyPrice_onEmpty {R : ℝ} (hR : 0 ≤ R)
    (hcap : (balanceTotalClockSpectrum x R).P (balanceEmptyEnergyWindow c R)ᶜ * Aₓ.empty = 0)
    (v : x.H.E) (hv : Aₓ.empty v = v) :
    (Aₓ.balanceEmptyPrice R + Aₓ.balanceClockPrice (balanceClockSpectrum x R) R) v =
      x.F.energy.bounded (fun y => (↑(min (R^5) (max 0 (y / c.mass))) : ℂ)) v := by
  let σ := balanceTotalClockSpectrum x R
  let f : ℝ × Four → ℂ := fun y => nonclockClip c R y
  let g : Four → ℂ := fun y => (max 0 (min (R^5) y.1) : ℝ)
  let t := clippedTotal c R
  have hf : IsBoundedBorel f := nonclockClip_borel c hR
  have hg : IsBoundedBorel g := clockClip_borel hR
  have ht : IsBoundedBorel t := clippedTotal_borel c hR
  have hg' : IsBoundedBorel (g ∘ (Prod.snd : ℝ × Four → Four)) := by
    obtain ⟨C, hC⟩ := hg.2
    exact ⟨hg.1.comp measurable_snd, C, fun y => hC y.2⟩
  have ht' : IsBoundedBorel (t ∘ (Prod.fst : ℝ × Four → ℝ)) := by
    obtain ⟨C, hC⟩ := ht.2
    exact ⟨ht.1.comp measurable_fst, C, fun y => hC y.1⟩
  have ha : Aₓ.after v = v := by
    have h := DFunLike.congr_fun Aₓ.after_empty v
    change Aₓ.after (Aₓ.empty v) = Aₓ.empty v at h
    simpa only [hv] using h
  have hz : σ.P (balanceEmptyEnergyWindow c R)ᶜ v = 0 := by
    have h := DFunLike.congr_fun hcap v
    change σ.P (balanceEmptyEnergyWindow c R)ᶜ (Aₓ.empty v) = 0 at h
    simpa only [hv] using h
  have hmeas := balanceEmptyEnergyWindow_measurable c R
  have hAE : ∀ᵐ y ∂σ.law v, y ∈ balanceEmptyEnergyWindow c R :=
    ae_iff.mpr ((lawZero σ hmeas.compl v).mpr hz)
  have he : f + g ∘ (Prod.snd : ℝ × Four → Four) =ᵐ[σ.law v] t ∘ Prod.fst := by
    filter_upwards [hAE] with y hy
    obtain ⟨hc₀, hct, htR⟩ := hy
    change (↑(min (R^5) (max 0 (y.1 / c.mass - y.2.1))) : ℂ) +
      ↑(max 0 (min (R^5) y.2.1)) = ↑(min (R^5) (max 0 (y.1 / c.mass)))
    rw [max_eq_right (sub_nonneg.mpr hct),
      min_eq_right ((sub_le_self _ hc₀).trans htR), min_eq_right (hct.trans htR),
      max_eq_right hc₀, max_eq_right (hc₀.trans hct), min_eq_right htR,
      ← Complex.ofReal_add, sub_add_cancel]
  rw [balanceEmptyPrice, balanceClockPrice_actual]
  change σ.bounded f (Aₓ.empty v) + (balanceClockSpectrum x R).bounded g (Aₓ.after v) =
    x.F.energy.bounded t v
  rw [hv, ha,
    ← marginal_price σ _ measurable_snd (fun _ hS => balanceTotalClockSpectrum_clock x R hS) hg v,
    ← marginal_price σ _ measurable_fst (fun _ hS => balanceTotalClockSpectrum_total x R hS) ht v,
    ← boundedAdd σ hf hg']
  exact boundedCongr σ (bbAdd hf hg') ht' he

end BalanceRanges

section Polygon

open QG.Canonical.BH.IdleLaw (Link Placement Table Live Chart priceWindow)
open private kept_atom from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceAtomRead

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {r₀ : Radius} {p : Body.Calibration r₀} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D}
  (N : Link D L) (R : ℝ)

private theorem wave_zero (n : ℕ) :
    x.F.wave n (0 : x.H.E) =ᵐ[volume] 0 := by
  change (clockFockSectors x).wave n (0 : x.H.E) =ᵐ[volume] 0
  simpa using (clockFockSectors x).wave_smul n (0 : ℂ) (0 : x.H.E)

/-- All detector-restricted atoms lie in the actual joint energy cap. -/
theorem balanceAtom_emptyEnergyWindow (s : Live B) (m : ℕ) :
    (balanceTotalClockSpectrum x R).P (balanceEmptyEnergyWindow c R)ᶜ * balanceAtom N R s m = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let a := balanceAtom N R s m v
  have hd := (((balanceKeep_window N R s).2 a).mp (kept_atom N R s m v)).2
  change (balanceTotalClockSpectrum x R).P (balanceEmptyEnergyWindow c R)ᶜ a = 0
  apply (clockFockSectors x).ext
  intro n
  filter_upwards [balanceTotalClockSpectrum_event x R _
    (balanceEmptyEnergyWindow_measurable c R).compl a n, hd n, wave_zero (x := x) n] with k hk hdet hz
  change x.F.wave n ((balanceTotalClockSpectrum x R).P (balanceEmptyEnergyWindow c R)ᶜ a) k =
    x.F.wave n 0 k
  rw [hz]
  funext j
  rw [hk]
  by_cases hv : x.F.wave n a k j = 0
  · simp [hv]
  have hb := carrierE_bounds c R k j
  have hmem : ((freeTotal c.hbar k).1, (carrierE c R k j, carrierP c R k j)) ∈
      balanceEmptyEnergyWindow c R := by
    exact ⟨hb.1, hb.2, (total_div_mass c k).trans_le (hdet j hv).2.1⟩
  exact ite_eq_right (not_not_intro hmem)

/-- The detector's total number cap is also an exact annihilation by the rejected event. -/
theorem balanceAtom_numberCap (s : Live B) (m : ℕ) :
    x.F.number.P (Ioi (R^5)) * balanceAtom N R s m = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let a := balanceAtom N R s m v
  have hd := (((balanceKeep_window N R s).2 a).mp (kept_atom N R s m v)).2
  change x.F.number.P (Ioi (R^5)) a = 0
  apply (clockFockSectors x).ext
  intro n
  filter_upwards [x.F.count _ measurableSet_Ioi n a, hd n, wave_zero (x := x) n] with k hk hdet hz
  change x.F.wave n (x.F.number.P (Ioi (R^5)) a) k = x.F.wave n 0 k
  rw [hk, hz]
  by_cases hn : (n : ℝ) ∈ Ioi (R^5)
  · rw [ite_eq_left hn]
    funext j
    by_contra h
    exact (not_lt_of_ge (hdet j h).1) hn
  · exact ite_eq_right hn

variable (beforeSpace : Submodule ℂ x.H.E) (hclosed : IsClosed (beforeSpace : Set x.H.E))
  (hbefore : ∀ s m, priceWindow R s (T.atKey s) m → beforeSpace ⟂ balanceAtomSpace N R s m)

/-- The actual polygon empty projection has both caps, by its strong sum of detector atoms. -/
theorem balancePolygon_emptyCaps :
    let A := balanceRangesFromPolygon N R beforeSpace hclosed hbefore
    ((balanceTotalClockSpectrum x R).P (balanceEmptyEnergyWindow c R)ᶜ * A.empty = 0) ∧
      x.F.number.P (Ioi (R^5)) * A.empty = 0 := by
  let A := balanceRangesFromPolygon N R beforeSpace hclosed hbefore
  exact ⟨A.annihilate_empty_of_atoms _ (fun s => balanceAtom_emptyEnergyWindow N R s 0),
    A.annihilate_empty_of_atoms _ (fun s => balanceAtom_numberCap N R s 0)⟩

/-- The original physical number and total-energy spectra satisfy their detector caps
on the actual polygon empty range. -/
theorem balancePolygon_physicalCaps :
    let A := balanceRangesFromPolygon N R beforeSpace hclosed hbefore
    (x.F.energy.P {e | R^5 < e / c.mass} * A.empty = 0) ∧
      x.F.number.P (Ioi (R^5)) * A.empty = 0 :=
  let A := balanceRangesFromPolygon N R beforeSpace hclosed hbefore
  let hc := balancePolygon_emptyCaps N R beforeSpace hclosed hbefore
  ⟨A.balanceEmptyPrice_totalCap hc.1, hc.2⟩

/-- The actual polygon price bounds require reduction only on the admitted
level-zero atoms. -/
theorem balancePolygon_emptyPrice_read (hR : 0 ≤ R)
    (hcut : ∀ s, priceWindow R s (T.atKey s) 0 → ∀ S, MeasurableSet S →
      Commute (balanceAtom N R s 0) ((balanceTotalClockSpectrum x R).P S)) :
    let A := balanceRangesFromPolygon N R beforeSpace hclosed hbefore
    projectBetween (A.balanceEmptyPrice R) A.after (R^5) := by
  let A := balanceRangesFromPolygon N R beforeSpace hclosed hbefore
  apply A.balanceEmptyPrice_read hR
  intro s S hS
  change Commute (balanceAtom N R s 0) ((balanceTotalClockSpectrum x R).P S)
  by_cases hs : priceWindow R s (T.atKey s) 0
  · exact hcut s hs S hS
  · rw [balanceAtom_rejected N R s 0 hs]
    exact Commute.zero_left _

/-- The canonical empty-output identity for the actual polygon ranges. -/
theorem balancePolygon_onEmpty (hR : 0 ≤ R) (v : x.H.E) :
    let A := balanceRangesFromPolygon N R beforeSpace hclosed hbefore
    A.empty v = v →
      (A.balanceEmptyPrice R + A.balanceClockPrice (balanceClockSpectrum x R) R) v =
        x.F.energy.bounded (fun y => (↑(min (R^5) (max 0 (y / c.mass))) : ℂ)) v :=
  fun hv => BalanceRanges.balanceEmptyPrice_onEmpty _ hR
    (balancePolygon_emptyCaps N R beforeSpace hclosed hbefore).1 v hv

end Polygon

end QG.Scalar.Evaporation
