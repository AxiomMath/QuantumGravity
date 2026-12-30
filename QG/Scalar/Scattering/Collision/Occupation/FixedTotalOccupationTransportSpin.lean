import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationChart

/-! Spin transport and nondegeneracy of the conditional occupation measures. -/

noncomputable section
open MeasureTheory Measure Set Filter
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

private theorem measurableSet_occupation_nonzero (n : ℕ) :
    MeasurableSet {q : Shell (2+n) | ∀ i, q i ≠ 0} := by
  suffices h : MeasurableSet (⋂ i : Fin (2+n), {q : Shell (2+n) | q i ≠ 0}) by
    simpa only [Set.ofPred_forall] using h
  exact MeasurableSet.iInter fun i => ((measurable_pi_apply i) (measurableSet_singleton 0)).compl

/-- The conditional occupation measure does not charge a zero-momentum leg. -/
theorem ae_occupationFibreMeasure_legs_ne_zero (n : ℕ) (P : Four) :
    ∀ᵐ q ∂occupationFibreMeasure n P, ∀ i, q i ≠ 0 := by
  induction n generalizing P with
  | zero =>
    by_cases hP : P ∈ futureCone
    · simp only [occupationFibreMeasure, hP, ite_true]
      have hm : Measurable (boostedRestPair P) := by
        change Measurable ((fun z : Four × Angle => boostedRestPair z.1 z.2) ∘
          (fun a : Angle => (P, a)))
        exact measurable_boostedRestPair.comp (measurable_prodMk_left (x := P))
      apply (ae_map_iff (μ := phaseTwo) (p := fun q : Shell 2 => ∀ i, q i ≠ 0)
        hm.aemeasurable (measurableSet_occupation_nonzero 0)).mpr
      apply ae_of_all
      intro u i
      have hu : ‖u.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
      have hu₀ : u.val ≠ 0 := by intro h; simp [h] at hu
      apply momentum_ne_zero (pairBoost P hP)
      have hmass := invariantMass_pos_of_future P hP
      fin_cases i <;> apply smul_ne_zero _ hu₀ <;> linarith
    · simp [occupationFibreMeasure, hP]
  | succ n ih =>
    let S : Set (Shell (2+n+1)) := {q | ∀ i, q i ≠ 0}ᶜ
    have hS : MeasurableSet S := (measurableSet_occupation_nonzero (n+1)).compl
    let F : Shell (2+n+1) → ℝ≥0∞ := S.indicator 1
    have hF : Measurable F := measurable_one.indicator hS
    rw [ae_iff]
    change occupationFibreMeasure (n+1) P S = 0
    rw [← lintegral_indicator_one hS]
    change (∫⁻ p, F p ∂occupationFibreMeasure (n+1) P) = 0
    rw [lintegral_occupationFibreMeasure (n+1) P hF]
    change (∫⁻ k, occupationFibreIntegral n (P - nullVec k) (fun p => F (Fin.snoc p k))
      ∂occupationLegMeasure) = 0
    rw [← lintegral_zero (μ := occupationLegMeasure)]
    apply lintegral_congr_ae
    have hk₀ : ∀ᵐ k ∂occupationLegMeasure, k ≠ 0 :=
      ae_momentum_ne_zero.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [hk₀] with k hk
    have hsnoc : Measurable (fun p : Shell (2+n) => (Fin.snoc p k : Shell (2+n+1))) :=
      (measurable_shell_snoc _).comp (measurable_id.prodMk measurable_const)
    have hFs : Measurable (fun p : Shell (2+n) => F (Fin.snoc p k)) := hF.comp hsnoc
    rw [← lintegral_occupationFibreMeasure n (P - nullVec k) hFs]
    rw [← lintegral_zero (μ := occupationFibreMeasure n (P - nullVec k))]
    apply lintegral_congr_ae
    filter_upwards [ih (P - nullVec k)] with q hq
    let w : Shell (2+n+1) := Fin.snoc q k
    have hqk (i : Fin (2+n+1)) : w i ≠ 0 := by
      cases i using Fin.lastCases
      · simpa only [w, Fin.snoc_last] using hk
      · simpa only [w, Fin.snoc_castSucc] using hq _
    exact indicator_of_notMem (show w ∉ S from fun h => h hqk) _

theorem quasiMeasurePreserving_fixedTotalShellEquiv_symm (n : ℕ) (P : Four)
    (hP : P ∈ futureCone) : QuasiMeasurePreserving (fixedTotalShellEquiv n P hP).symm
      (occupationFibreMeasure n P) (occupationRestMeasure n) := by
  let e := fixedTotalShellEquiv n P hP
  refine ⟨e.symm.measurable, ?_⟩
  rw [show Measure.map e.symm (occupationFibreMeasure n P) =
      ENNReal.ofReal (invariantMass P ^ (2*n)) • occupationRestMeasure n from
    ((measurePreserving_fixedTotalShellEquiv n P hP).symm e).map_eq]
  intro s hs
  simp [Measure.smul_apply, hs]

private theorem measurable_occupationScreenTransport (L : Lorentz) (a b : Axis) :
    Measurable (fun k : Space3 => screenTransport L.L k a b) := by
  let u (k : Space3) := axis a - (k a / ‖k‖^2) • k
  have hu : Measurable u := measurable_const.sub
    ((((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) a).measurable).div
      (continuous_norm.measurable.pow_const 2)).smul measurable_id)
  have hL : Measurable L.L := L.L.toContinuousLinearEquiv.continuous.measurable
  have hB : Measurable (fun k => L.L (0, u k)) := hL.comp (measurable_const.prodMk hu)
  have hK : Measurable (fun k : Space3 => L.L (nullVec k)) :=
    hL.comp (continuous_norm.measurable.prodMk measurable_id)
  exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) b).measurable.comp
    (hB.snd.sub ((hB.fst.div hK.fst).smul hK.snd))

private theorem measurable_occupationTransport {X : Type*} [MeasurableSpace X]
    {n : ℕ} (L : Lorentz) {q : X → Shell n} (hq : Measurable q)
    {v : X → Spins n → ℂ} (hv : ∀ i, Measurable (fun x => v x i)) (i : Spins n) :
    Measurable (fun x => transport L.L (q x) (v x) i) := by
  unfold transport
  apply Finset.measurable_sum
  intro j _
  refine Measurable.mul ?_ (hv j)
  apply Finset.measurable_prod
  intro l _
  have hleg : Measurable (fun x => q x l) := (measurable_pi_apply l).comp hq
  rcases j l with ⟨a, b⟩ | ⟨⟩ <;> rcases i l with ⟨d, e⟩ | ⟨⟩ <;>
    simp only [componentTransport, measurable_const]
  exact Complex.continuous_ofReal.measurable.comp
    (((measurable_occupationScreenTransport L a d).comp hleg).mul
      ((measurable_occupationScreenTransport L b e).comp hleg))

private theorem occupationTransport_add (L : Lorentz) {n : ℕ} (p : Shell n)
    (v w : Spins n → ℂ) : transport L.L p (v+w) = transport L.L p v + transport L.L p w := by
  funext i
  simp only [transport, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem occupationTransport_smul (L : Lorentz) {n : ℕ} (p : Shell n)
    (a : ℂ) (v : Spins n → ℂ) : transport L.L p (a • v) = a • transport L.L p v := by
  funext i
  simp only [transport, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end QG.Scalar.Scattering
