import QG.Scalar.Scattering.Collision.Occupation.PairEnergyPairing
import QG.Scalar.Scattering.Collision.Occupation.Triple

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

variable {c : Constants} {x : Realized c}

private theorem modes_integral_split {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {n : ℕ} {f : Modes n × Z → ℂ} (hf : Integrable f ((dm n).prod μ)) :
    (∫ z, f z ∂(dm n).prod μ) = ∑ b : Spins n,
      ∫ k : Shell n, ∫ z, f ((k, b), z) ∂μ := by
  let V := (volume : Measure (Shell n))
  let B := (Measure.count : Measure (Spins n))
  let e : (Spins n × (Shell n × Z)) ≃ᵐ (Modes n × Z) :=
    (MeasurableEquiv.prodAssoc.symm).trans ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl Z))
  have he : MeasurePreserving e (B.prod (V.prod μ)) ((dm n).prod μ) :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id μ)).comp
      (measurePreserving_prodAssoc B V μ).symm
  have hfe := (he.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← he.integral_comp' f]
  change (∫ x, (f ∘ e) x ∂B.prod (V.prod μ)) = _
  rw [integral_prod _ hfe, integral_count]
  have hi := (integrable_prod_iff hfe.aestronglyMeasurable).mp hfe
  apply Finset.sum_congr rfl
  intro b _
  have hb := Measure.ae_count_iff.mp hi.1 b
  exact integral_prod _ hb


private theorem pair_lift_prefactor (n : ℕ) :
    Real.sqrt (((2+n).factorial : ℝ) * (2+n).factorial) /
      (n.factorial * Real.sqrt ((2:ℕ).factorial * (2:ℕ).factorial : ℝ)) =
        ((((2+n).factorial : ℝ) / n.factorial) / 2) := by
  rw [← pow_two, Real.sqrt_sq (by positivity), show (((2:ℕ).factorial : ℝ) *
    (2:ℕ).factorial) = (2:ℝ)^2 by norm_num [Nat.factorial], Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

private theorem mul_pair_energy_norms {F C E L R B U V : ℝ}
    (hF : 0 ≤ F) (hC : 0 ≤ C) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : F * L ≤ B * U^2) (hR : F * R ≤ B * V^2) :
    F / 2 * (Real.sqrt (C * L) * Real.sqrt (E * R)) ≤
      Real.sqrt C * Real.sqrt E * (B/2) * U * V := by
  have hF₂ : (Real.sqrt F)^2 = F := Real.sq_sqrt hF
  calc
    _ = (Real.sqrt C * Real.sqrt E / 2) *
        (Real.sqrt (F * L) * Real.sqrt (F * R)) := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hE, Real.sqrt_mul hF, Real.sqrt_mul hF]
      calc
        _ = (Real.sqrt F)^2 / 2 * (Real.sqrt C * Real.sqrt L * (Real.sqrt E * Real.sqrt R)) := by
          rw [hF₂]
        _ = _ := by ring
    _ ≤ (Real.sqrt C * Real.sqrt E / 2) *
        (Real.sqrt (B * U^2) * Real.sqrt (B * V^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hR)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by
      rw [Real.sqrt_mul hB, Real.sqrt_mul hB, Real.sqrt_sq hU, Real.sqrt_sq hV]
      calc
        _ = Real.sqrt C * Real.sqrt E * ((Real.sqrt B)^2/2) * U * V := by ring
        _ = _ := by rw [Real.sq_sqrt hB]

/-- The sum of the geometric means of the Cartesian Schur constants
controls the full spin contraction. -/
def pairEnergySchurConstant (C E : Spins 2 → Spins 2 → ℝ) : ℝ :=
  ∑ i : Spins 2, ∑ j : Spins 2,
    Real.sqrt (ENNReal.ofReal (C i j)).toReal * Real.sqrt (ENNReal.ofReal (E i j)).toReal

theorem pairEnergySchurConstant_nonneg (C E : Spins 2 → Spins 2 → ℝ) :
    0 ≤ pairEnergySchurConstant C E := by
  unfold pairEnergySchurConstant
  positivity

theorem pairEnergySchurConstant_uniform {B : ℝ} (hB : 0 ≤ B) :
    pairEnergySchurConstant (fun _ _ => B) (fun _ _ => B) =
      (Fintype.card (Spins 2) : ℝ)^2 * B := by
  simp [pairEnergySchurConstant, ENNReal.toReal_ofReal hB, Real.mul_self_sqrt hB,
    Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]

/-- The fixed-spectator pair bound retains the actual constants in
both energy-normalized Cartesian Schur marginals. -/
theorem pair_energy_fixed_spectator_bound (p : Packets x) (M : KernelRS 2 2)
    (hm : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j))
    {D : ℝ} (hD : 0 ≤ D) (C E : Spins 2 → Spins 2 → ℝ)
    (hMarg : ∀ i j, ShellWeightedMarginalAt p (pairEnergyNormalizedKernel M) D i j (C i j) (E i j)) :
    ∀ (N : BlockLaw), N 2 2 = M →
      ∀ n (u v : x.H.E), boundedEnergy x D u → boundedEnergy x D v →
        ‖lifted p N 2 2 n u v‖ ≤ pairEnergySchurConstant C E * D * ((n+1 : ℕ) : ℝ) *
          ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((2+n : ℕ) : ℝ)} v‖ := by
  let Kij (i j : Spins 2) := Real.sqrt (ENNReal.ofReal (C i j)).toReal *
    Real.sqrt (ENNReal.ofReal (E i j)).toReal
  let K := pairEnergySchurConstant C E
  intro N hN n u v hu hv
  let ρ := p.measure 2 2
  have : SigmaFinite ρ := conservation_sigmaFinite (p.coarea 2 2 (by decide) (by decide))
  let μ := (dm n).prod ρ
  let F := ((2+n).factorial : ℝ) / n.factorial
  let T := ((n+1 : ℕ) : ℝ)
  let B := 2 * T * D
  let U := ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖
  let V := ‖x.F.number.P {((2+n : ℕ) : ℝ)} v‖
  have hF : 0 ≤ F := by unfold F; positivity
  have hB : 0 ≤ B := by unfold B T; positivity
  have hentry (i j : Spins 2) :
      Integrable (pairPacketEntry M (n := n) u v i j) μ ∧
      F / 2 * ‖∫ z, pairPacketEntry M (n := n) u v i j z ∂μ‖ ≤ Kij i j * D * T * U * V := by
    obtain ⟨hi, hh⟩ := pair_energy_entry_bound p M hm u v hu hv i j (hMarg i j).1 (hMarg i j).2
    refine ⟨hi, ?_⟩
    let L := ∫ z, ‖pairEnergyWave c (x.F.wave (2+n) u) z‖^2 ∂(dm n).prod (dm 2)
    let R := ∫ z, ‖pairEnergyWave c (x.F.wave (2+n) v) z‖^2 ∂(dm n).prod (dm 2)
    have hlu : F * L ≤ B * U^2 := by
      have hh := pairEnergyWave_sq_bound n u hu
      rw [sectorInner_projected] at hh
      exact hh
    have hrv : F * R ≤ B * V^2 := by
      have hh := pairEnergyWave_sq_bound n v hv
      rw [sectorInner_projected] at hh
      exact hh
    calc
      _ ≤ F / 2 * (Real.sqrt ((ENNReal.ofReal (C i j)).toReal * L) *
          Real.sqrt ((ENNReal.ofReal (E i j)).toReal * R)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ Kij i j * (B/2) * U * V := mul_pair_energy_norms hF ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg hB (by unfold U; positivity) (by unfold V; positivity) hlu hrv
      _ = _ := by unfold B; ring
  let f (z : Modes n × (Shell 2 × Shell 2)) :=
    ∑ i : Spins 2, ∑ j : Spins 2, pairPacketEntry M (n := n) u v i j z
  have hf : Integrable f μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hentry i j).1
  have hsum :
      (∑ b : Spins n, ∫ k, ∫ z, contraction (N 2 2)
          (spectator x u k b) (spectator x v k b) z ∂p.measure 2 2) =
        ∑ i : Spins 2, ∑ j : Spins 2, ∫ z, pairPacketEntry M (n := n) u v i j z ∂μ := by
    rw [hN]
    change (∑ b : Spins n, ∫ k : Shell n, ∫ z, f ((k, b), z) ∂ρ) = _
    rw [← modes_integral_split hf]
    exact (integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hentry i j).1).trans
        (Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => (hentry i j).1)
  rw [lifted, ite_eq_left (by decide : 2 ≤ 2 ∧ 2 ≤ 2), hsum, pair_lift_prefactor]
  change ‖((F/2 : ℝ) : ℂ) * ∑ i : Spins 2, ∑ j : Spins 2, ∫ z,
    pairPacketEntry M (n := n) u v i j z ∂μ‖ ≤ K * D * T * U * V
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ F / 2 * ∑ i : Spins 2, ∑ j : Spins 2, ‖∫ z, pairPacketEntry M (n := n) u v i j z ∂μ‖ := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
      exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ i : Spins 2, ∑ j : Spins 2, Kij i j * D * T * U * V := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hentry i j).2
    _ = _ := by simp only [← Finset.sum_mul, Kij, K, pairEnergySchurConstant]

/-- The normalized two-body Schur estimate yields the fixed-spectator
matrix-element bound with the two exact diagonal sector norms. -/
theorem exists_pair_energy_fixed_spectator_bound (p : Packets x) (M : KernelRS 2 2)
    (hm : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j))
    {D : ℝ} (hD : 0 ≤ D) (hSchur : PairFibreSchurBound (pairEnergyNormalizedKernel M) D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : BlockLaw), N 2 2 = M →
      ∀ n (u v : x.H.E), boundedEnergy x D u → boundedEnergy x D v →
        ‖lifted p N 2 2 n u v‖ ≤ K * D * ((n+1 : ℕ) : ℝ) *
          ‖x.F.number.P {((2+n : ℕ) : ℝ)} u‖ * ‖x.F.number.P {((2+n : ℕ) : ℝ)} v‖ := by
  have hMarg := pairWeightedMarginals_of_fibreSchur p (pairEnergyNormalizedKernel M)
    (measurable_pairEnergyNormalizedKernel hm) hSchur
  choose C E hCE using hMarg
  exact ⟨_, pairEnergySchurConstant_nonneg C E,
    pair_energy_fixed_spectator_bound p M hm hD C E hCE⟩

end QG.Scalar.Scattering
