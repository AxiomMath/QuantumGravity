import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
import QG.Boson.Removal.Quadratic
import QG.Boson.DyadicBound

/-! Degree-two normal forms on the unweighted shifted particle number graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral Boson.Removal

open private coherentInputs coherent_inputs_dense config_total from QG.Boson.Removal.Extension
open private raw_inverse_ae from QG.Boson.Removal.GraphBounds
open private one_mode_pair dm_zero_probability modeProd_zero from QG.Boson.Removal.Linear
open private phasedPlane phasedPlane_eval legValue from QG.Boson.Removal.Pair
open private realPlane_memLp from QG.Boson.Removal.Pair.Plane
open private firstLeg_mem_bound from QG.Boson.PlaneSquare
open private integral_firstLeg from QG.Boson.Removal.Spin
open private spin spinDifference spinDifference_sum from QG.Boson.Removal.Quadratic

variable {c : Constants} {H : Hilbert} (S : Sectors H)

private theorem number_nonneg : (S.fock c.hbar).number.nonnegative := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_eq_zero (S.fock c.hbar)
  intro n
  filter_upwards [ShellObservable.number.spectral_event S _ measurableSet_Iio n v] with k hk
  have hNot : (ShellObservable.number.value n k) ∉ Iio (0 : ℝ) := by
    change ¬ (n : ℝ) < 0
    exact not_lt.mpr (Nat.cast_nonneg n)
  exact hk.trans (ite_eq_right hNot)

private theorem number_power_core : S.AnnularCore c.hbar ((S.fock c.hbar).number.power 1) := by
  let N := (S.fock c.hbar).number
  let r (n : ℕ) : Shell n → ℂ := fun _ => Complex.ofReal (1 + (n : ℝ))
  have hMeas (n : ℕ) : Measurable (r n) := measurable_const
  have hPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Shell n) : r n (k ∘ σ) = r n k := rfl
  have hBound (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n (k : Shell n),
      (∀ j, ‖k j‖ ≤ R) → ‖r n k‖ ≤ C^(n+1) := by
    refine ⟨2, by norm_num, fun n k _ => ?_⟩
    rw [show r n k = Complex.ofReal (1 + (n : ℝ)) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hn : 1 + n ≤ 2^(n+1) := calc
      1 + n = n + 1 := Nat.add_comm _ _
      _ ≤ 2^(n+1) := (n+1).lt_two_pow_self.le
    exact_mod_cast hn
  have hGraph (v w : H.E) : Graph (N.power 1) v w ↔
      ∀ n, ∀ᵐ k ∂volume, S.wave n w k = r n k • S.wave n v k := by
    rw [Spectrum.power, S.number_graph (by fun_prop)]
    simp [r]
  refine ⟨Submodule.span_le.mpr ?_, PowerCore.graph_approx S c.quantum _ r hMeas hPerm hBound hGraph⟩
  rintro _ ⟨z, hz, rfl⟩
  exact PowerCore.expVec_mem_domain S c.quantum _ r hMeas hPerm hBound hGraph hz

private theorem number_inverse_waves : InverseWaves S (fun _ => 1)
    (graphInverse (S.fock c.hbar).number) := by
  intro m n v
  let N := (S.fock c.hbar).number
  have hv : Graph (N.power m) (graphInverse N m v) v :=
    (graphInverse_iff (number_nonneg (c := c) S) m _ _).mpr rfl
  have hh := (S.number_graph (hbar := c.hbar)
    (f := fun a => (((1+a)^(m:ℝ) : ℝ) : ℂ)) (by fun_prop) _ _).mp hv n
  filter_upwards [hh] with k hk
  have hpos : 0 < 1 + (n : ℝ) := by positivity
  rw [Real.rpow_natCast] at hk
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hk, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hpos.ne'))]

private theorem normalized_kernel_weight {d e n : ℕ} (hde : d + e ≤ 2)
    (a : Modes d) (b : Modes e) (p : Modes n) :
    ((1 + ((e+n : ℕ) : ℝ))⁻¹) ≤
      Removal.weight (fun _ => 1) a p * Removal.weight (fun _ => 1) b p := by
  have hp : 1 ≤ 1 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hpos : 0 < 1 + (n : ℝ) := by positivity
  unfold Removal.weight J
  simp only [min_self, Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_div, ← Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg (by positivity) _)),
    ← mul_inv, ← pow_add]
  have hinv : ((1 + (n : ℝ)) ^ 2)⁻¹ ≤ ((1 + (n : ℝ)) ^ (d+e))⁻¹ :=
    inv_anti₀ (pow_pos hpos _) (pow_le_pow_right₀ hp hde)
  have hSqrt := Real.sqrt_le_sqrt hinv
  rw [Real.sqrt_inv, Real.sqrt_sq hpos.le] at hSqrt
  refine (inv_anti₀ hpos ?_).trans hSqrt
  push_cast
  linarith [show 0 ≤ (e : ℝ) from Nat.cast_nonneg e]

private theorem normal_bounded_on_number {d e : ℕ} (hde : d+e ≤ 2)
    {K : Modes d × Modes e → ℂ} (hK : MemLp K 2 ((dm d).prod (dm e))) :
    ∃ T : Op H, ∀ v w, ⟪v, T w⟫_ℂ =
      normal S K v (graphInverse (S.fock c.hbar).number 1 w) := by
  let M : Removal.Kernel d e := fun n p => K p.1 * (Complex.ofReal (1+((e+n : ℕ) : ℝ)))⁻¹
  have hM (n : ℕ) : AEStronglyMeasurable (M n) (((dm d).prod (dm e)).prod (dm n)) :=
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν := dm n))).mul_const _
  have hB (n : ℕ) : ∀ᵐ p ∂((dm d).prod (dm e)).prod (dm n),
      ‖M n p‖ ≤ ‖K p.1‖ * Removal.weight (fun _ => 1) p.1.1 p.2 * Removal.weight (fun _ => 1) p.1.2 p.2 := by
    refine ae_of_all _ fun p => ?_
    dsimp only [M]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (normalized_kernel_weight hde _ _ _) (norm_nonneg _)
  obtain ⟨T, _, hT⟩ := bounded_form S (by omega : d ≤ 2) (by omega : e ≤ 2)
    (fun _ => zero_le_one) measurable_const hK hM hB
  refine ⟨T, fun v w => ?_⟩
  rw [hT]
  unfold Removal.form normal
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [(triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).ae
    (raw_inverse_ae (number_inverse_waves (c := c) S) 1 e n w)] with p hp
  simp only [entry, M, hp, pow_one, J, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  ring

private theorem pair_symbols_bare (a b : Component) (L : MomentumPair → ℂ)
    (hL : MemLp L 2 volume) :
    ∃ (K20 : Modes 2 × Modes 0 → ℂ) (K11 : Modes 1 × Modes 1 → ℂ)
      (K02 : Modes 0 × Modes 2 → ℂ),
      MemLp K20 2 ((dm 2).prod (dm 0)) ∧ MemLp K11 2 ((dm 1).prod (dm 1)) ∧
      MemLp K02 2 ((dm 0).prod (dm 2)) ∧ ∀ u v : realFrameSpace,
        symbol K20 (configuration u) (configuration v) =
          ((∫ p, L p * frameRep u p.1 a * frameRep u p.2 b).re : ℂ) ∧
        symbol K11 (configuration u) (configuration v) =
          ((∫ p, L p * frameRep u p.1 a * frameRep v p.2 b).re : ℂ) ∧
        symbol K02 (configuration u) (configuration v) =
          ((∫ p, L p * frameRep v p.1 a * frameRep v p.2 b).re : ℂ) := by
  have hmem (r s : Bool) : MemLp (phasedPlane r s a b L) 2 volume :=
    (((realPlane_memLp hL).comp_measurePreserving (reflectPair_preserving r s)).mul_const _).mul_const _
  refine ⟨pairLift rfl a b (phasedPlane true true a b L),
    pairLift rfl a b (phasedPlane true false a b L),
    pairLift rfl a b (phasedPlane false false a b L),
    pairLift_memLp rfl a b (hmem true true), pairLift_memLp rfl a b (hmem true false),
    pairLift_memLp rfl a b (hmem false false), fun u v => ?_⟩
  constructor
  · simp_rw [symbol_pairLift, pairJoin_symm_20]
    simpa [legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval true true a b hL u u
  constructor
  · simp_rw [symbol_pairLift, pairJoin_symm_11]
    simpa [legValue, modeProd, Fin.prod_univ_one] using phasedPlane_eval true false a b hL u v
  · simp_rw [symbol_pairLift, pairJoin_symm_02]
    simpa [legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval false false a b hL v v

private def NumberSymbol (c : Constants) (F : realFrameSpace → realFrameSpace → ℂ) : Prop :=
  ∃ T : Op H, ∀ u v w, graphInverse (S.fock c.hbar).number 1 w = S.expVec (configuration v) →
    ⟪S.expVec (configuration u), T w⟫_ℂ =
      F u v * Complex.exp (pairAmp (configuration u) (configuration v))

private theorem kernel_numberSymbol {d e : ℕ} (hde : d+e ≤ 2)
    {K : Modes d × Modes e → ℂ} (hK : MemLp K 2 ((dm d).prod (dm e))) :
    NumberSymbol S c (fun u v => symbol K (configuration u) (configuration v)) := by
  obtain ⟨T, hT⟩ := normal_bounded_on_number (c := c) S hde hK
  refine ⟨T, fun u v w hEq => ?_⟩
  rw [hT, hEq, normal_coherent S hK (config_valid u) (config_valid v)]
  rfl

private theorem NumberSymbol.add {F G : realFrameSpace → realFrameSpace → ℂ}
    (hF : NumberSymbol S c F) (hG : NumberSymbol S c G) :
    NumberSymbol S c (fun u v => F u v + G u v) := by
  obtain ⟨T,hT⟩ := hF
  obtain ⟨U,hU⟩ := hG
  exact ⟨T+U, fun u v w hw => by rw [add_apply, inner_add_right,
    hT u v w hw, hU u v w hw, add_mul]⟩

private theorem NumberSymbol.smul {F : realFrameSpace → realFrameSpace → ℂ}
    (hF : NumberSymbol S c F) (z : ℂ) : NumberSymbol S c (fun u v => z * F u v) := by
  obtain ⟨T,hT⟩ := hF
  exact ⟨z • T, fun u v w hw => by rw [smul_apply, inner_smul_right,
    hT u v w hw, mul_assoc]⟩

private theorem numberSymbol_sum {ι : Type*} [Fintype ι]
    (F : ι → realFrameSpace → realFrameSpace → ℂ) (h : ∀ i, NumberSymbol S c (F i)) :
    NumberSymbol S c (fun u v => ∑ i, F i u v) := by
  classical
  have hs (A : Finset ι) : NumberSymbol S c (fun u v => ∑ i ∈ A, F i u v) := by
    induction A using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i A hi ih => simpa only [Finset.sum_insert hi] using (h i).add S ih
  exact hs Finset.univ

private theorem linear_numberSymbol {f : Amp} (hf : Amplitude f) :
    NumberSymbol S c (fun u v => -Complex.I *
      (pairAmp (configuration u) f - pairAmp f (configuration v))) := by
  let _ := dm_zero_probability
  let K10 (p : Modes 1 × Modes 0) : ℂ := modeProd f p.1
  let K01 (p : Modes 0 × Modes 1) : ℂ := conj (modeProd f p.2)
  have h10 : MemLp K10 2 ((dm 1).prod (dm 0)) :=
    (modeProd_memLp hf).comp_measurePreserving measurePreserving_fst
  have h01 : MemLp K01 2 ((dm 0).prod (dm 1)) :=
    (modeProd_memLp hf).star.comp_measurePreserving measurePreserving_snd
  have hK10 (u v : realFrameSpace) : symbol K10 (configuration u) (configuration v) =
      pairAmp (configuration u) f := by
    unfold symbol
    simp only [K10, modeProd_zero, mul_one]
    rw [integral_fun_fst (fun k : Modes 1 => modeProd f k * conj (modeProd (configuration u) k)),
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, ← one_mode_pair (config_valid u) hf]
    apply integral_congr_ae
    exact ae_of_all _ fun p => mul_comm _ _
  have hK01 (u v : realFrameSpace) : symbol K01 (configuration u) (configuration v) =
      pairAmp f (configuration v) := by
    unfold symbol
    simp only [K01, modeProd_zero, map_one, mul_one]
    rw [integral_fun_snd (fun k : Modes 1 => conj (modeProd f k) * modeProd (configuration v) k),
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, one_mode_pair hf (config_valid v)]
  have h₁ := kernel_numberSymbol (c := c) S (by decide : 1+0≤2) h10
  have h₂ := kernel_numberSymbol (c := c) S (by decide : 0+1≤2) h01
  convert (h₁.smul S (-Complex.I)).add S (h₂.smul S Complex.I) using 1
  funext u v
  rw [hK10,hK01]
  ring

private theorem quadratic_numberSymbol (a : Shear c) (f : Amp) :
    NumberSymbol S c (fun u v => (3/(c.hbar : ℂ)) * a.A (shift f) (v-u) (v-u)) := by
  have hSpin (i : Spins 3) : NumberSymbol S c (spinDifference a f i) := by
    let K (k : Shell 3) := a.K k i
    let g := frameRep (shift f)
    let L := firstLeg (i 0) K g
    have hL : MemLp L 2 volume :=
      (firstLeg_mem_bound (i 0) (a.measurable i) ((shellMajorant_mem a.cut.first).const_mul a.C)
        (fun k => a.bound k i 1) (frameRep_real (shift f)).1).1
    obtain ⟨K20,K11,K02,h20,h11,h02,hCoeff⟩ := pair_symbols_bare (i 1) (i 2) L hL
    have h₂₀ := kernel_numberSymbol (c := c) S (by decide : 2+0≤2) h20
    have h₁₁ := kernel_numberSymbol (c := c) S (by decide : 1+1≤2) h11
    have h₀₂ := kernel_numberSymbol (c := c) S (by decide : 0+2≤2) h02
    convert (h₂₀.add S (h₁₁.smul S (-2))).add S h₀₂ using 1
    funext u v
    obtain ⟨h₀,h₁,h₂⟩ := hCoeff u v
    simp only [h₀,h₁,h₂, L, integral_firstLeg, spinDifference, spin, K, g]
  have hs := numberSymbol_sum (c := c) S _ hSpin
  convert hs.smul S (3/(c.hbar : ℂ)) using 1
  funext u v
  rw [spinDifference_sum]

/-- The cut generator acts on the entire shifted first number graph using only the bare amplitude. -/
theorem cut_graph_of_first_number (a : Shear c) (b : WhiteBasis) {f : Amp} (hf : Amplitude f)
    {v z : H.E} (hz : Graph ((S.fock c.hbar).number.power 1) v z) :
    ∃ y, Graph ((Fields.generators a S b f).1.operator) v y := by
  let N := (S.fock c.hbar).number
  let D := (Fields.generators a S b f).1
  have hSymbol : NumberSymbol S c (a.symbol f) :=
    (linear_numberSymbol (c := c) S hf).add S (quadratic_numberSymbol S a f)
  obtain ⟨T, hT⟩ := hSymbol
  let V := D.operator.graph.comap ((graphInverse N 1).prod T).toLinearMap
  have hClosed : IsClosed (V : Set H.E) :=
    (multClosed D freqMeas).preimage ((graphInverse N 1).prod T).continuous
  have hSpan : Submodule.span ℂ (coherentInputs S N) ≤ V := by
    apply Submodule.span_le.mpr
    rintro w ⟨u, hu⟩
    obtain ⟨y, hy, hCoeff⟩ := Fields.cut_graph a S b hf (Fields.generators_spec a S b hf).1 u
    have hEq : T w = y := eqByTotal (config_total S) fun r =>
      (hT r u w hu).trans (hCoeff r).symm
    change (graphInverse N 1 w, T w) ∈ D.operator.graph
    rw [hu, hEq]
    exact graphMem.mp hy
  have hZ : z ∈ V := (hClosed.closure_subset_iff.mpr hSpan)
    (coherent_inputs_dense c.quantum (number_nonneg (c := c) S) (number_power_core (c := c) S) z)
  have hV : v = graphInverse N 1 z := (graphInverse_iff (number_nonneg (c := c) S) 1 _ _).mp
    (by simpa only [Nat.cast_one] using hz)
  exact ⟨T z, hV.symm ▸ graphMem.mpr hZ⟩

end QG.Scalar.Laboratory
