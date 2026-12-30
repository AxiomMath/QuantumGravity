import QG.Scalar.Fields.Returns.Closing.RareReturnClosingVacuumTaylor
import QG.Scalar.Measurements.Area.Focusing.AreaSourceNumberForms

/-! Norm restoration by the uncut coherent displacement. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields Boson.Removal
open private single_coherent_pair from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
open private number_nonneg number_power_core number_inverse_waves normalized_kernel_weight
  from QG.Scalar.Measurements.Area.Focusing.AreaSourceNumberForms
open private one_mode_pair one_mode_norm_sq dm_zero_probability modeProd_zero
  from QG.Boson.Removal.Linear
open private raw_inverse_ae from QG.Boson.Removal.GraphBounds
open private coherentInputs coherent_inputs_dense config_total from QG.Boson.Removal.Extension

variable {H : Hilbert}

private theorem softRestore_vacuum (S : Sectors H) {g : Amp} (hg : Amplitude g)
    {v : H.E} (hv : S.wave 1 v =ᵐ[volume] rareSingleSector g)
    (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖S.displacement (s • g) S.vac - (S.vac + (s : ℂ) • v)‖ ≤ (normAmp g)^2*s^2 := by
  let x := (s*normAmp g)^2
  let a := Real.exp (-x/2)
  have hx : 0 ≤ x := sq_nonneg _
  have hsG : Amplitude (s • g) := line_valid hg s
  have hScale : normAmp (s • g) = s*normAmp g := by
    rw [← ampLp_norm hsG, ← Complex.coe_smul, ampLp_smul _ hg,
      norm_smul, ampLp_norm hg, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hDisp : S.displacement (s • g) S.vac = (a : ℂ) • S.expVec (s • g) := by
    change S.displacement (s • g) (S.expVec 0) = _
    rw [S.displacement_vac hsG, pair_norm_sq hsG, hScale]
    have he : -((s*normAmp g : ℝ) : ℂ)^2/2 = ((-x/2 : ℝ) : ℂ) := by
      dsimp only [x]
      push_cast
      ring
    rw [he, ← Complex.ofReal_exp]
  have hVNorm : ‖v‖^2 = (normAmp g)^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), sector_only_pairing S hv₀,
      sectorInner_congr hv hv, rareSingleSector_exponential, exponential_inner, pair_norm_sq hg]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, ← Complex.ofReal_pow]
    rfl
  have hVacV : ⟪S.vac, v⟫_ℂ = 0 := by
    simpa [Sectors.vac, pairAmp] using single_coherent_pair S zero_amplitude hv hv₀
  have hAddNorm : ‖S.vac + (s : ℂ) • v‖^2 = 1+x := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, hVacV, mul_zero, S.vac_norm,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1, mul_pow, hVNorm]
    simp only [RCLike.zero_re, mul_zero, add_zero, one_pow, x, mul_pow]
  have hExpVac : ⟪S.expVec (s • g), S.vac⟫_ℂ = 1 := by
    change ⟪S.expVec (s • g), S.expVec 0⟫_ℂ = 1
    rw [S.coherent_pair hsG zero_amplitude]
    simp [pairAmp]
  have hSingle : ⟪S.expVec (s • g), v⟫_ℂ = ((s*normAmp g^2 : ℝ) : ℂ) := by
    rw [single_coherent_pair S hsG hv hv₀, ← Complex.coe_smul, pair_smul_left,
      Complex.conj_ofReal, pair_norm_sq hg]
    push_cast
    rfl
  have hCross : RCLike.re ⟪S.displacement (s • g) S.vac, S.vac + (s : ℂ) • v⟫_ℂ = a*(1+x) := by
    change (⟪S.displacement (s • g) S.vac, S.vac + (s : ℂ) • v⟫_ℂ).re = _
    rw [hDisp, inner_smul_left, inner_add_right, inner_smul_right, hExpVac, hSingle, Complex.conj_ofReal]
    simp only [← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    dsimp only [x]
    ring
  have hSquare : ‖S.displacement (s • g) S.vac - (S.vac + (s : ℂ) • v)‖^2 =
      2+x-2*a*(1+x) := by
    rw [norm_sub_sq (𝕜 := ℂ), (S.displacement (s • g)).norm_map, S.vac_norm, hAddNorm, hCross]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hSquare]
  have hExp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x/2))
    (show 0 ≤ 1+x by positivity)
  change (-x/2+1)*(1+x) ≤ a*(1+x) at hExp
  calc
    _ ≤ x^2 := by nlinarith only [hExp]
    _ = _ := by dsimp only [x]; ring

private theorem softRestore_number_form (c : Constants) (S : Sectors H) {d e : ℕ}
    (hde : d+e ≤ 2) {K : Modes d × Modes e → ℂ} (hK : MemLp K 2 ((dm d).prod (dm e))) :
    ∃ T : Op H, ‖T‖ ≤ 9 * Real.sqrt (∫ p, ‖K p‖^2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.fock c.hbar).number 1 w) := by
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
  obtain ⟨T, hNorm, hT⟩ := bounded_form S (by omega : d ≤ 2) (by omega : e ≤ 2)
    (fun _ => zero_le_one) measurable_const hK hM hB
  refine ⟨T, hNorm, fun v w => ?_⟩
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

private theorem softRestore_number_generator (c : Constants) (S : Sectors H) {g : Amp}
    (hg : Amplitude g) {X : Spectrum H} (hX : Stone X (fun t => S.displacement (t • g)))
    {u w : H.E} (hw : Graph ((S.fock c.hbar).number.power 1) u w) :
    ∃ y, Graph X.operator u y ∧ ‖y‖ ≤ 18*normAmp g*‖w‖ := by
  let _ := dm_zero_probability
  let N := (S.fock c.hbar).number
  let G := graphInverse N 1
  let K₁ (p : Modes 1 × Modes 0) : ℂ := modeProd g p.1
  let K₂ (p : Modes 0 × Modes 1) : ℂ := conj (modeProd g p.2)
  have h₁ : MemLp K₁ 2 ((dm 1).prod (dm 0)) :=
    (modeProd_memLp hg).comp_measurePreserving measurePreserving_fst
  have h₂ : MemLp K₂ 2 ((dm 0).prod (dm 1)) :=
    (modeProd_memLp hg).star.comp_measurePreserving measurePreserving_snd
  obtain ⟨T₁, hT₁N, hT₁⟩ := softRestore_number_form c S (by decide : 1+0 ≤ 2) h₁
  obtain ⟨T₂, hT₂N, hT₂⟩ := softRestore_number_form c S (by decide : 0+1 ≤ 2) h₂
  have hN₁ : (∫ p, ‖K₁ p‖^2 ∂(dm 1).prod (dm 0)) = normAmp g^2 := by
    simp only [K₁]
    rw [integral_fun_fst (fun k : Modes 1 => ‖modeProd g k‖^2),
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, one_mode_norm_sq hg]
  have hN₂ : (∫ p, ‖K₂ p‖^2 ∂(dm 0).prod (dm 1)) = normAmp g^2 := by
    simp only [K₂, Complex.norm_conj]
    rw [integral_fun_snd (fun k : Modes 1 => ‖modeProd g k‖^2),
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, one_mode_norm_sq hg]
  have hK₁ (p q : realFrameSpace) : symbol K₁ (configuration p) (configuration q) =
      pairAmp (configuration p) g := by
    unfold symbol
    simp only [K₁, modeProd_zero, mul_one]
    rw [integral_fun_fst (fun k : Modes 1 => modeProd g k * conj (modeProd (configuration p) k)),
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, ← one_mode_pair (config_valid p) hg]
    apply integral_congr_ae
    exact ae_of_all _ fun k => mul_comm _ _
  have hK₂ (p q : realFrameSpace) : symbol K₂ (configuration p) (configuration q) =
      pairAmp g (configuration q) := by
    unfold symbol
    simp only [K₂, modeProd_zero, map_one, mul_one]
    rw [integral_fun_snd (fun k : Modes 1 => conj (modeProd g k) * modeProd (configuration q) k),
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, one_mode_pair hg (config_valid q)]
  let T : Op H := (-Complex.I) • T₁ + Complex.I • T₂
  have hg₀ : 0 ≤ normAmp g := Real.sqrt_nonneg _
  have hTnorm : ‖T‖ ≤ 18*normAmp g := by
    rw [hN₁, Real.sqrt_sq hg₀] at hT₁N
    rw [hN₂, Real.sqrt_sq hg₀] at hT₂N
    calc
      _ ≤ ‖T₁‖+‖T₂‖ := by
        simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using
          norm_add_le ((-Complex.I) • T₁) (Complex.I • T₂)
      _ ≤ _ := by linarith
  have hSymbol (p q : realFrameSpace) (z : H.E) (hz : G z = S.expVec (configuration q)) :
      ⟪S.expVec (configuration p), T z⟫_ℂ = -Complex.I *
        (pairAmp (configuration p) g - pairAmp g (configuration q)) *
        Complex.exp (pairAmp (configuration p) (configuration q)) := by
    simp only [T, add_apply, smul_apply, inner_add_right, inner_smul_right, hT₁, hT₂,
      show graphInverse (S.fock c.hbar).number 1 z = S.expVec (configuration q) from hz,
      normal_coherent S h₁ (config_valid p) (config_valid q),
      normal_coherent S h₂ (config_valid p) (config_valid q)]
    change -Complex.I * (symbol K₁ (configuration p) (configuration q) * _) +
      Complex.I * (symbol K₂ (configuration p) (configuration q) * _) = _
    rw [hK₁, hK₂]
    ring
  let L : H.E →L[ℂ] H.E × H.E := G.prod T
  let V := X.operator.graph.comap L.toLinearMap
  have hClosed : IsClosed (V : Set H.E) := (multClosed X freqMeas).preimage L.continuous
  have hSpan : Submodule.span ℂ (coherentInputs S N) ≤ V := by
    apply Submodule.span_le.mpr
    rintro z ⟨p, hp⟩
    obtain ⟨y, hy, hCoeff⟩ := ordinary_graph S hg (config_valid p) hX
    have hEq : T z = y :=
      eqByTotal (config_total S) fun q => (hSymbol q p z hp).trans (hCoeff (config_valid q)).symm
    change (G z, T z) ∈ X.operator.graph
    rw [hp, hEq]
    exact graphMem.mp hy
  have hZ : w ∈ V := (hClosed.closure_subset_iff.mpr hSpan)
    (coherent_inputs_dense c.quantum (number_nonneg (c := c) S) (number_power_core (c := c) S) w)
  have hU : u = G w := (graphInverse_iff (number_nonneg (c := c) S) 1 _ _).mp
    (by simpa only [Nat.cast_one] using hw)
  exact ⟨T w, hU.symm ▸ graphMem.mpr hZ, T.le_of_opNorm_le hTnorm w⟩

private theorem softRestore_pair (S : Sectors H) {g : Amp} (hg : Amplitude g)
    {u : H.E} (hu : ∀ n, n ≠ 2 → S.wave n u =ᵐ[volume] 0) {s : ℝ} (hs : 0 ≤ s) :
    ‖S.displacement (s • g) u-u‖ ≤ 54*normAmp g*s*‖u‖ := by
  let c : Constants := ⟨1, 1, by norm_num, by norm_num⟩
  have hNumber : Graph ((S.fock c.hbar).number.power 1) u ((3 : ℂ) • u) := by
    apply (S.number_graph (powerMeas 1) _ _).mpr
    intro n
    by_cases hn : n = 2
    · subst n
      norm_num [powerSymbol, Real.rpow_one] at ⊢
      exact S.wave_smul 2 (3 : ℂ) u
    · filter_upwards [S.wave_smul n (3 : ℂ) u, hu n hn] with k hk hz
      simp only [hk, Pi.smul_apply, hz, Pi.zero_apply, smul_zero]
  obtain ⟨X, hX⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  obtain ⟨y, hy, hyN⟩ := softRestore_number_generator c S hg hX hNumber
  have hDer (t : ℝ) : HasDerivAt (fun τ : ℝ => S.displacement ((s*τ) • g) u)
      (s • (Complex.I • S.displacement ((s*t) • g) y)) t := by
    exact (stoneAlong hX hy (s*t)).2.scomp t
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul s)
  have hNorm (t : ℝ) : ‖s • (Complex.I • S.displacement ((s*t) • g) y)‖ ≤
      54*normAmp g*s*‖u‖ := by
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map,
      Real.norm_of_nonneg hs]
    rw [norm_smul, Complex.norm_ofNat] at hyN
    exact (mul_le_mul_of_nonneg_left hyN hs).trans_eq (by ring)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t : ℝ => S.displacement ((s*t) • g) u)
    (f' := fun t => s • (Complex.I • S.displacement ((s*t) • g) y))
    (fun t _ => (hDer t).hasDerivWithinAt) (fun t _ => hNorm t)
  simpa only [mul_one, mul_zero, zero_smul, S.displacement_zero] using h

/-- Ordinary displacement restores the linear single column while
transporting any pair error isometrically. -/
theorem softRestore_displacement (S : Sectors H) {N : ℝ} {g : Amp} (hg : Amplitude g)
    (hgN : normAmp g ≤ N) {v : H.E}
    (hv : S.wave 1 v =ᵐ[volume] rareSingleSector g) (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0)
    {u : H.E} (hu : ∀ n, n ≠ 2 → S.wave n u =ᵐ[volume] 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : H.E) (b : ℝ) :
    ‖S.displacement (s • g) z - S.vac - (s • v + b • u)‖ ≤
      ‖z - S.vac - b • u‖ + max (N^2) (54*N) * (s^2 + |b| *s*‖u‖) := by
  let D := S.displacement (s • g)
  let K := max (N^2) (54*N)
  have hVac : ‖D S.vac - (S.vac+s • v)‖ ≤ K*s^2 := by
    rw [← Complex.coe_smul s v]
    exact (softRestore_vacuum S hg hv hv₀ hs).trans
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hgN 2).trans
        (le_max_left _ _)) (sq_nonneg _))
  have hPair : ‖b • (D u-u)‖ ≤ K*(|b| *s*‖u‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |b| *(54*normAmp g*s*‖u‖) := mul_le_mul_of_nonneg_left (softRestore_pair S hg hu hs.1)
        (abs_nonneg b)
      _ = (54*normAmp g)*(|b| *s*‖u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hgN (by norm_num)).trans (le_max_right _ _)) (by positivity [hs.1])
  have hSplit : D z - S.vac - (s • v+b • u) =
      D (z-S.vac-b • u)+(D S.vac-(S.vac+s • v))+b • (D u-u) := by
    simp only [← Complex.coe_smul, map_sub, map_smul, smul_sub]
    abel
  rw [show S.displacement (s • g) z = D z from rfl, hSplit]
  calc
    _ ≤ ‖D (z-S.vac-b • u)‖+‖D S.vac-(S.vac+s • v)‖+‖b • (D u-u)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖z-S.vac-b • u‖+K*s^2+K*(|b| *s*‖u‖) := by
      rw [D.norm_map]
      exact add_le_add (add_le_add le_rfl hVac) hPair
    _ = _ := by rw [mul_add, ← add_assoc]

/-- A norm approximation of the true derivative by a pair column adds
the error at the incident and restored ends. -/
theorem softRestore_displacement_approx (S : Sectors H) {N : ℝ} {g : Amp}
    (hg : Amplitude g) (hgN : normAmp g ≤ N) {v : H.E}
    (hv : S.wave 1 v =ᵐ[volume] rareSingleSector g) (hv₀ : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0)
    {u w : H.E} (hu : ∀ n, n ≠ 2 → S.wave n u =ᵐ[volume] 0)
    {δ : ℝ} (hδ : ‖w-u‖ ≤ δ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : H.E) (b : ℝ) :
    ‖S.displacement (s • g) z - S.vac - (s • v+b • w)‖ ≤
      ‖z-S.vac-b • w‖ + max (N^2) (54*N)*(s^2+|b| *s*‖u‖) + 2*|b| *δ := by
  have hNorm : ‖b • (w-u)‖ ≤ |b| *δ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hδ (abs_nonneg b)
  have hBefore : ‖z-S.vac-b • u‖ ≤ ‖z-S.vac-b • w‖ + |b| *δ := by
    have he : z-S.vac-b • u = (z-S.vac-b • w) + b • (w-u) := by rw [smul_sub]; abel
    exact (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add le_rfl hNorm))
  have hAfter : ‖S.displacement (s • g) z - S.vac - (s • v+b • w)‖ ≤
      ‖S.displacement (s • g) z - S.vac - (s • v+b • u)‖ + |b| *δ := by
    have he : S.displacement (s • g) z - S.vac - (s • v+b • w) =
        (S.displacement (s • g) z - S.vac - (s • v+b • u)) - b • (w-u) := by
      rw [smul_sub]
      abel
    exact (congrArg norm he).le.trans ((norm_sub_le _ _).trans (add_le_add le_rfl hNorm))
  linarith only [hBefore, hAfter, softRestore_displacement S hg hgN hv hv₀ hu hs z b]

end QG.Scalar.Dynamics.Radiation
