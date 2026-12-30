import QG.Scalar.Fields.Probes.Moments.ResponseSquareConjugation

/-! Half-energy graph loss for a single ordinary linear insertion. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Removal
open private J_join leg_weight_lower cost_weight_eq from QG.Boson.Removal.Ratio
open private J_meas J_pos scaled_kernel_measurable cost_pos firstEnergy secondEnergy from QG.Boson.Removal.GraphBounds
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} {c : Constants}

private abbrev halfOrder : ℝ := 1 / 2

private def halfKernel (ω : Space3 → ℝ) (p : ℝ) {d e : ℕ}
    (K : Modes d × Modes e → ℂ) : Removal.Kernel d e :=
  fun _ q => K q.1 * ((firstEnergy ω q ^ p /
    secondEnergy ω q ^ (p + halfOrder) : ℝ) : ℂ)

private theorem half_kernel_scalar {h : ℝ} (hh : 0 < h) {d e n : ℕ}
    (hde : d + e = 1) (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hpm : p ≤ m)
    (a : Modes d) (b : Modes e) (x : Modes n)
    (ha : ∀ i, a.1 i ≠ 0) (hb : ∀ i, b.1 i ≠ 0) :
    let ω := leg h 0
    J ω (join a x) ^ p / J ω (join b x) ^ (p + halfOrder) ≤
      ((1+h)^m / min 1 (Real.sqrt h)) *
        cost m a * cost m b * weight ω a x * weight ω b x := by
  let ω := leg h 0
  let T := J ω x
  let A := J ω (join a x)
  let B := J ω (join b x)
  let Pa := ∏ i, (1 + ‖a.1 i‖) ^ m
  let Pb := ∏ i, (1 + ‖b.1 i‖) ^ m
  let ca := ∏ i, removalWeight (a.1 i) * Real.sqrt (min 1 (ω (a.1 i)))
  let cb := ∏ i, removalWeight (b.1 i) * Real.sqrt (min 1 (ω (b.1 i)))
  let δ := min 1 (Real.sqrt h)
  have hδ : 0 < δ := lt_min one_pos (Real.sqrt_pos.2 hh)
  have hω (k : Space3) : 0 ≤ ω k := by exact add_nonneg (mul_nonneg hh.le (norm_nonneg _)) le_rfl
  have hT : 1 ≤ T := by dsimp [T, J]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hω (x.1 i)]
  have hA : T ≤ A := by
    dsimp [A, T]
    rw [J_join]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hω _)
  have hB : T ≤ B := by
    dsimp [B, T]
    rw [J_join]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hω _)
  have hTp : 0 < T := one_pos.trans_le hT
  have hBp : 0 < B := hTp.trans_le hB
  have hAp : 0 < A := hTp.trans_le hA
  have hPa : 1 ≤ Pa := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => (zero_le_one : (0 : ℝ) ≤ 1))
      (fun i _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (a.1 i))) (n := m))
  have hPb : 1 ≤ Pb := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin e))) => (zero_le_one : (0 : ℝ) ≤ 1))
      (fun i _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (b.1 i))) (n := m))
  have hca : δ^d ≤ ca := by
    simpa [ca] using Finset.prod_le_prod₀
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hδ.le)
      (fun i _ => leg_weight_lower hh (le_refl 0) (ha i))
  have hcb : δ^e ≤ cb := by
    simpa [cb] using Finset.prod_le_prod₀
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin e))) => hδ.le)
      (fun i _ => leg_weight_lower hh (le_refl 0) (hb i))
  have hProd : δ ≤ ca * cb := by
    have he := mul_le_mul hca hcb (pow_nonneg hδ.le _) (le_trans (pow_nonneg hδ.le _) hca)
    rwa [← pow_add, hde, pow_one] at he
  have hBound : (A / B) ^ p ≤ (1+h)^m * Pa := by
    rcases (show d = 0 ∨ d = 1 by omega) with hd | hd
    · have he : A = T := by
        dsimp [A, T]
        rw [J_join]
        have : IsEmpty (Fin d) := hd ▸ inferInstanceAs (IsEmpty (Fin 0))
        simp
      have hle : A / B ≤ 1 := (div_le_one hBp).mpr (he ▸ hB)
      exact (Real.rpow_le_one (div_nonneg hAp.le hBp.le) hle hp).trans
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hPa)
    · subst d
      let r := ‖a.1 0‖
      have hle : A / B ≤ (1+h)*(1+r) := by
        apply (div_le_iff₀ hBp).mpr
        have heq : A = T + h*r := by simp [A, T, J_join, ω, leg, r]
        rw [heq]
        calc
          _ ≤ T * (1 + h*r) := by nlinarith [mul_nonneg (sub_nonneg.mpr hT) (mul_nonneg hh.le (norm_nonneg (a.1 0)))]
          _ ≤ B * ((1+h)*(1+r)) := by
            rw [mul_comm B]
            exact mul_le_mul_of_nonneg_left hB (by positivity) |>.trans' (by
              have he : 1 + h*r ≤ (1+h)*(1+r) := by dsimp [r]; nlinarith [norm_nonneg (a.1 0), hh.le]
              simpa [mul_comm T] using mul_le_mul_of_nonneg_right he hTp.le)
          _ = _ := mul_comm _ _
      refine (Real.rpow_le_rpow (div_nonneg hAp.le hBp.le) hle hp).trans ?_
      calc
        _ ≤ ((1+h)*(1+r)) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le
          (one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_right (norm_nonneg _))) hpm
        _ = _ := by rw [Real.rpow_natCast, mul_pow]; simp [Pa, r]
  have hCore : A ^ p / B ^ (p + halfOrder) ≤ (1+h)^m * Pa / Real.sqrt T := by
    rw [Real.rpow_add hBp p halfOrder, ← div_div, ← Real.div_rpow hAp.le hBp.le,
      ← Real.sqrt_eq_rpow]
    exact (div_le_div_of_nonneg_right hBound (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 hTp) (Real.sqrt_le_sqrt hB))
  change A ^ p / B ^ (p + halfOrder) ≤ _
  have ha' : cost m a * weight ω a x = Pa * ca / Real.sqrt (T^d) := cost_weight_eq hω m a x
  have hb' : cost m b * weight ω b x = Pb * cb / Real.sqrt (T^e) := cost_weight_eq hω m b x
  have hPP : δ ≤ Pb * (ca * cb) :=
    hProd.trans (le_mul_of_one_le_left (hδ.le.trans hProd) hPb)
  have hcc : 1 ≤ Pb * (ca * cb) / δ := (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hPP)
  calc
    A ^ p / B ^ (p + halfOrder) ≤ (1+h)^m * Pa / Real.sqrt T := hCore
    _ ≤ ((1+h)^m * Pa / Real.sqrt T) * (Pb * (ca * cb) / δ) :=
      le_mul_of_one_le_right (by positivity) hcc
    _ = ((1+h)^m / δ) *
        (cost m a * weight ω a x) * (cost m b * weight ω b x) := by
      rw [ha', hb', mul_assoc ((1+h)^m / δ),
        div_mul_div_comm (Pa * ca) _ (Pb * cb),
        ← Real.sqrt_mul (pow_nonneg hTp.le _), ← pow_add, hde, pow_one]
      ring
    _ = _ := by change _ = ((1+h)^m / δ) * cost m a * cost m b * weight ω a x * weight ω b x; ring

set_option maxHeartbeats 600000 in
private theorem half_kernel_bounded (S : Sectors H) {h : ℝ} (hh : 0 < h)
    {d e : ℕ} (hde : d + e = 1) (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hpm : p ≤ m)
    {K : Modes d × Modes e → ℂ} (hK : MemLp (costly m K) 2 ((dm d).prod (dm e))) :
    let ω := leg h 0
    let C := (1+h)^m / min 1 (Real.sqrt h)
    ∃ T : Op H, ‖T‖ ≤ 9 * C * Real.sqrt (∫ q, ‖costly m K q‖^2 ∂(dm d).prod (dm e)) ∧
      ∀ v w, ⟪v,T w⟫_ℂ = Removal.form S (halfKernel ω p K) v w := by
  let ω := leg h 0
  let C := (1+h)^m / min 1 (Real.sqrt h)
  let D (q : Modes d × Modes e) := (C : ℂ) * costly m K q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hω (k : Space3) : 0 ≤ ω k := add_nonneg (mul_nonneg hh.le (norm_nonneg _)) le_rfl
  have hm : Measurable ω := (measurable_const.mul measurable_norm).add measurable_const
  let A (n : ℕ) := @firstEnergy ω d e n
  let B (n : ℕ) := @secondEnergy ω d e n
  have hAm (n : ℕ) : Measurable (A n) := by
    have hj : Measurable ((J ω : Modes (d + n) → ℝ) ∘ Function.uncurry (@join d n)) :=
      (J_meas hm (d + n)).comp (join_preserving d n).measurable
    have hq : Measurable (fun q : (Modes d × Modes e) × Modes n => (q.1.1, q.2)) :=
      (triple_fst_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).measurable
    have ht := hj.comp hq
    exact ht
  have hBm (n : ℕ) : Measurable (B n) := by
    have hj : Measurable ((J ω : Modes (e + n) → ℝ) ∘ Function.uncurry (@join e n)) :=
      (J_meas hm (e + n)).comp (join_preserving e n).measurable
    have hq : Measurable (fun q : (Modes d × Modes e) × Modes n => (q.1.2, q.2)) :=
      (triple_snd_quasiMeasurePreserving (μ := dm d) (ν := dm e) (ρ := dm n)).measurable
    have ht := hj.comp hq
    exact ht
  have hM (n : ℕ) : AEStronglyMeasurable (halfKernel ω p K n) (((dm d).prod (dm e)).prod (dm n)) :=
    scaled_kernel_measurable hK (n := n) (f := fun q => A n q ^ p / B n q ^ (p+halfOrder))
      (((hAm n).pow_const p).div ((hBm n).pow_const (p+halfOrder)))
  have hMajor (n : ℕ) : ∀ᵐ q ∂((dm d).prod (dm e)).prod (dm n),
      ‖halfKernel ω p K n q‖ ≤ ‖D q.1‖ * weight ω q.1.1 q.2 * weight ω q.1.2 q.2 := by
    have houter := Measure.quasiMeasurePreserving_fst (μ := (dm d).prod (dm e)) (ν := dm n)
    have ha := houter.ae
      ((Measure.quasiMeasurePreserving_fst (μ := dm d) (ν := dm e)).ae (ae_nonzero_momenta d))
    have hb := houter.ae
      ((Measure.quasiMeasurePreserving_snd (μ := dm d) (ν := dm e)).ae (ae_nonzero_momenta e))
    filter_upwards [ha, hb] with q hqa hqb
    simp only [halfKernel, firstEnergy, secondEnergy, D, costly, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC, Real.norm_of_nonneg (cost_pos m q.1.1).le,
      Real.norm_of_nonneg (cost_pos m q.1.2).le,
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (J_pos hω (join q.1.1 q.2)).le p)
        (Real.rpow_nonneg (J_pos hω (join q.1.2 q.2)).le (p+halfOrder)))]
    have h := mul_le_mul_of_nonneg_left (half_kernel_scalar hh hde m hp hpm
      q.1.1 q.1.2 q.2 hqa hqb) (norm_nonneg (K q.1))
    exact h.trans_eq (by ring)
  obtain ⟨T, ht, hpair⟩ := bounded_form S (show d ≤ 2 by omega) (show e ≤ 2 by omega)
    hω hm (hK.const_mul (C : ℂ)) hM hMajor
  refine ⟨T, ht.trans_eq ?_, hpair⟩
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC, mul_pow]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC, mul_assoc]

private theorem response_inverse_real_graph (S : Sectors H) (p : ℝ) (hp : 0 ≤ p) (v w : H.E) :
    Graph ((S.fock c.hbar).energy.power p) v w ↔
      v = inversePower (S.fock c.hbar).energy p w := by
  simpa only [zero_smul, sub_zero, eq_comm] using
    (inversePowerAt (S.energyScale c.quantum).nonnegative hp).1 v w

private theorem response_inverse_real_self (S : Sectors H) (p : ℝ) (hp : 0 ≤ p) :
    IsSelfAdjoint (inversePower (S.fock c.hbar).energy p) := by
  let G := inversePower (S.fock c.hbar).energy
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro v w
  have hv := (response_inverse_real_graph (c := c) S p hp (G p v) v).mpr rfl
  have hw := (response_inverse_real_graph (c := c) S p hp (G p w) w).mpr rfl
  exact (symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint _ p)) hv hw).symm

private theorem response_raw_inverse_real (S : Sectors H) (p : ℝ) (hp : 0 ≤ p)
    (e n : ℕ) (v : H.E) :
    ∀ᵐ q ∂(dm e).prod (dm n),
      raw (S.wave (e+n) (inversePower (S.fock c.hbar).energy p v)) q.1 q.2 =
        ((J (leg c.hbar 0) (join q.1 q.2) ^ p : ℝ) : ℂ)⁻¹ *
          raw (S.wave (e+n) v) q.1 q.2 := by
  let G := inversePower (S.fock c.hbar).energy
  have hG := (response_inverse_real_graph (c := c) S p hp (G p v) v).mpr rfl
  have hw := (S.energy_graph (powerMeas p) _ _).mp hG (e+n)
  have hEq : ∀ᵐ k : Shell (e+n) ∂volume,
      S.wave (e+n) (G p v) k = (((1 + ∑ j, leg c.hbar 0 (k j)) ^ p : ℝ) : ℂ)⁻¹ •
        S.wave (e+n) v k := by
    filter_upwards [hw] with k hk
    have hp' : 0 < 1 + ∑ j, leg c.hbar 0 (k j) := by
      exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ =>
        add_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) le_rfl)
    rw [hk]
    simp only [powerSymbol, freeTotal_time, leg, add_zero]
    exact (inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
      (by simpa only [leg, add_zero] using hp') _).ne') _).symm
  filter_upwards [ae_join hEq] with q hq
  change _ = _ at hq
  simp only [raw, J]
  change _ * S.wave (e+n) (G p v) _ _ = _
  rw [hq, Pi.smul_apply, smul_eq_mul]
  ring

private theorem half_kernel_pair (S : Sectors H) {d e : ℕ} {K : Modes d × Modes e → ℂ}
    (p : ℝ) (hp : 0 ≤ p) (v w : H.E) :
    Removal.form S (halfKernel (leg c.hbar 0) p K)
        (inversePower (S.fock c.hbar).energy p v) w =
      normal S K v (inversePower (S.fock c.hbar).energy (p+halfOrder) w) := by
  let ω := leg c.hbar 0
  have hω (k : Space3) : 0 ≤ ω k := add_nonneg (mul_nonneg c.quantum.le (norm_nonneg _)) le_rfl
  unfold Removal.form normal
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [triple_fst_quasiMeasurePreserving.ae (response_raw_inverse_real (c := c) S p hp d n v),
    triple_snd_quasiMeasurePreserving.ae (response_raw_inverse_real (c := c) S (p+halfOrder)
      (by unfold halfOrder; positivity) e n w)] with q hv hw
  have hA : 0 < J ω (join q.1.1 q.2) := J_pos hω _
  simp only [entry, halfKernel, firstEnergy, secondEnergy, hv, hw, map_mul, map_inv₀, Complex.conj_ofReal,
    Complex.ofReal_div]
  let A : ℂ := ((J ω (join q.1.1 q.2) ^ p : ℝ) : ℂ)
  let B : ℂ := ((J ω (join q.1.2 q.2) ^ (p+halfOrder) : ℝ) : ℂ)
  change K q.1 * (A/B) * (A⁻¹ * conj (raw (S.wave (d+n) v) q.1.1 q.2)) *
    raw (S.wave (e+n) w) q.1.2 q.2 =
      K q.1 * conj (raw (S.wave (d+n) v) q.1.1 q.2) * (B⁻¹ * raw (S.wave (e+n) w) q.1.2 q.2)
  rw [show K q.1 * (A/B) * (A⁻¹ * conj (raw (S.wave (d+n) v) q.1.1 q.2)) *
      raw (S.wave (e+n) w) q.1.2 q.2 =
      (A/B * A⁻¹) * (K q.1 * conj (raw (S.wave (d+n) v) q.1.1 q.2) *
        raw (S.wave (e+n) w) q.1.2 q.2) by ring]
  rw [show A/B * A⁻¹ = B⁻¹ by
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hA p).ne'), one_mul]]
  ring

private theorem half_kernel_zero_pair (S : Sectors H) {d e : ℕ} {K : Modes d × Modes e → ℂ}
    (v w : H.E) :
    Removal.form S (halfKernel (leg c.hbar 0) 0 K) v w =
      normal S K v (inversePower (S.fock c.hbar).energy halfOrder w) := by
  have h := half_kernel_pair (c := c) (K := K) S 0 le_rfl v w
  have hv : inversePower (S.fock c.hbar).energy 0 v = v :=
    ((response_inverse_real_graph (c := c) S 0 le_rfl v v).mp (by rw [powerZero])).symm
  simpa only [hv, zero_add] using h

private theorem response_half_graph_extend (S : Sectors H) {X : Spectrum H}
    {g : Amp} (hg : Amplitude g) (hX : Stone X (fun t => S.displacement (t • g)))
    (T : Op H)
    (hT : ∀ {f : Amp}, Amplitude f → ∀ w, inversePower (S.fock c.hbar).energy halfOrder w = S.expVec f →
      ∀ {a : Amp}, Amplitude a →
        ⟪S.expVec a,T w⟫_ℂ =
          -Complex.I * (pairAmp a g - pairAmp g f) * Complex.exp (pairAmp a f)) :
    ∀ w, Graph X.operator (inversePower (S.fock c.hbar).energy halfOrder w) (T w) := by
  let E := (S.fock c.hbar).energy
  let G := inversePower E halfOrder
  have hI (v w : H.E) : Graph (E.power halfOrder) v w ↔ v = G w :=
    response_inverse_real_graph S halfOrder (by norm_num [halfOrder]) v w
  let C : Set H.E := {w | ∃ q, BoundedLabel c.hbar q ∧ G w = S.expVec (amplitude c.hbar q)}
  let V := Submodule.span ℂ C
  have hspan : S.annularSpan c.hbar ≤ V.map G.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    have hmem := (S.energyScale c.quantum).core (by norm_num [halfOrder] : 0 ≤ halfOrder) |>.1
      (Submodule.subset_span ⟨q, hq, rfl⟩)
    obtain ⟨w, hw⟩ := graphExists.mp hmem
    have he := ((hI _ _).mp hw).symm
    exact ⟨w, Submodule.subset_span ⟨q, hq, he⟩, he⟩
  have hdense : Dense (V : Set H.E) := by
    intro w
    have hw := (hI (G w) w).mpr rfl
    let v : (E.power halfOrder).domain := ⟨G w, hw.choose⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha, he⟩ := (S.energyScale c.quantum).core
      (by norm_num [halfOrder] : 0 ≤ halfOrder) |>.2 v ε hε
    obtain ⟨z, hz, hGz⟩ := hspan ha
    have hz' := (hI (a : H.E) z).mpr hGz.symm
    have hh : (E.power halfOrder) a = z := graphUnique ⟨a.property, rfl⟩ hz'
    change ‖(v : H.E) - a‖^2 + ‖(E.power halfOrder) v - (E.power halfOrder) a‖^2 < ε^2 at he
    rw [hh, hw.choose_spec] at he
    refine ⟨z, hz, ?_⟩
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt he)
  let L : H.E →L[ℂ] (H.E × H.E) := G.prod T
  let W := X.operator.graph.comap L.toLinearMap
  have hclosed : IsClosed (W : Set H.E) := (multClosed X freqMeas).preimage L.continuous
  have hs : V ≤ W := by
    apply Submodule.span_le.mpr
    rintro w ⟨q, hq, hw⟩
    obtain ⟨y, hy, hsym⟩ := ordinary_graph S hg (amplitude_valid c.quantum q) hX
    have he : T w = y := eqByTotal S.total fun ⟨a, ha⟩ =>
      (hT (amplitude_valid c.quantum q) w hw ha).trans (hsym ha).symm
    change (G w,T w) ∈ X.operator.graph
    rw [hw, he]
    exact graphMem.mp hy
  intro w
  exact graphMem.mpr ((hclosed.closure_subset_iff.mpr hs) (hdense w))

/-- Half an order of shifted free energy suffices for one ordinary linear
    insertion, including when the output is measured in a higher real graph. -/
theorem response_ordinary_half_energy_lift (S : Sectors H)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ (p : ℝ), 0 ≤ p → p ≤ m →
      ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight m) g) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • g)) →
      ∀ {v u : H.E}, Graph ((S.fock c.hbar).energy.power (p + halfOrder)) v u →
      ∃ z, Graph X.operator v z ∧ (S.fock c.hbar).energy.graphBound p z
        (C * normAmp (weightAmp (labelWeight m) g) * ‖u‖) := by
  let h := c.hbar
  let C₀ := (1+h)^m / min 1 (Real.sqrt h)
  have hC₀ : 0 < C₀ := by dsimp [C₀, h]; positivity [c.quantum]
  obtain ⟨C₁, hC₁, hlinear⟩ := linear_symbols m
  refine ⟨2 * (9*C₀) * Real.sqrt C₁, by positivity,
    fun p hp hpm {g} hg hw {X} hX {v u} hu => ?_⟩
  obtain ⟨K₁, K₂, ⟨h₁, hc₁, hn₁⟩, ⟨h₂, hc₂, hn₂⟩, hsymbol⟩ := hlinear g hg hw
  have hmp : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨T₁, hT₁, hPT₁⟩ := half_kernel_bounded S c.quantum
    (by decide : 1+0=1) m le_rfl hmp hc₁
  obtain ⟨T₂, hT₂, hPT₂⟩ := half_kernel_bounded S c.quantum
    (by decide : 0+1=1) m le_rfl hmp hc₂
  obtain ⟨U₁, hU₁, hPU₁⟩ := half_kernel_bounded S c.quantum
    (by decide : 1+0=1) m hp hpm hc₁
  obtain ⟨U₂, hU₂, hPU₂⟩ := half_kernel_bounded S c.quantum
    (by decide : 0+1=1) m hp hpm hc₂
  let E := (S.fock h).energy
  let G := inversePower E
  let T : Op H := (-Complex.I) • T₁ + Complex.I • T₂
  let U : Op H := (-Complex.I) • U₁ + Complex.I • U₂
  have hT : ∀ w, Graph X.operator (G halfOrder w) (T w) :=
    response_half_graph_extend S hg hX T fun {f} hf w hw' {a} ha => by
      obtain ⟨hPa, hPf⟩ := hsymbol a f ha hf
      have hN₁ : normal S K₁ (S.expVec a) (S.expVec f) =
          pairAmp a g * Complex.exp (pairAmp a f) := (normal_coherent S h₁ ha hf).trans
            (congrArg (· * Complex.exp (pairAmp a f)) hPa)
      have hN₂ : normal S K₂ (S.expVec a) (S.expVec f) =
          pairAmp g f * Complex.exp (pairAmp a f) := (normal_coherent S h₂ ha hf).trans
            (congrArg (· * Complex.exp (pairAmp a f)) hPf)
      simp only [T, add_apply, smul_apply, inner_add_right, inner_smul_right,
        hPT₁, hPT₂, half_kernel_zero_pair, hw', hN₁, hN₂]
      ring
  have hE := (S.energyScale c.quantum).nonnegative
  have hhalf : 0 ≤ halfOrder := by norm_num [halfOrder]
  have hGp (w : H.E) : G halfOrder (G p w) = G (p+halfOrder) w := by
    have h₁g := (response_inverse_real_graph (c := c) S halfOrder hhalf
      (G halfOrder (G p w)) (G p w)).mpr rfl
    have h₂g := (response_inverse_real_graph (c := c) S p hp (G p w) w).mpr rfl
    have hall := (powerAdd hE halfOrder hp _ _).mpr ⟨_, h₁g, h₂g⟩
    rw [add_comm] at hall
    exact (response_inverse_real_graph (c := c) S _ (add_nonneg hp hhalf) _ _).mp hall
  have hInter (w : H.E) : T (G p w) = G p (U w) := by
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (response_inverse_real_self (c := c) S p hp)
    apply ext_inner_left ℂ
    intro a
    rw [← (show ⟪G p a,U w⟫_ℂ = ⟪a,G p (U w)⟫_ℂ from hsym a (U w))]
    simp only [T, U, add_apply, smul_apply, inner_add_right, inner_smul_right,
      hPT₁, hPT₂, hPU₁, hPU₂, half_kernel_zero_pair]
    rw [hGp]
    have hp₁ := half_kernel_pair (c := c) (K := K₁) S p hp a w
    have hp₂ := half_kernel_pair (c := c) (K := K₂) S p hp a w
    change Removal.form S _ (G p a) w = normal S K₁ a (G (p+halfOrder) w) at hp₁
    change Removal.form S _ (G p a) w = normal S K₂ a (G (p+halfOrder) w) at hp₂
    rw [hp₁, hp₂]
  have hJ := (response_inverse_real_graph S _ (add_nonneg hp hhalf) _ _).mp hu
  have hz : Graph X.operator v (T (G p u)) := by
    rw [hJ, ← hGp]
    exact hT (G p u)
  have hroot : ∀ {D : ℝ}, D ≤ C₁ * normAmp (weightAmp (labelWeight m) g)^2 →
      Real.sqrt D ≤ Real.sqrt C₁ * normAmp (weightAmp (labelWeight m) g) := by
    intro D hD
    refine (Real.sqrt_le_sqrt hD).trans_eq ?_
    rw [Real.sqrt_mul hC₁.le, Real.sqrt_sq]
    exact (ampLp_norm hw) ▸ norm_nonneg _
  have hCnorm : ‖U‖ ≤ 2 * (9 * C₀) * Real.sqrt C₁ *
      normAmp (weightAmp (labelWeight m) g) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc
      _ ≤ (9*C₀) * (Real.sqrt C₁ * normAmp (weightAmp (labelWeight m) g)) +
          (9*C₀) * (Real.sqrt C₁ * normAmp (weightAmp (labelWeight m) g)) :=
        add_le_add (hU₁.trans (mul_le_mul_of_nonneg_left (hroot hn₁) (by positivity)))
          (hU₂.trans (mul_le_mul_of_nonneg_left (hroot hn₂) (by positivity)))
      _ = _ := by ring
  refine ⟨T (G p u), hz, U u, ?_, (U.le_opNorm u).trans ?_⟩
  · rw [hInter]
    exact (response_inverse_real_graph S p hp _ _).mpr rfl
  · exact mul_le_mul_of_nonneg_right hCnorm (norm_nonneg _)

end QG.Scalar.Fields
