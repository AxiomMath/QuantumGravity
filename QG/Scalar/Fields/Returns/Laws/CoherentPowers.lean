import QG.Boson.Free
import QG.Boson.SmoothFamily
import QG.Scalar.Fields.Operators.Lines

/-! Graph-power regularity of the ordinary coherent line. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson

private def energyWeight (c : Constants) (m : ℕ) (r : Amp) : Amp :=
  weightedAmp r fun k => (1 + c.hbar * ‖k‖) ^ m

private theorem norm_weightedAmp {r : Amp} {w : Space3 → ℝ}
    (k : Space3) (i : Component) (hw : 0 ≤ w k) :
    ‖weightedAmp r w k i‖ = w k * ‖r k i‖ := by
  simp [weightedAmp, Complex.real_smul, Real.norm_of_nonneg hw]

private theorem energyWeight_valid (c : Constants) {r : Amp} (hr : Amplitude r)
    (he : SmoothEnergy (toEnergy c r)) (m : ℕ) : Amplitude (energyWeight c m r) := by
  let C : ℝ := (1 + c.hbar) ^ m
  let D : ℝ := C * (√c.hbar)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity [c.quantum]
  have hD : 0 ≤ D := mul_nonneg hC (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hh := c.quantum.le
  have hy : Amplitude (xWeight m (toEnergy c r)) := he m
  refine ⟨fun i => ?_, ?_⟩
  · refine (((hr.1 i).norm.const_mul C).add ((hy.1 i).norm.const_mul D)).mono'
      (?_ : AEStronglyMeasurable (fun k => energyWeight c m r k i) volume) ?_
    · change AEStronglyMeasurable
        (fun k : Space3 => (((1 + c.hbar * ‖k‖) ^ m : ℝ) : ℂ) * r k i) volume
      exact (show Measurable (fun k : Space3 => (((1 + c.hbar * ‖k‖) ^ m : ℝ) : ℂ)) by
        fun_prop).aestronglyMeasurable.mul (hr.1 i).aestronglyMeasurable
    · refine ae_of_all _ fun k => ?_
      have hb : 0 ≤ bracket k := Real.sqrt_nonneg _
      have hk : 0 ≤ c.hbar * ‖k‖ := mul_nonneg hh (norm_nonneg _)
      change ‖energyWeight c m r k i‖ ≤
        C * ‖r k i‖ + D * ‖xWeight m (toEnergy c r) k i‖
      rw [energyWeight, norm_weightedAmp k i (pow_nonneg (by positivity) _)]
      by_cases h : ‖k‖ ≤ 1
      · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (show 1 + c.hbar * ‖k‖ ≤ 1 + c.hbar by linarith [mul_le_mul_of_nonneg_left h hh]) m)
          (norm_nonneg _)).trans (le_add_of_nonneg_right (mul_nonneg hD (norm_nonneg _)))
      · have hbr : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
        have hn : ‖k‖ ≤ bracket k := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
        have hbase : 1 + c.hbar * ‖k‖ ≤ (1 + c.hbar) * bracket k := by
          calc
            _ ≤ bracket k + c.hbar * bracket k :=
              add_le_add hbr (mul_le_mul_of_nonneg_left hn hh)
            _ = _ := by ring
        have hroot : 1 ≤ (√c.hbar)⁻¹ * √(c.hbar * ‖k‖) := by
          have hs := Real.sqrt_pos.2 c.quantum
          calc
            1 = (√c.hbar)⁻¹ * √c.hbar := (inv_mul_cancel₀ hs.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) hh]))
              (inv_nonneg.mpr hs.le)
        rw [xWeight, norm_weightedAmp k i (pow_nonneg hb _), toEnergy,
          norm_weightedAmp k i (Real.sqrt_nonneg _)]
        calc
          _ ≤ ((1 + c.hbar) * bracket k) ^ m * ‖r k i‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase m) (norm_nonneg _)
          _ = (C * bracket k ^ m * ‖r k i‖) * 1 := by rw [mul_pow, mul_one]
          _ ≤ (C * bracket k ^ m * ‖r k i‖) * ((√c.hbar)⁻¹ * √(c.hbar * ‖k‖)) :=
            mul_le_mul_of_nonneg_left hroot (by positivity)
          _ = D * (bracket k ^ m * (√(c.hbar * ‖k‖) * ‖r k i‖)) := by dsimp [D]; ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hC (norm_nonneg _))
  · filter_upwards [hr.2] with k hk
    exact screen_smul (((1 + c.hbar * ‖k‖) ^ m : ℝ) : ℂ) hk

private theorem one_add_sum_le_prod {ι : Type*} (e : ι → ℝ) (he : ∀ j, 0 ≤ e j)
    (t : Finset ι) : 1 + ∑ j ∈ t, e j ≤ ∏ j ∈ t, (1 + e j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have ht := Finset.sum_nonneg (fun i (_ : i ∈ t) => he i)
    calc
      _ ≤ (1 + e j) * (1 + ∑ i ∈ t, e i) := by nlinarith [he j, mul_nonneg (he j) ht]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity [he j])

private theorem sectorInner_self_eq {n : ℕ} (u : Sector n) :
    (sectorInner u u).re = ∫ k, ∑ i, ‖u k i‖ ^ 2 := by
  simp only [sectorInner, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    integral_complex_ofReal, Complex.ofReal_re]

private theorem sectorInner_self_le {n : ℕ} {u v : Sector n} (hu : SymmetricSector u)
    (hv : SymmetricSector v) (h : ∀ k i, ‖u k i‖ ≤ ‖v k i‖) :
    (sectorInner u u).re ≤ (sectorInner v v).re := by
  rw [sectorInner_self_eq, sectorInner_self_eq]
  exact integral_mono
    (integrable_finsetSum _ fun i _ => (hu.1 i).integrable_norm_pow (by decide))
    (integrable_finsetSum _ fun i _ => (hv.1 i).integrable_norm_pow (by decide))
    (fun k => Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h k i) 2)

private theorem sector_norm_sum {H : Hilbert} (S : Sectors H) (v : H.E) :
    HasSum (fun n => (sectorInner (S.wave n v) (S.wave n v)).re) (‖v‖ ^ 2) := by
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] using Complex.hasSum_re (S.inner v v)

private theorem expVec_energy_bound (c : Constants) {H : Hilbert} (S : Sectors H) (m : ℕ)
    {r : Amp} (hr : Amplitude r) (hw : Amplitude (energyWeight c m r)) :
    (S.fock c.hbar).energy.graphBound m (S.expVec r) ‖S.expVec (energyWeight c m r)‖ := by
  let p (e : ℝ) : ℂ := ((1 + e) ^ m : ℝ)
  let u (n : ℕ) := exponentialSector r n
  let v (n : ℕ) := exponentialSector (energyWeight c m r) n
  let g (n : ℕ) (k : Shell n) : Spins n → ℂ := p (freeTotal c.hbar k).1 • u n k
  have hm : Measurable p := by dsimp [p]; fun_prop
  have hmp (n : ℕ) : Measurable (fun k : Shell n => p (freeTotal c.hbar k).1) := by
    simp only [freeTotal_time, p]
    fun_prop
  have hp (n : ℕ) (k : Shell n) (i : Spins n) : ‖g n k i‖ ≤ ‖v n k i‖ := by
    have he (j : Fin n) : 0 ≤ c.hbar * ‖k j‖ := mul_nonneg c.quantum.le (norm_nonneg _)
    have ht : 0 ≤ 1 + ∑ j, c.hbar * ‖k j‖ :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => he j)
    have hb := pow_le_pow_left₀ ht (one_add_sum_le_prod _ he Finset.univ) m
    rw [← Finset.prod_pow] at hb
    have hrw (j : Fin n) : ‖energyWeight c m r (k j) (i j)‖ =
        (1 + c.hbar * ‖k j‖) ^ m * ‖r (k j) (i j)‖ :=
      norm_weightedAmp _ _ (pow_nonneg (add_nonneg zero_le_one (he j)) _)
    simp only [g, u, v, p, Pi.smul_apply, smul_eq_mul, norm_mul, freeTotal_time, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg ht _), exponentialSector, norm_div, norm_prod, hrw,
      Finset.prod_mul_distrib, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hg (n : ℕ) : SymmetricSector (g n) := by
    have hu := exponential_valid hr n
    refine ⟨fun i => ((exponential_valid hw n).1 i).mono
      ((hmp n).aestronglyMeasurable.mul (hu.1 i).aestronglyMeasurable)
      (ae_of_all _ fun k => hp n k i), fun σ => ?_, ?_⟩
    · filter_upwards [hu.2.1 σ] with k hk i
      have hσ : (freeTotal c.hbar (k ∘ σ)).1 = (freeTotal c.hbar k).1 := by
        simp only [freeTotal_time, Function.comp_apply]
        exact Equiv.sum_comp σ (fun j => c.hbar * ‖k j‖)
      simp only [g, Pi.smul_apply, u, hσ, hk i]
    · filter_upwards [hu.2.2] with k hk i j
      exact screen_smul _ (hk i j)
  have hsum := (sector_norm_sum S (S.expVec (energyWeight c m r))).congr_fun
    (fun n => (congrArg Complex.re (sectorInner_congr (S.exponential hw n) (S.exponential hw n))).symm)
  have hle n := sectorInner_self_le (hg n) (exponential_valid hw n) (hp n)
  have hnonneg n : 0 ≤ (sectorInner (g n) (g n)).re := by
    rw [sectorInner_self_eq]
    exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := Summable.of_nonneg_of_le hnonneg hle hsum.summable
  obtain ⟨w, hgw⟩ := S.full g hg hs
  refine ⟨w, ?_, ?_⟩
  · have hgraph : Graph ((S.fock c.hbar).energy.mult p) (S.expVec r) w := by
      refine (S.energy_graph hm _ _).2 fun n => ?_
      filter_upwards [hgw n, S.exponential hr n] with k hk hkr
      rw [hk, hkr]
    simpa only [Spectrum.power, Real.rpow_natCast, p] using hgraph
  · have hwSum := (sector_norm_sum S w).congr_fun
      (fun n => (congrArg Complex.re (sectorInner_congr (hgw n) (hgw n))).symm)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← hwSum.tsum_eq, ← hsum.tsum_eq]
    exact hs.tsum_le_tsum hle hsum.summable

/-- Ordinary coherent vectors are continuous in every integer power of shifted free energy. -/
theorem smooth_coherent_line (c : Constants) {H : Hilbert} (S : Sectors H) {r : Amp}
    (hr : Amplitude r) (he : SmoothEnergy (toEnergy c r)) :
    SmoothFamily (S.fock c.hbar).energy
      (fun s : ℝ => S.displacement (s • r) S.vac) := by
  refine smooth_of_bounds (freeOrbit (S.fock c.hbar) c.quantum).positive
    (ordinary_continuous S hr S.vac) fun m => ?_
  have hw := energyWeight_valid c hr he m
  have hexp : Continuous fun s : ℝ => S.expVec (s • energyWeight c m r) :=
    continuous_iff_continuousAt.mpr fun s =>
      S.expVec_tendsto (line_valid hw) (line_valid hw s) ((line_continuous hw).tendsto s)
  refine ⟨fun s => ‖S.expVec (s • energyWeight c m r)‖, hexp.norm, fun s => ?_⟩
  have hs := line_valid hr s
  have hcomm : energyWeight c m (s • r) = s • energyWeight c m r := by
    funext k
    exact smul_comm ((1 + c.hbar * ‖k‖) ^ m : ℝ) s (r k)
  obtain ⟨w, hg, hb⟩ := expVec_energy_bound c S m hs
    (hcomm.symm ▸ line_valid hw s)
  rw [hcomm] at hb
  let a := Complex.exp (-pairAmp (s • r) (s • r) / 2)
  rw [Sectors.vac, S.displacement_vac hs]
  refine ⟨a • w, ?_, ?_⟩
  · exact QG.Recognition.graphMem.mpr
      (((S.fock c.hbar).energy.power m).graph.smul_mem a (QG.Recognition.graphMem.mp hg))
  · have ha : ‖a‖ ≤ 1 := by
      dsimp only [a]
      rw [pair_norm_sq hs, Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    calc
      ‖a • w‖ = ‖a‖ * ‖w‖ := norm_smul _ _
      _ ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) ha
      _ ≤ _ := hb

end QG.Scalar.Fields
