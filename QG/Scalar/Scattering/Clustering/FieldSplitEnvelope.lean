import QG.Scalar.Scattering.Transport.FieldSpatialEnvelope
import QG.Scalar.Scattering.Clustering.FieldSplit
import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! Finite sector phase sums carry a common spatial envelope. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

private theorem fieldSpatialEnvelope_of_unit_phase {c : Constants} (x : Realized c)
    (u : ℝ → x.H.E) (N : ℕ) (hN : ∀ n, N < n → ∀ t, x.F.wave n (u t) =ᵐ[volume] 0)
    (phase : ∀ n, ℝ → SignedPhasePartition n → Shell n → ℂ)
    (hphase : ∀ n t p k, ‖phase n t p k‖ = 1)
    (h : ∀ n, ∃ f : SignedPhasePartition n → Sector n,
      (∀ p i, MemLp (fun k => f p k i) 2 volume) ∧
      ∀ t, x.F.wave n (u t) =ᵐ[volume] fun k i => ∑ p, phase n t p k * f p k i) :
    FieldSpatialEnvelope x u := by
  classical
  choose f hf hWave using h
  let P (n : ℕ) (k : Shell n) := (freeTotal c.hbar k).2
  have hP (n : ℕ) : Measurable (P n) :=
    measurable_snd.comp ((Boson.ShellObservable.charge c.hbar).measurable n)
  let A (n : ℕ) (i : Spins n) (k : Shell n) := ∑ p, ‖f n p k i‖
  let D (n : ℕ) (k : Shell n) := ∑ i, (A n i k) ^ 2
  have hA (n : ℕ) (i : Spins n) : MemLp (A n i) 2 volume :=
    memLp_finsetSum Finset.univ fun p _ => (hf n p i).norm
  have hApos (n : ℕ) (i : Spins n) (k : Shell n) : 0 ≤ A n i k :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD (n : ℕ) : Integrable (D n) := by
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    simpa only [Real.norm_of_nonneg (hApos n i _)] using
      (hA n i).integrable_norm_pow (by decide : 2 ≠ 0)
  have hDpos (n : ℕ) (k : Shell n) : 0 ≤ D n k :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  let σ (n : ℕ) := (volume : Measure (Shell n)).withDensity (fun k => ENNReal.ofReal (D n k))
  let μ (n : ℕ) := (σ n).map (P n)
  let _ (n : ℕ) : IsFiniteMeasure (σ n) := isFiniteMeasure_withDensity_ofReal (hD n).2
  let _ (n : ℕ) : IsFiniteMeasure (μ n) := Measure.isFiniteMeasure_map (σ n) (P n)
  refine ⟨∑ n ∈ Finset.range (N+1), μ n, inferInstance, fun t g hg => ?_⟩
  let G (p : Space3) := ‖g p‖ ^ 2
  have hG : Measurable G := hg.1.norm.pow_const 2
  obtain ⟨B, hB⟩ := hg.2
  have hBG (p : Space3) : ‖G p‖ ≤ B^2 := by
    rw [show ‖G p‖ = G p from Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB p) 2
  have hGint (n : ℕ) : Integrable G (μ n) :=
    Integrable.of_bound hG.aestronglyMeasurable (B^2) (.of_forall hBG)
  have hDensity (n : ℕ) : (∫ p, G p ∂μ n) = ∫ k, D n k * G (P n k) := by
    rw [show μ n = (σ n).map (P n) from rfl,
      integral_map (hP n).aemeasurable hG.aestronglyMeasurable]
    change (∫ k, G (P n k) ∂(volume : Measure (Shell n)).withDensity
      (fun k => ENNReal.ofReal (D n k))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ (hD n).aemeasurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun k => by
      change (ENNReal.ofReal (D n k)).toReal • G (P n k) = D n k * G (P n k)
      rw [ENNReal.toReal_ofReal (hDpos n k), smul_eq_mul])
  let v := x.F.charge.bounded (fun P => g P.2) (u t)
  have hCharge : IsBoundedBorel (fun P : Four => g P.2) :=
    ⟨hg.1.comp measurable_snd, B, fun p => hB p.2⟩
  have hDiag (n : ℕ) : (sectorInner (x.F.wave n v) (x.F.wave n v)).re ≤ ∫ p, G p ∂μ n := by
    rw [sectorInner_diag_re, hDensity]
    refine integral_mono_ae
      (integrable_finsetSum _ fun i _ => ((x.F.valid n v).1 i).integrable_norm_pow (by decide))
      ?_ ?_
    · exact ((hD n).bdd_mul (c := B^2) (hG.comp (hP n)).aestronglyMeasurable
        (.of_forall fun k => hBG (P n k))).congr (.of_forall fun k => mul_comm (G (P n k)) (D n k))
    · filter_upwards [fock_charge_bounded_wave x.F hCharge (u t) n, hWave n t]
        with k hTest hk
      have hNorm (i : Spins n) : ‖x.F.wave n (u t) k i‖ ≤ A n i k := by
        rw [show x.F.wave n (u t) k i = ∑ p, phase n t p k * f n p k i from congrFun hk i]
        simpa only [A, norm_mul, hphase, one_mul] using
          norm_sum_le (Finset.univ : Finset (SignedPhasePartition n))
            (fun p => phase n t p k * f n p k i)
      change (∑ i, ‖x.F.wave n v k i‖ ^ 2) ≤ (∑ i, (A n i k)^2) * G (P n k)
      rw [show x.F.wave n v k = g (P n k) • x.F.wave n (u t) k from hTest, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, G]
      rw [mul_comm (‖g (P n k)‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hNorm i) 2) (sq_nonneg _)
  change ‖v‖^2 ≤ ∫ p, G p ∂(∑ n ∈ Finset.range (N+1), μ n)
  rw [integral_finsetSum_measure (fun n _ => hGint n), ← (fock_sector_diagonal_hasSum x.F v).tsum_eq,
    tsum_eq_sum (s := Finset.range (N+1))]
  · exact Finset.sum_le_sum fun n _ => hDiag n
  · intro n hn
    have hn' : N < n := by simp only [Finset.mem_range] at hn; omega
    have hv : x.F.wave n v =ᵐ[volume] 0 := by
      filter_upwards [fock_charge_bounded_wave x.F hCharge (u t) n, hN n hn' t] with k hTest hk
      change x.F.wave n v k = 0
      rw [show x.F.wave n v k = g (P n k) • x.F.wave n (u t) k from hTest,
        show x.F.wave n (u t) k = 0 from hk, smul_zero]
    rw [Boson.sectorInner_congr hv hv]
    simp [sectorInner]

/-- A split output has a finite spatial envelope independent of its dates. -/
theorem SplitOutput.envelope {c : Constants} {x : Realized c} {u : ℝ → x.H.E}
    (hu : SplitOutput x u) : FieldSpatialEnvelope x u := by
  obtain ⟨N, hN, h⟩ := hu
  refine fieldSpatialEnvelope_of_unit_phase x u N hN
    (fun _ t p k => cis (t * splitGap c p k)) (fun _ _ _ _ => Complex.norm_exp_I_mul_ofReal _) ?_
  intro n
  obtain ⟨f, hf, hWave⟩ := h n
  exact ⟨f, hf.finite, hWave⟩

/-- Finite occupation support and square-integrable coefficients also give a
spatial envelope before undoing the signed free flight. -/
theorem fieldSpatialEnvelope_signed {c : Constants} (x : Realized c) (u : ℝ → x.H.E) (N : ℕ)
    (hN : ∀ n, N < n → ∀ t, x.F.wave n (u t) =ᵐ[volume] 0)
    (h : ∀ n, ∃ f : SignedPhasePartition n → Sector n,
      (∀ p i, MemLp (fun k => f p k i) 2 volume) ∧
      ∀ t, x.F.wave n (u t) =ᵐ[volume] signedPhaseSector c t f) :
    FieldSpatialEnvelope x u :=
  fieldSpatialEnvelope_of_unit_phase x u N hN (fun _ t p k => signedPhaseFactor c p t k)
    (fun _ t p k => signedPhaseFactor_norm c p t k) h

end QG.Scalar.Scattering
