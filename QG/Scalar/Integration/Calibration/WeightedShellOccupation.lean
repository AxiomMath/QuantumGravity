import QG.Scalar.Integration.Calibration.GaussianCarrierEnergyMoments
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyCoherent

/-! The ordinary shell operator with a measurable weight on each particle. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Integration

open ScalarModel Boson Recognition Spectral Witness

set_option autoImplicit false

/-- The weighted count on each original Cartesian shell. -/
def weightedCountShell {w : Space3 → ℝ} (hw : Measurable w) : ShellObservable ℝ where
  value _ k := ∑ j, w (k j)
  measurable _ := by fun_prop
  perm n σ k := Equiv.sum_comp σ (fun j : Fin n => w (k j))

/-- The state moment of the weighted count has exactly the original shell
weights and density columns. -/
theorem weightedOccupation_eq_shellMoment {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    (ρ : State H) {w : Space3 → ℝ} (hw : Measurable w) :
    weightedOccupation (S.fock ħ) ρ w =
      ∫⁻ e, ENNReal.ofReal e ∂stateLaw ρ ((weightedCountShell hw).spectral S) := by
  simp only [weightedOccupation, stateLaw]
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro j
  rw [(weightedCountShell hw).spectral_law S, lintegral_sum_measure]
  apply tsum_congr
  intro i
  rw [lintegral_map ENNReal.measurable_ofReal ((weightedCountShell hw).label_measurable i)]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [S.coordinate_ae i (ρ.vec j)] with k hk
  rw [hk]
  rfl

/-- The weighted count law is supported on nonnegative values for a
nonnegative one-particle weight. -/
theorem weightedCount_ae_nonnegative {H : Hilbert} (S : Sectors H) {w : Space3 → ℝ}
    (hw : Measurable w) (hω : ∀ k, 0 ≤ w k) (v : H.E) :
    ∀ᵐ e ∂((weightedCountShell hw).spectral S).law v, 0 ≤ e := by
  rw [(weightedCountShell hw).spectral_law S, Measure.ae_sum_iff]
  intro i
  rw [ae_map_iff ((weightedCountShell hw).label_measurable i).aemeasurable
    (show MeasurableSet {x : ℝ | 0 ≤ x} from measurableSet_Ici)]
  apply ae_of_all
  intro k
  change 0 ≤ ∑ j : Fin i.1, w (k j)
  exact Finset.sum_nonneg fun j _ => hω (k j)

private def energyWeightedCountShell (ħ : ℝ) {w : Space3 → ℝ}
    (hw : Measurable w) : ShellObservable (ℝ × ℝ) where
  value n k := ((freeTotal ħ k).1, (weightedCountShell hw).value n k)
  measurable n := (measurable_fst.comp ((ShellObservable.charge ħ).measurable n)).prodMk
    ((weightedCountShell hw).measurable n)
  perm n σ k := by
    apply Prod.ext
    · exact congrArg (fun x : Four => x.1) ((ShellObservable.charge ħ).perm n σ k)
    · exact (weightedCountShell hw).perm n σ k

/-- A weight bounded by the original one-particle energy defines a shell
operator on the physical free-energy graph with the same bound. -/
theorem weightedCount_graph_domination {H : Hilbert} (S : Sectors H) {ħ C : ℝ}
    {w : Space3 → ℝ} (hw : Measurable w) (hC : 0 ≤ C)
    (hWeight : ∀ k, 0 ≤ w k ∧ w k ≤ C * (ħ * ‖k‖))
    {v y : H.E} (h : Graph (S.fock ħ).energy.operator v y) :
    ∃ u, Graph (Spectrum.operator ((weightedCountShell hw).spectral S)) v u ∧ ‖u‖ ≤ C * ‖y‖ := by
  let J := energyWeightedCountShell ħ hw
  let B := J.spectral S
  have hF : Graph (B.mult (freq ∘ Prod.fst)) v y :=
    (J.spectral_graph S (freqMeas.comp measurable_fst) v y).mpr
      ((S.energy_graph freqMeas v y).mp h)
  have hDom : ∀ᵐ x ∂B.law v, ‖(freq ∘ Prod.snd) x‖ ≤ C * ‖(freq ∘ Prod.fst) x‖ := by
    rw [J.spectral_law, Measure.ae_sum_iff]
    intro i
    rw [ae_map_iff (J.label_measurable i).aemeasurable
      (measurableSet_le ((freqMeas.comp measurable_snd).norm)
        ((freqMeas.comp measurable_fst).norm.const_mul C))]
    apply ae_of_all
    intro k
    change ‖((∑ j : Fin i.1, w (k j) : ℝ) : ℂ)‖ ≤ C * ‖((freeTotal ħ k).1 : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => (hWeight (k j)).1)]
    refine (Finset.sum_le_sum fun j _ => (hWeight (k j)).2).trans ?_
    rw [← Finset.mul_sum, freeTotal_time, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hC
  obtain ⟨u, hu, hNorm⟩ := graphOfDomination (freqMeas.comp measurable_snd)
    (freqMeas.comp measurable_fst) hF hC hDom
  exact ⟨u, ((weightedCountShell hw).spectral_graph S freqMeas v u).mpr
    ((J.spectral_graph S (freqMeas.comp measurable_snd) v u).mp hu), hNorm⟩

private theorem coherent_sector_weightedCount (n : ℕ) (w : Space3 → ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hw : Amplitude (weightAmp w g)) :
    sectorInner (exponentialSector f (n+1))
      (fun k i => ((∑ j, w (k j) : ℝ) : ℂ) * exponentialSector g (n+1) k i) =
        pairAmp f (weightAmp w g) *
          sectorInner (exponentialSector f n) (exponentialSector g n) := by
  classical
  let wg := weightAmp w g
  let b := (Real.sqrt (n+1).factorial : ℂ)⁻¹
  let F : Fin (n+1) → Amp := fun _ => f
  let G (j : Fin (n+1)) : Fin (n+1) → Amp := fun i => if i = j then wg else g
  have hG (j : Fin (n+1)) (i : Fin (n+1)) : Amplitude (G j i) := by
    by_cases hi : i = j <;> simp [G, hi, hg, hw, wg]
  have he : (fun k i => ((∑ j, w (k j) : ℝ) : ℂ) * exponentialSector g (n+1) k i) =
      b • ∑ j, productSector (G j) := by
    funext k i
    rw [Complex.ofReal_sum, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hp : productSector (G j) k i =
        w (k j) * productSector (fun _ : Fin (n+1) => g) k i := by
      rw [productSector, productSector,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      have hOthers : (∏ l ∈ Finset.univ.erase j, G j l (k l) (i l)) =
          ∏ l ∈ Finset.univ.erase j, g (k l) (i l) :=
        Finset.prod_congr rfl fun l hl => by simp [G, Finset.ne_of_mem_erase hl]
      rw [hOthers]
      simp only [G, ite_true, wg, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hp, exponential_factor]
    change _ * (b * _) = b * (_ * _)
    ring
  rw [he, exponential_factor, sector_smul_left, sector_smul_right]
  change conj b * (b * sectorInner (productSector F) (∑ j, productSector (G j))) = _
  have hsum : sectorInner (productSector F) (∑ j, productSector (G j)) =
      ∑ j, sectorInner (productSector F) (productSector (G j)) := by
    unfold sectorInner
    simp only [Finset.sum_apply, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins (n+1))))]
    exact integral_finsetSum _ fun j _ => sector_integrable
      (product_mem fun _ => hf) (product_mem (hG j))
  have hpair (j : Fin (n+1)) :
      sectorInner (productSector F) (productSector (G j)) =
        pairAmp f wg * (pairAmp f g)^n := by
    rw [product_inner, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have hOther : (∏ i ∈ Finset.univ.erase j, pairAmp (F i) (G j i)) =
        ∏ _i ∈ Finset.univ.erase j, pairAmp f g :=
      Finset.prod_congr rfl fun i hi => by
        simp only [F, G, ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [hOther, Finset.prod_const]
    simp [Finset.card_erase_of_mem, F, G, mul_comm]
  have hb : conj b * b = ((n+1).factorial : ℂ)⁻¹ := by
    dsimp only [b]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [hsum, ← mul_assoc, hb, exponential_inner]
  simp_rw [hpair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  exact mul_comm _ _

set_option maxHeartbeats 1000000 in
theorem weightedCount_coherent_pair {H : Hilbert} (S : Sectors H)
    {w : Space3 → ℝ} (hMeas : Measurable w)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hw : Amplitude (weightAmp w g))
    {y : H.E} (hy : Graph (Spectrum.operator ((weightedCountShell hMeas).spectral S)) (S.expVec g) y) :
    ⟪S.expVec f, y⟫_ℂ = pairAmp f (weightAmp w g) *
      Complex.exp (pairAmp f g) := by
  let term (n : ℕ) := sectorInner (S.wave n (S.expVec f)) (S.wave n y)
  have hs : HasSum term ⟪S.expVec f, y⟫_ℂ := S.inner _ _
  have hpair (n : ℕ) : term n =
      sectorInner (exponentialSector f n)
        (fun k i => ((∑ j, w (k j) : ℝ) : ℂ) * exponentialSector g n k i) := by
    apply sectorInner_congr (S.exponential hf n)
    filter_upwards [((weightedCountShell hMeas).spectral_graph S freqMeas _ _).mp hy n, S.exponential hg n] with k hk hk'
    rw [hk, hk']
    rfl
  have h₀ : term 0 = 0 := by
    rw [hpair]
    simp [sectorInner]
  have hsum (n : ℕ) := (hpair (n+1)).trans (coherent_sector_weightedCount n w hf hg hw)
  have ht := (exponential_sum f g).mul_left (pairAmp f (weightAmp w g))
  have hTail : Summable (fun n => term (n+1)) := ht.summable.congr (fun n => (hsum n).symm)
  rw [← hs.tsum_eq, tsum_eq_zero_add' hTail, h₀, zero_add]
  exact (tsum_congr hsum).trans ht.tsum_eq


end QG.Scalar.Integration
