import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickWeyl
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickPairing
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickFourthCount

/-! The finite double sum is the pairing of the entire occupation waves. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace QG.Scalar.Laboratory
open ScalarModel Boson Boson.Removal

variable {ι : Type*}

/-- A normalized occupation profile with the two groups of slots left
ordered. The first group survives the pairing. -/
def enclosureWickMixed (u r : ℕ) (s : Finset ι) (c : ι → ℂ) (a f : ι → Amp) :
    Sector (u+r) :=
  fun p σ => ∑ i ∈ s, (c i / (Real.sqrt (u+r).factorial : ℂ)) *
    productSector (Fin.append (fun _ : Fin u => a i) (fun _ : Fin r => f i)) p σ

def enclosurePowerWave {n : ℕ} (f : Amp) (p : Modes n) : ℂ :=
  productSector (fun _ : Fin n => f) p.1 p.2

private theorem wickMixed_join {u r : ℕ} (s : Finset ι) (c : ι → ℂ) (a f : ι → Amp)
    (x : Modes u) (z : Modes r) :
    enclosureWickMixed u r s c a f (join x z).1 (join x z).2 =
      ∑ i ∈ s, (c i / (Real.sqrt (u+r).factorial : ℂ)) * enclosurePowerWave (a i) x * enclosurePowerWave (f i) z := by
  unfold enclosureWickMixed
  apply Finset.sum_congr rfl
  intro i _
  simp only [join, enclosurePowerWave, productSector, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, mul_assoc]

private theorem waveMemLp_of_spin {n : ℕ} {U : Sector n}
    (hU : ∀ a, MemLp (fun k => U k a) 2 volume) :
    MemLp (fun p : Modes n => U p.1 p.2) 2 (dm n) := by
  classical
  let S (a : Spins n) : Set (Modes n) := Prod.snd ⁻¹' {a}
  have he (p : Modes n) : U p.1 p.2 = ∑ a, (S a).indicator (fun q => U q.1 a) p := by
    rw [Finset.sum_eq_single_of_mem p.2 (Finset.mem_univ _)]
    · simp [S]
    · intro a _ ha
      simp [S, Ne.symm ha]
  have hm : AEStronglyMeasurable (fun p : Modes n => U p.1 p.2) (dm n) := by
    simp_rw [he]
    exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      ((hU a).aestronglyMeasurable.comp_fst).indicator (measurable_snd (measurableSet_singleton a))
  rw [memLp_two_iff_integrable_sq_norm hm]
  apply (integrable_prod_iff (hm.norm.pow 2)).2
  refine ⟨ae_of_all _ (fun k => integrable_count_iff.2 (hasSum_fintype _).summable), ?_⟩
  simp only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), integral_count]
  exact integrable_finsetSum _ fun a _ => (hU a).integrable_norm_pow (by decide)

theorem enclosureWickMixed_memLp (u r : ℕ) (s : Finset ι) (c : ι → ℂ) {a f : ι → Amp}
    (ha : ∀ i ∈ s, Amplitude (a i)) (hf : ∀ i ∈ s, Amplitude (f i)) :
    MemLp (fun p : Modes (u+r) => enclosureWickMixed u r s c a f p.1 p.2) 2 (dm (u+r)) := by
  apply waveMemLp_of_spin
  intro σ
  exact memLp_finsetSum _ fun i hi => (product_mem
    (fun n => Fin.addCases (motive := fun n => Amplitude
      (Fin.append (fun _ : Fin u => a i) (fun _ : Fin r => f i) n))
      (fun j => by simpa only [Fin.append_left] using ha i hi)
      (fun j => by simpa only [Fin.append_right] using hf i hi) n) σ).const_mul _

private theorem powerPair_integrable {r : ℕ} {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    Integrable (fun p : Modes r => conj (enclosurePowerWave f p) * enclosurePowerWave g p) (dm r) :=
  (waveMemLp_of_spin (product_mem (fun _ => hf))).star.integrable_mul
    (waveMemLp_of_spin (product_mem (fun _ => hg)))

private theorem powerPair_integral {r : ℕ} {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    ∫ p : Modes r, conj (enclosurePowerWave f p) * enclosurePowerWave g p ∂dm r = pairAmp f g ^ r := by
  rw [dm, integral_prod _ (powerPair_integrable hf hg)]
  simp only [integral_count, enclosurePowerWave]
  change sectorInner (productSector (fun _ : Fin r => f)) (productSector (fun _ : Fin r => g)) = _
  simp only [product_inner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact cross-index Wick identity on the occupied momentum and spin
tensors, including both complex coefficients and the common paired
one-particle inner product. -/
theorem enclosureWickPair_mixed {u v r : ℕ} (s : Finset ι) (c : ι → ℂ)
    (a b f : ι → Amp) (hf : ∀ i ∈ s, Amplitude (f i)) (x : Modes u) (y : Modes v) :
    enclosureWickPair (enclosureWickMixed u r s c a f) (enclosureWickMixed v r s c b f)
        (join x y).1 (join x y).2 =
      ∑ i ∈ s, ∑ j ∈ s,
        (conj (c i / (Real.sqrt (u+r).factorial : ℂ)) *
          (c j / (Real.sqrt (v+r).factorial : ℂ)) *
          conj (enclosurePowerWave (a i) x) * enclosurePowerWave (b j) y) *
          pairAmp (f i) (f j) ^ r := by
  have hxy : (joinEquiv u v).symm (join x y) = (x,y) := by
    rw [← joinEquiv_apply (x,y), MeasurableEquiv.symm_apply_apply]
  simp only [enclosureWickPair, hxy, wickMixed_join, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  let C (i j : ι) := conj (c i / (Real.sqrt (u+r).factorial : ℂ)) *
    (c j / (Real.sqrt (v+r).factorial : ℂ)) *
    conj (enclosurePowerWave (a i) x) * enclosurePowerWave (b j) y
  have hmul : ∀ z : Modes r,
      (∑ j ∈ s, ∑ i ∈ s,
        conj (c i / (Real.sqrt (u+r).factorial : ℂ)) * conj (enclosurePowerWave (a i) x) *
          conj (enclosurePowerWave (f i) z) *
          (c j / (Real.sqrt (v+r).factorial : ℂ) * enclosurePowerWave (b j) y * enclosurePowerWave (f j) z)) =
      ∑ i ∈ s, ∑ j ∈ s, C i j * (conj (enclosurePowerWave (f i) z) * enclosurePowerWave (f j) z) := by
    intro z
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold C; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hmul)]
  have hi (i j : ι) (hi : i ∈ s) (hj : j ∈ s) :
      Integrable (fun z : Modes r =>
        C i j * (conj (enclosurePowerWave (f i) z) * enclosurePowerWave (f j) z)) (dm r) :=
    (powerPair_integrable (hf i hi) (hf j hj)).const_mul _
  rw [integral_finsetSum _ (fun i hi' => integrable_finsetSum _ fun j hj => hi i j hi' hj)]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ (fun j hj => hi i j hi' hj)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, powerPair_integral (hf i hi') (hf j hj)]

theorem enclosureWickMixed_pure (u r : ℕ) (s : Finset ι) (c : ι → ℂ) (f : ι → Amp) :
    enclosureWickMixed u r s c f f = ∑ i ∈ s, c i • exponentialSector (f i) (u+r) := by
  funext k σ
  simp only [enclosureWickMixed, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, exponentialSector]
  apply Finset.sum_congr rfl
  intro i _
  have h : Fin.append (fun _ : Fin u => f i) (fun _ : Fin r => f i) = fun _ => f i := by
    funext j
    exact Fin.addCases (motive := fun j => Fin.append (fun _ : Fin u => f i)
      (fun _ : Fin r => f i) j = f i) (fun l => Fin.append_left _ _ l)
      (fun l => Fin.append_right _ _ l) j
  rw [h]
  unfold productSector
  ring

theorem enclosureWeyl_occupation_mixed {H : Hilbert} {hbar : ℝ}
    (F : Fock H hbar) (u r : ℕ) (s : Finset ι) (c : ι → ℂ) (f : ι → Amp)
    (hf : ∀ i ∈ s, Amplitude (f i)) :
    F.wave (u+r) ((∑ i ∈ s, c i • enclosureWeyl F (f i)) F.o) =ᵐ[volume]
      enclosureWickMixed u r s c f f := by
  rw [enclosureWickMixed_pure]
  exact enclosureWeyl_sum_wave F s c f hf (u+r)

end QG.Scalar.Laboratory
