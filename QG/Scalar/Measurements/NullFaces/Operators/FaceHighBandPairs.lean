import QG.Scalar.Measurements.NullFaces.Operators.FaceHighBandPhysical
import QG.Scalar.Measurements.NullFaces.Operators.FaceCutWickKernel
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy
import QG.Boson.Removal.Spin

/-! Transfer the physical high-band coefficients to the active momentum
and spin measures of each of the three quadratic normal orderings. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Boson.Removal

open private momenta spinLift spinSet castModes from QG.Boson.Removal.Pair.Lift
open private phasedPlane phasedPlane_eval legValue from QG.Boson.Removal.Pair
open private integral_firstLeg from QG.Boson.Removal.Spin
open private kernel_factors_memLp from QG.Boson.Removal.Normal
open private realPlane_memLp realPlane_square_le from QG.Boson.Removal.Pair.Plane

private def faceHighBandWeight (ω : Space3 → ℝ) (k : Space3) : ℝ :=
  1 + (Real.sqrt (ω k))⁻¹

private def faceHighBandWeightedPlane (ω : Space3 → ℝ) (F : MomentumPair → ℂ) (p : MomentumPair) : ℂ :=
  (faceHighBandWeight ω p.1 : ℂ) * (faceHighBandWeight ω p.2 : ℂ) * F p

private theorem faceWickWeight_pairJoin (ω : Space3 → ℝ) {d e : ℕ} (de : d + e = 2)
    (p : Modes d × Modes e) :
    faceWickWeight ω p.1 * faceWickWeight ω p.2 = faceWickWeight ω (pairJoin de p) := by
  have hc {n k : ℕ} (eq : n = k) (x : Modes n) :
      faceWickWeight ω (castModes eq x) = faceWickWeight ω x := by
    subst k
    rfl
  change _ = faceWickWeight ω (castModes de (joinEquiv d e p))
  rw [hc de, joinEquiv_apply]
  simp only [faceWickWeight, Removal.join, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

private theorem faceWickWeightedKernel_pairLift (ω : Space3 → ℝ) {d e : ℕ}
    (de : d + e = 2) (a b : Component) (F : MomentumPair → ℂ) :
    faceWickWeightedKernel ω (pairLift de a b F) =
      pairLift de a b (faceHighBandWeightedPlane ω F) := by
  funext p
  simp only [faceWickWeightedKernel, ← Complex.ofReal_mul]
  rw [faceWickWeight_pairJoin ω de p]
  change (faceWickWeight ω (pairJoin de p) : ℂ) * spinLift a b F (pairJoin de p) =
    spinLift a b (faceHighBandWeightedPlane ω F) (pairJoin de p)
  generalize pairJoin de p = x
  have hx : faceWickWeight ω x =
      faceHighBandWeight ω (momenta x.1).1 * faceHighBandWeight ω (momenta x.1).2 := by
    simp only [faceWickWeight, Fin.prod_univ_two]
    rfl
  unfold spinLift
  by_cases h : x ∈ spinSet a b
  · simp only [Set.indicator_of_mem h, hx, Complex.ofReal_mul, faceHighBandWeightedPlane]
  · simp only [Set.indicator_of_notMem h, mul_zero]

private theorem faceHighBandWeight_le {ω : Space3 → ℝ} {k : Space3} (hk : 1 ≤ ω k) :
    faceHighBandWeight ω k ≤ 2 := by
  have h : 1 ≤ Real.sqrt (ω k) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hk
  have hinv : (Real.sqrt (ω k))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  unfold faceHighBandWeight
  linarith

private theorem faceHighBandWeightedPlane_apply {ω : Space3 → ℝ} (hm : Measurable ω)
    {h : Space3 → ℝ} {R : ℝ} (hω : ∀ k, R < h k → 1 ≤ ω k) {F : MomentumPair → ℂ}
    (hF : MemLp F 2 volume)
    (hHigh : ∀ p, ¬(R < h p.1 ∧ R < h p.2) → F p = 0) :
    MemLp (faceHighBandWeightedPlane ω F) 2 volume ∧
      (∫ p, ‖faceHighBandWeightedPlane ω F p‖ ^ 2) ≤ 16 * ∫ p, ‖F p‖ ^ 2 := by
  have hm' : Measurable (faceHighBandWeight ω) :=
    measurable_const.add (hm.sqrt.inv)
  have hg : AEStronglyMeasurable (faceHighBandWeightedPlane ω F) volume := by
    apply AEStronglyMeasurable.mul _ hF.aestronglyMeasurable
    exact (((hm'.comp measurable_fst).complex_ofReal).mul
      ((hm'.comp measurable_snd).complex_ofReal)).aestronglyMeasurable
  have hn (k : Space3) : 0 ≤ faceHighBandWeight ω k := by unfold faceHighBandWeight; positivity
  have hb (p : MomentumPair) : ‖faceHighBandWeightedPlane ω F p‖ ≤ 4 * ‖F p‖ := by
    by_cases hp : R < h p.1 ∧ R < h p.2
    · simp only [faceHighBandWeightedPlane, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (mul_le_mul (faceHighBandWeight_le (hω _ hp.1)) (faceHighBandWeight_le (hω _ hp.2))
        (hn _) (by norm_num)).trans_eq (by norm_num)
    · simp only [faceHighBandWeightedPlane, hHigh p hp, mul_zero, norm_zero, le_refl]
  have hMem := (hF.norm.const_mul (4 : ℝ)).mono' hg (ae_of_all _ hb)
  refine ⟨hMem, ?_⟩
  rw [← integral_const_mul]
  apply integral_mono (hMem.integrable_norm_pow (by decide)) ((hF.integrable_norm_pow (by decide)).const_mul _)
  intro p
  calc
    _ ≤ (4 * ‖F p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb p) 2
    _ = _ := by rw [mul_pow]; norm_num

private theorem faceHighBand_firstLeg_support {h : Space3 → ℝ} (R L : ℝ)
    (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3) (u : Amp) (p : MomentumPair)
    (hp : ¬(R < h p.1 ∧ R < h p.2)) :
    firstLeg (a 0) (fun k => faceHighBandSymbol h R L K k a) u p = 0 := by
  have hz : -(-p.1-p.2) - p.1 = p.2 := by abel
  have hNot (hk : ∀ i, R < h (planeTriple (-p.1 - p.2,p.1) i)) : False := by
    have h₁ := hk 1
    have h₂ := hk 2
    change R < h p.1 at h₁
    change R < h (-(-p.1 - p.2) - p.1) at h₂
    exact hp ⟨h₁, hz ▸ h₂⟩
  simp only [firstLeg, faceHighBandSymbol, ite_eq_right hNot, zero_mul]

private theorem faceHighBand_phasedPlane {h : Space3 → ℝ} (he : ∀ k, h (-k) = h k) (R : ℝ)
    (r s : Bool) (a b : Component) {F : MomentumPair → ℂ} (hF : MemLp F 2 volume)
    (hHigh : ∀ p, ¬(R < h p.1 ∧ R < h p.2) → F p = 0) :
    let G := phasedPlane r s a b F
    MemLp G 2 volume ∧ (∫ p, ‖G p‖^2) ≤ ∫ p, ‖F p‖^2 ∧
      ∀ p, ¬(R < h p.1 ∧ R < h p.2) → G p = 0 := by
  have hleg (t : Bool) (k : Space3) : h (reflectLeg t k) = h k := by
    cases t <;> simp [reflectLeg, he]
  let G := phasedPlane r s a b F
  refine ⟨(((realPlane_memLp hF).comp_measurePreserving (reflectPair_preserving r s)).mul_const _).mul_const _,
    ?_, ?_⟩
  · change (∫ p, ‖G p‖^2) ≤ _
    simp only [G, phasedPlane, norm_mul, norm_legPhase, mul_one]
    rw [(reflectPair_preserving r s).integral_comp' (fun p => ‖realPlane F p‖ ^ 2)]
    exact realPlane_square_le hF
  · intro p hp
    have hp' : ¬ (R < h (reflectPair r s p).1 ∧ R < h (reflectPair r s p).2) := by
      simpa only [reflectPair_apply, hleg] using hp
    have hp'' : ¬ (R < h (reflectPair true true (reflectPair r s p)).1 ∧
        R < h (reflectPair true true (reflectPair r s p)).2) := by
      simpa only [reflectPair_apply, hleg] using hp
    simp only [phasedPlane, realPlane, hHigh _ hp', hHigh _ hp'', map_zero, zero_add, zero_div, zero_mul]

/-- Exact coefficient for an individual spin triple in each of the three
quadratic normal orderings. The sum over spins uses counting measure. -/
def faceHighBandSpinPair {d e : ℕ} (de : d + e = 2) (h : Space3 → ℝ) (R L : ℝ)
    (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3) (u : Amp) : Modes d × Modes e → ℂ :=
  pairLift de (a 1) (a 2) (phasedPlane (decide (0 < d)) (decide (1 < d)) (a 1) (a 2)
    (firstLeg (a 0) (fun k => faceHighBandSymbol h R L K k a) u))

theorem faceHighBandSpinPair_weighted {d e : ℕ} (de : d + e = 2) {ω h : Space3 → ℝ}
    (hωm : Measurable ω) (hm : Measurable h) (he : ∀ k, h (-k) = h k)
    (R : ℝ) (hω : ∀ k, R < h k → 1 ≤ ω k) (cut : ShearCut) {C L : ℝ} (hL : 1 ≤ L)
    {K : Shell 3 → Spins 3 → ℂ} (hKm : ∀ a, Measurable fun k => K k a)
    (hK : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio cut k)
    (a : Spins 3) {u : Amp} (hu : Amplitude u) :
    let G := faceHighBandSpinPair de h R L K a u
    MemLp G 2 ((dm d).prod (dm e)) ∧
      MemLp (faceWickWeightedKernel ω G) 2 ((dm d).prod (dm e)) ∧
      (∫ p, ‖faceWickWeightedKernel ω G p‖^2 ∂(dm d).prod (dm e)) ≤
        (16 * (36 * faceFibreConstant C)) * normAmp u ^ 2 := by
  obtain ⟨hf, hfMass⟩ := faceHighBand_firstLeg cut hL hKm hK hm R a hu
  obtain ⟨hP, hPMass, hSupport⟩ := faceHighBand_phasedPlane he R (decide (0 < d)) (decide (1 < d))
    (a 1) (a 2) hf (faceHighBand_firstLeg_support R L K a u)
  obtain ⟨hW, hMass⟩ := faceHighBandWeightedPlane_apply hωm hω hP hSupport
  dsimp only [faceHighBandSpinPair]
  rw [faceWickWeightedKernel_pairLift, pairLift_normSq]
  refine ⟨pairLift_memLp de (a 1) (a 2) hP, pairLift_memLp de (a 1) (a 2) hW, hMass.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hPMass.trans hfMass) (by norm_num)

/-- The coefficient summed over the original momentum and spin triples. -/
def faceHighBandPairKernel {d e : ℕ} (de : d + e = 2) (h : Space3 → ℝ) (R L : ℝ)
    (K : Shell 3 → Spins 3 → ℂ) (u : Amp) (p : Modes d × Modes e) : ℂ :=
  ∑ a : Spins 3, faceHighBandSpinPair de h R L K a u p

/-- The two outgoing weights use the same momentum and spin measure as
the cut Wick operator. The bound uses the unweighted incident (L^2)
norm. No parameter of a selected family is used. -/
theorem faceHighBandPair_weighted {d e : ℕ} (de : d + e = 2) {ω h : Space3 → ℝ}
    (hωm : Measurable ω) (hm : Measurable h) (he : ∀ k, h (-k) = h k)
    (R : ℝ) (hω : ∀ k, R < h k → 1 ≤ ω k) (cut : ShearCut) {C L : ℝ} (hL : 1 ≤ L)
    {K : Shell 3 → Spins 3 → ℂ} (hKm : ∀ a, Measurable fun k => K k a)
    (hK : ∀ k a, ‖K k a‖ ≤ C * resetCutRatio cut k)
    {u : Amp} (hu : Amplitude u) :
    let G := faceHighBandPairKernel de h R L K u
    MemLp G 2 ((dm d).prod (dm e)) ∧
      MemLp (faceWickWeightedKernel ω G) 2 ((dm d).prod (dm e)) ∧
      (∫ p, ‖faceWickWeightedKernel ω G p‖^2 ∂(dm d).prod (dm e)) ≤
        ((Fintype.card (Spins 3) : ℝ)^2 * (16 * (36 * faceFibreConstant C))) * normAmp u ^ 2 := by
  let μ := (dm d).prod (dm e)
  let G := faceHighBandPairKernel de h R L K u
  let F := fun a : Spins 3 => faceWickWeightedKernel ω (faceHighBandSpinPair de h R L K a u)
  let A := (Fintype.card (Spins 3) : ℝ)
  let D := 16 * (36 * faceFibreConstant C)
  have hF (a : Spins 3) :=
    faceHighBandSpinPair_weighted de hωm hm he R hω cut hL hKm hK a hu
  have hG : faceWickWeightedKernel ω G = fun p => ∑ a, F a p := by
    funext p
    simp only [G, F, faceHighBandPairKernel, faceWickWeightedKernel, Finset.mul_sum]
  change MemLp G 2 μ ∧ MemLp (faceWickWeightedKernel ω G) 2 μ ∧
    (∫ p, ‖faceWickWeightedKernel ω G p‖^2 ∂μ) ≤ (A^2 * D) * normAmp u ^ 2
  have hSum : MemLp (fun p => ∑ a, F a p) 2 μ :=
    memLp_finsetSum _ (fun a _ => (hF a).2.1)
  refine ⟨memLp_finsetSum _ (fun a _ => (hF a).1), hG ▸ hSum, ?_⟩
  rw [hG]
  have hI (a : Spins 3) : Integrable (fun p => ‖F a p‖^2) μ :=
    ((hF a).2.1.integrable_norm_pow (by decide))
  calc
    _ ≤ ∫ p, A * ∑ a, ‖F a p‖^2 ∂μ := by
      apply integral_mono (hSum.integrable_norm_pow (by decide))
        ((integrable_finsetSum _ (fun a _ => hI a)).const_mul A)
      intro p
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
    _ = A * ∑ a, ∫ p, ‖F a p‖^2 ∂μ := by
      rw [integral_const_mul, integral_finsetSum _ (fun a _ => hI a)]
    _ ≤ A * ∑ _ : Spins 3, D * normAmp u^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => (hF a).2.2) (by dsimp [A]; positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, A]
      ring

theorem faceHighBandSpinPair_symbol {d e : ℕ} (de : d + e = 2) (h : Space3 → ℝ)
    (R L : ℝ) (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3) (u : Amp)
    (hu : MemLp (firstLeg (a 0) (fun k => faceHighBandSymbol h R L K k a) u) 2 volume)
    (v w : realFrameSpace) :
    symbol (faceHighBandSpinPair de h R L K a u) (configuration v) (configuration w) =
      ((∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => faceHighBandSymbol h R L K k a) u
        (frameRep (if 0 < d then v else w : realFrameSpace))
        (frameRep (if 1 < d then v else w : realFrameSpace)) p).re : ℂ) := by
  let G := firstLeg (a 0) (fun k => faceHighBandSymbol h R L K k a) u
  have he (v w : realFrameSpace) :
      (∫ p, G p * frameRep v p.1 (a 1) * frameRep w p.2 (a 2)) =
        ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => faceHighBandSymbol h R L K k a) u
          (frameRep v) (frameRep w) p := integral_firstLeg _ _ _ _ _ _ _
  have hcases : (d = 2 ∧ e = 0) ∨ (d = 1 ∧ e = 1) ∨ (d = 0 ∧ e = 2) := by omega
  rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp_rw [faceHighBandSpinPair, symbol_pairLift, pairJoin_symm_20]
    rw [ite_eq_left (by decide : 0 < 2), ite_eq_left (by decide : 1 < 2), ← he v v]
    simpa [G, legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval true true (a 1) (a 2) hu v v
  · simp_rw [faceHighBandSpinPair, symbol_pairLift, pairJoin_symm_11]
    rw [ite_eq_left (by decide : 0 < 1), ite_eq_right (by decide : ¬1 < 1), ← he v w]
    simpa [G, legValue, modeProd, Fin.prod_univ_one] using
      phasedPlane_eval true false (a 1) (a 2) hu v w
  · simp_rw [faceHighBandSpinPair, symbol_pairLift, pairJoin_symm_02]
    rw [ite_eq_right (by decide : ¬0 < 0), ite_eq_right (by decide : ¬1 < 0), ← he w w]
    simpa [G, legValue, modeProd, Fin.prod_univ_two, mul_assoc] using
      phasedPlane_eval false false (a 1) (a 2) hu w w

/-- The coherent symbol of the spin sum represents the projected physical
trilinear form. The split selects the $(2,0)$, $(1,1)$ or $(0,2)$ slots. -/
theorem faceHighBandPair_symbol {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    {K : Shell 3 → Spins 3 → ℂ}
    (hK : ∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
      spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep u) (frameRep v) (frameRep w) p).re)
    {h : Space3 → ℝ} (hm : Measurable h) (he : ∀ k, h (-k) = h k) (R : ℝ)
    {d e : ℕ} (de : d + e = 2) (u v w : realFrameSpace)
    (hu : ∀ a : Spins 3, MemLp
      (firstLeg (a 0) (fun k => faceHighBandSymbol h R L K k a) (frameRep u)) 2 volume) :
    symbol (faceHighBandPairKernel de h R L K (frameRep u)) (configuration v) (configuration w) =
      (((6 : ℝ) * A.A (resetDilateReal hL (faceHighBandWhite hm he R u))
        (resetDilateReal hL (faceHighBandWhite hm he R (if 0 < d then v else w)))
        (resetDilateReal hL (faceHighBandWhite hm he R (if 1 < d then v else w)))) : ℂ) := by
  have hmem (a : Spins 3) :
      MemLp (faceHighBandSpinPair de h R L K a (frameRep u)) 2 ((dm d).prod (dm e)) := by
    apply pairLift_memLp
    exact (((realPlane_memLp (hu a)).comp_measurePreserving
      (reflectPair_preserving (decide (0 < d)) (decide (1 < d)))).mul_const _).mul_const _
  have hIntegrable (a : Spins 3) : Integrable (fun p : Modes d × Modes e =>
      faceHighBandSpinPair de h R L K a (frameRep u) p *
        (conj (modeProd (configuration v) p.1) * modeProd (configuration w) p.2))
      ((dm d).prod (dm e)) :=
    (hmem a).integrable_mul (kernel_factors_memLp (config_valid v) (config_valid w))
  calc
    _ = ∑ a : Spins 3,
        symbol (faceHighBandSpinPair de h R L K a (frameRep u)) (configuration v) (configuration w) := by
      simp only [symbol, faceHighBandPairKernel, mul_assoc, Finset.sum_mul]
      exact integral_finsetSum _ (fun a _ => hIntegrable a)
    _ = _ := by
      rw [← Complex.ofReal_mul, ← faceHighBandSymbol_trilinear A hL hK hm he R u
        (if 0 < d then v else w) (if 1 < d then v else w)]
      simp only [faceHighBandSpinPair_symbol de h R L K _ _ (hu _) v w, Complex.re_sum,
        Complex.ofReal_sum]

set_option maxHeartbeats 500000 in
/-- The normalized installed tensor, with the genuine sharp band in
physical energy and with both dyadic outgoing inverse-half weights.
The same constant works for every regulator and threshold at least one
and every incident profile in every finite selected family. -/
theorem facePhysicalHighBand_pair_fibre (c : Constants) :
    ∃ C > (0 : ℝ), ∀ A : Shear c, ∃ K : Shell 3 → Spins 3 → ℂ,
      (∀ k a (σ : Equiv.Perm (Fin 3)), K (k ∘ σ) (a ∘ σ) = K k a) ∧
      (∀ u v w, A.A u v w = (∑ a : Spins 3, ∫ p,
        spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
          (frameRep u) (frameRep v) (frameRep w) p).re) ∧
      ∀ {L R : ℝ} (hL : 1 ≤ L), 1 ≤ R → ∀ {d e : ℕ} (de : d + e = 2),
        let h := fun k : Space3 => c.hbar * ‖k‖
        let hm : Measurable h := by dsimp [h]; fun_prop
        let he : ∀ k, h (-k) = h k := by simp [h]
        let G := faceHighBandPairKernel de h R L K
        let ω := faceDyadicSymbol c.hbar R
        let Q := fun u => resetDilateReal (zero_lt_one.trans_le hL) (faceHighBandWhite hm he R u)
        (∀ u : Amp, Amplitude u →
          MemLp (G u) 2 ((dm d).prod (dm e)) ∧
          MemLp (faceWickWeightedKernel ω (G u)) 2 ((dm d).prod (dm e)) ∧
          (∫ p, ‖faceWickWeightedKernel ω (G u) p‖^2 ∂(dm d).prod (dm e)) ≤ C * normAmp u ^ 2) ∧
        ∀ u v w : realFrameSpace,
          symbol (G (frameRep u)) (configuration v) (configuration w) =
            (((6 : ℝ) * A.A (Q u) (Q (if 0 < d then v else w)) (Q (if 1 < d then v else w))) : ℂ) := by
  obtain ⟨D, _, hD⟩ := resetPhysicalSymbol_exists c
  let C := (Fintype.card (Spins 3) : ℝ)^2 * (16 * (36 * faceFibreConstant D))
  have hC : 0 ≤ C := by
    have := faceFibreConstant_nonneg D
    dsimp [C]
    positivity
  refine ⟨C+1, by linarith, fun A => ?_⟩
  obtain ⟨K, hKm, hSymm, hK, hId⟩ := hD A
  refine ⟨K, hSymm, hId, fun {L R} hL hR {d e} de => ?_⟩
  let h := fun k : Space3 => c.hbar * ‖k‖
  have hm : Measurable h := by dsimp [h]; fun_prop
  have he (k : Space3) : h (-k) = h k := by simp [h]
  have hω (k : Space3) (hk : R < h k) : 1 ≤ faceDyadicSymbol c.hbar R k :=
    (hR.trans hk.le).trans ((faceDyadicRound_bounds (zero_lt_one.trans_le hR)
      (mul_nonneg c.quantum.le (norm_nonneg k))).1)
  constructor
  · intro u hu
    obtain ⟨hMem, hW, hMass⟩ := faceHighBandPair_weighted de (faceDyadicSymbol_measurable c.hbar R)
      hm he R hω A.cut hL hKm hK hu
    exact ⟨hMem, hW, hMass.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (sq_nonneg _))⟩
  · intro u v w
    exact faceHighBandPair_symbol A (zero_lt_one.trans_le hL) hId hm he R de u v w
      (fun a => (faceHighBand_firstLeg A.cut hL hKm hK hm R a (frameRep_real u).1).1)

end QG.Scalar.Laboratory
