import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel

/-! Integration of the uncut strong contraction with the smaller input
carrying the square-integrable radial factor. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol
open private spinTriple_slots from QG.Boson.WhiteSymbol.Symmetry

private theorem trialShearSpin_integrable_bound {K : Shell 3 → ℂ} {M : Space3 → ℝ}
    (hK : Measurable K) (hM : MemLp M 2 volume) (hM₀ : ∀ k, 0 ≤ M k)
    (hbound : ∀ k, ‖K k‖ ≤ if ‖k 0‖ ≤ ‖k 1‖ then M (k 0) else M (k 1))
    (a b d : Component) {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hh : Amplitude h) :
    Integrable (spinTriple a b d K f g h) ∧
      ‖∫ p, spinTriple a b d K f g h p‖ ≤
        2 * Real.sqrt (∫ k, M k ^ 2) * normAmp f * normAmp g * normAmp h := by
  let L (k : Shell 3) := if ‖k 0‖ ≤ ‖k 1‖ then K k else 0
  let U (k : Shell 3) := if ‖k 0‖ ≤ ‖k 1‖ then 0 else K k
  let swap := Equiv.swap (0 : Fin 3) 1
  let L' (k : Shell 3) := L (k ∘ swap)
  have hm : MeasurableSet {k : Shell 3 | ‖k 0‖ ≤ ‖k 1‖} :=
    measurableSet_le ((measurable_pi_apply 0).norm) ((measurable_pi_apply 1).norm)
  have hLm : Measurable L := Measurable.ite hm hK measurable_const
  have hUm : Measurable U := Measurable.ite hm measurable_const hK
  have hL'm : Measurable L' := hLm.comp (Measurable.of_eval fun j => measurable_pi_apply (swap j))
  have hb₁ (k : Shell 3) : ‖L k‖ ≤ M (k 0) := by
    by_cases hk : ‖k 0‖ ≤ ‖k 1‖
    · simpa only [L, ite_eq_left hk] using hbound k
    · simpa only [L, ite_eq_right hk, norm_zero] using hM₀ (k 0)
  have hb₂ (k : Shell 3) : ‖U k‖ ≤ M (k 1) := by
    by_cases hk : ‖k 0‖ ≤ ‖k 1‖
    · simpa only [U, ite_eq_left hk, norm_zero] using hM₀ (k 1)
    · simpa only [U, ite_eq_right hk] using hbound k
  have hb₁' (k : Shell 3) : ‖L' k‖ ≤ M (k 1) := by
    convert hb₁ (k ∘ swap) using 1
    simp [swap]
  let S (p : Space3 × Space3) := (p.2, p.1)
  have hS : MeasurePreserving S volume volume := plane_pair 1 0 (by decide)
  have he (p : Space3 × Space3) :
      spinTriple a b d L f g h p = spinTriple b a d L' g f h (S p) := by
    have hr : -p.2 - p.1 = -p.1 - p.2 := by abel
    have hp : planeTriple (S p) ∘ swap = planeTriple p := by
      funext j
      fin_cases j
      · rfl
      · rfl
      · exact hr
    simp only [spinTriple, S, L', hp, hr]
    ring
  have hI := spinTriple_integrable b a d hL'm hM hb₁' hg hf hh
  have hJ := spinTriple_integrable a b d hUm hM hb₂ hf hg hh
  have hL : Integrable (spinTriple a b d L f g h) := by
    exact (hS.integrable_comp_of_integrable hI).congr
      (Eventually.of_forall fun p => (he p).symm)
  have hsplitK (k : Shell 3) : K k = L k + U k := by
    by_cases hk : ‖k 0‖ ≤ ‖k 1‖ <;> simp [L, U, hk]
  have hsplit (p : Space3 × Space3) : spinTriple a b d K f g h p =
      spinTriple a b d L f g h p + spinTriple a b d U f g h p := by
    simp only [spinTriple, hsplitK (planeTriple p), add_mul]
  constructor
  · exact (hL.add hJ).congr (Eventually.of_forall fun p => (hsplit p).symm)
  · simp_rw [hsplit]
    rw [integral_add hL hJ]
    refine (norm_add_le _ _).trans ?_
    have hL' : (∫ p, spinTriple a b d L f g h p) = ∫ p, spinTriple b a d L' g f h p := by
      simp_rw [he]
      exact plane_integral_comp hS hI.aestronglyMeasurable
    rw [hL']
    exact (add_le_add (spinTriple_bound b a d hL'm hM hb₁' hg hf hh)
      (spinTriple_bound a b d hUm hM hb₂ hf hg hh)).trans_eq (by ring)

section Form

variable {K : Shell 3 → Spins 3 → ℂ} {M : Space3 → ℝ}
variable (hK : ∀ a, Measurable (fun k => K k a)) (hM : MemLp M 2 volume)
  (hM₀ : ∀ k, 0 ≤ M k)
  (hbound : ∀ k a, ‖K k a‖ ≤ if ‖k 0‖ ≤ ‖k 1‖ then M (k 0) else M (k 1))

private def shearIntegrand (K : Shell 3 → Spins 3 → ℂ) (a : Spins 3)
    (v : Fin 3 → Amp) (p : Space3 × Space3) : ℂ :=
  K (planeTriple p) a * ∏ j, v j (planeTriple p j) (a j)

private theorem shearIntegrand_eq (a : Spins 3) (v : Fin 3 → Amp) :
    shearIntegrand K a v = spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
      (v 0) (v 1) (v 2) := by
  funext p
  exact (spinTriple_slots K v a p).symm

private theorem shearIntegrand_update [DecidableEq (Fin 3)] (a : Spins 3) (v : Fin 3 → Amp)
    (i : Fin 3) (w : Amp) (p : Space3 × Space3) :
    shearIntegrand K a (Function.update v i w) p =
      (K (planeTriple p) a * ∏ j ∈ Finset.univ.erase i, v j (planeTriple p j) (a j)) *
        w (planeTriple p i) (a i) := by
  classical
  have he : (fun j => Function.update v i w j (planeTriple p j) (a j)) =
      Function.update (fun j => v j (planeTriple p j) (a j)) i (w (planeTriple p i) (a i)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  rw [shearIntegrand, he, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  ring

private def shearValue (K : Shell 3 → Spins 3 → ℂ) (v : Fin 3 → realFrameSpace) : ℝ :=
  (∑ a, ∫ p, shearIntegrand K a (fun j => frameRep (v j)) p).re

include hK hM hM₀ hbound

private theorem shearIntegrand_integrable (a : Spins 3) (v : Fin 3 → realFrameSpace) :
    Integrable (shearIntegrand K a (fun j => frameRep (v j))) := by
  rw [shearIntegrand_eq]
  exact (trialShearSpin_integrable_bound (hK a) hM hM₀ (fun k => hbound k a) (a 0) (a 1) (a 2)
    (frameRep_real (v 0)).1 (frameRep_real (v 1)).1 (frameRep_real (v 2)).1).1

private theorem shearValue_norm (v : Fin 3 → realFrameSpace) :
    ‖shearValue K v‖ ≤
      (Fintype.card (Spins 3) * (2 * Real.sqrt (∫ k, M k ^ 2))) * ∏ j, ‖v j‖ := by
  have he (u : realFrameSpace) : normAmp (frameRep u) = ‖u‖ := by
    rw [normAmp, realFrame_pair_rep, Complex.ofReal_re, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  have h (a : Spins 3) : ‖∫ p, shearIntegrand K a (fun j => frameRep (v j)) p‖ ≤
      (2 * Real.sqrt (∫ k, M k ^ 2)) * ∏ j, ‖v j‖ := by
    rw [shearIntegrand_eq, Fin.prod_univ_three]
    have hb := (trialShearSpin_integrable_bound (hK a) hM hM₀ (fun k => hbound k a) (a 0) (a 1) (a 2)
      (frameRep_real (v 0)).1 (frameRep_real (v 1)).1 (frameRep_real (v 2)).1).2
    simpa only [he, mul_assoc] using hb
  rw [shearValue, Real.norm_eq_abs]
  exact ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _)).trans <|
    (Finset.sum_le_sum fun a _ => h a).trans_eq (by simp [mul_assoc])

omit hK hM hM₀ hbound in
private theorem shearIntegrand_frame_update [DecidableEq (Fin 3)] (a : Spins 3) (v : Fin 3 → realFrameSpace)
    (i : Fin 3) (w : realFrameSpace) :
    shearIntegrand K a (fun j => frameRep (Function.update v i w j)) =
      shearIntegrand K a (Function.update (fun j => frameRep (v j)) i (frameRep w)) := by
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [Function.update_of_ne hj]

/-- The spin integrals define an actual continuous real trilinear form.
No output annulus is imposed. -/
def trialShearStrongForm : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ↥realFrameSpace) ℝ := by
  let A : MultilinearMap ℝ (fun _ : Fin 3 => ↥realFrameSpace) ℝ :=
    { toFun := shearValue K
      map_update_add' := by
        intro _ v i u w
        have he (a : Spins 3) :
            shearIntegrand K a (fun j => frameRep (Function.update v i (u + w) j)) =ᵐ[volume]
              shearIntegrand K a (fun j => frameRep (Function.update v i u j)) +
                shearIntegrand K a (fun j => frameRep (Function.update v i w j)) := by
          filter_upwards [(plane_leg_quasiMeasurePreserving i).ae (frameRep_add u w)] with p hp
          have hpa : frameRep (↑(u + w) : RealFrameAmbient) (planeTriple p i) (a i) =
              frameRep u (planeTriple p i) (a i) + frameRep w (planeTriple p i) (a i) :=
            congrFun hp (a i)
          simp only [shearIntegrand_frame_update, shearIntegrand_update, Pi.add_apply]
          rw [hpa, mul_add]
        have hi (a : Spins 3) := (integral_congr_ae (he a)).trans
          (integral_add (shearIntegrand_integrable hK hM hM₀ hbound a (Function.update v i u))
            (shearIntegrand_integrable hK hM hM₀ hbound a (Function.update v i w)))
        simp only [shearValue, hi, Finset.sum_add_distrib, Complex.add_re]
      map_update_smul' := by
        intro _ v i t w
        have he (a : Spins 3) :
            shearIntegrand K a (fun j => frameRep (Function.update v i (t • w) j)) =ᵐ[volume]
              (t : ℂ) • shearIntegrand K a (fun j => frameRep (Function.update v i w j)) := by
          filter_upwards [(plane_leg_quasiMeasurePreserving i).ae (frameRep_real_smul t w)] with p hp
          have hpa := congrFun hp (a i)
          simp only [shearIntegrand_frame_update, shearIntegrand_update, Pi.smul_apply, smul_eq_mul]
          rw [hpa]
          simp only [Pi.smul_apply, Complex.real_smul]
          ring
        have hi (a : Spins 3) := (integral_congr_ae (he a)).trans (integral_smul (t : ℂ) _)
        simp only [shearValue, hi, smul_eq_mul, ← Finset.mul_sum, Complex.re_ofReal_mul] }
  exact A.mkContinuous _ (shearValue_norm hK hM hM₀ hbound)

theorem trialShearStrongForm_apply (v : Fin 3 → realFrameSpace) :
    trialShearStrongForm hK hM hM₀ hbound v =
      (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
        (frameRep (v 0)) (frameRep (v 1)) (frameRep (v 2)) p).re := by
  change shearValue K v = _
  simp only [shearValue, shearIntegrand_eq]

end Form

end QG.Scalar.Scattering
