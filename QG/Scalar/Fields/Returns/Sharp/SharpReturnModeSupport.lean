import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount
import QG.Scalar.Fields.Returns.Sharp.SharpRowAnnular

/-! Ordinary displacement preserves simultaneous scalar and tensor support
on the completed Fock space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

private def allowed (U V : Set Space3) (k : Space3) (i : Component) : Prop :=
  k ∈ if i = sc then U else V

private def modeCut (U V : Set Space3) (g : Amp) : Amp :=
  fun k i => if allowed U V k i then g k i else 0

private def shellCut (U V : Set Space3) {n : ℕ} (g : Sector n) : Sector n :=
  fun k σ => if ∀ j, allowed U V (k j) (σ j) then g k σ else 0

private theorem allowed_measurable {U V : Set Space3} (hU : MeasurableSet U)
    (hV : MeasurableSet V) (i : Component) : MeasurableSet {k | allowed U V k i} := by
  by_cases hi : i = sc
  · simpa [allowed,hi] using hU
  · simpa [allowed,hi] using hV

private theorem modeCut_valid {U V : Set Space3} (hU : MeasurableSet U)
    (hV : MeasurableSet V) {g : Amp} (hg : Amplitude g) : Amplitude (modeCut U V g) := by
  refine ⟨fun i => (hg.1 i).indicator (allowed_measurable hU hV i).nullMeasurableSet,?_⟩
  filter_upwards [hg.2] with k hk
  by_cases h : k ∈ V
  · simpa [Screen,modeCut,allowed,tt,sc,h] using hk
  · simp [Screen,modeCut,allowed,tt,sc,h]

private theorem shellAllowed_measurable {U V : Set Space3} (hU : MeasurableSet U)
    (hV : MeasurableSet V) {n : ℕ} (σ : Spins n) :
    MeasurableSet {k : Shell n | ∀ j, allowed U V (k j) (σ j)} := by
  have he : {k : Shell n | ∀ j, allowed U V (k j) (σ j)} =
      ⋂ j, (fun k : Shell n => k j) ⁻¹' {k | allowed U V k (σ j)} := by
    ext k
    simp
  rw [he]
  exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (allowed_measurable hU hV _)

private theorem shellCut_valid {U V : Set Space3} (hU : MeasurableSet U)
    (hV : MeasurableSet V) {n : ℕ} {g : Sector n} (hg : SymmetricSector g) :
    SymmetricSector (shellCut U V g) := by
  refine ⟨fun σ => ?_, ?_, ?_⟩
  · have he : (fun k => shellCut U V g k σ) =
        {k | ∀ j, allowed U V (k j) (σ j)}.indicator (fun k => g k σ) := by
      funext k
      by_cases h : ∀ j, allowed U V (k j) (σ j) <;> simp [shellCut,Set.indicator,h]
    rw [he]
    exact (hg.1 σ).indicator (shellAllowed_measurable hU hV σ).nullMeasurableSet
  · intro τ
    filter_upwards [hg.2.1 τ] with k hk σ
    have he : (∀ j, allowed U V ((k ∘ τ) j) ((σ ∘ τ) j)) ↔
        ∀ j, allowed U V (k j) (σ j) := by
      constructor
      · intro h j
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (τ.symm j)
      · exact fun h j => h (τ j)
    rw [shellCut,shellCut,if_congr he (hk σ) rfl]
  · filter_upwards [hg.2.2] with k hk σ j
    let p := (∀ l, l ≠ j → allowed U V (k l) (σ l)) ∧ k j ∈ V
    have he (r s : Axis) :
        (∀ l, allowed U V (k l) (Function.update σ j (tt r s) l)) ↔ p := by
      constructor
      · intro h
        exact ⟨fun l hl => by simpa [Function.update_of_ne hl] using h l,
          by simpa [allowed,tt,sc] using h j⟩
      · intro h l
        by_cases hl : l = j
        · subst l
          simpa [allowed,tt,sc] using h.2
        · simpa [Function.update_of_ne hl] using h.1 l hl
    by_cases hp : p
    · simpa [Screen,shellCut,he,hp] using hk σ j
    · simp [Screen,shellCut,he,hp]

private theorem shellCut_pair {U V : Set Space3} {n : ℕ} (f g : Sector n) :
    sectorInner f (shellCut U V g) = sectorInner (shellCut U V f) g := by
  apply integral_congr_ae
  exact ae_of_all _ fun k => Finset.sum_congr rfl fun σ _ => by
    by_cases h : ∀ j, allowed U V (k j) (σ j) <;> simp [shellCut,h]

private theorem shellInner_self_real {n : ℕ} {g : Sector n} :
    (sectorInner g g).re = ∫ k, ∑ σ, ‖g k σ‖^2 := by
  have he : sectorInner g g = ((∫ k, ∑ σ, ‖g k σ‖^2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by simp [Complex.conj_mul',Complex.ofReal_sum]
  rw [he,Complex.ofReal_re]

private theorem shellCut_exists (S : Sectors H) {U V : Set Space3}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (v : H.E) :
    ∃ w : H.E, ∀ n, S.wave n w =ᵐ[volume] shellCut U V (S.wave n v) := by
  let f (n : ℕ) := shellCut U V (S.wave n v)
  have hf (n : ℕ) : SymmetricSector (f n) := shellCut_valid hU hV (S.valid n v)
  apply S.full f hf
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (Complex.hasSum_re (S.inner v v)).summable
  · rw [shellInner_self_real]
    exact integral_nonneg fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
  · rw [shellInner_self_real, shellInner_self_real]
    refine integral_mono (sectorMass_integrable (hf n)) (sectorMass_integrable (S.valid n v)) ?_
    intro k
    exact Finset.sum_le_sum fun σ _ => by
      by_cases h : ∀ j, allowed U V (k j) (σ j) <;> simp [f,shellCut,h]

private theorem shellCut_exponential (U V : Set Space3) (g : Amp) (n : ℕ) :
    shellCut U V (exponentialSector g n) = exponentialSector (modeCut U V g) n := by
  funext k σ
  by_cases h : ∀ j, allowed U V (k j) (σ j)
  · simp [shellCut,exponentialSector,modeCut,h]
  · obtain ⟨j,hj⟩ := not_forall.mp h
    rw [shellCut,ite_eq_right h,exponentialSector]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (show modeCut U V g (k j) (σ j) = 0 by
      simp [modeCut,hj]),zero_div]

private theorem shellCut_coherent_pair (S : Sectors H) {U V : Set Space3}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    {v w : H.E} (hw : ∀ n, S.wave n w =ᵐ[volume] shellCut U V (S.wave n v))
    {g : Amp} (hg : Amplitude g) :
    ⟪S.expVec g,w⟫_ℂ = ⟪S.expVec (modeCut U V g),v⟫_ℂ := by
  rw [← (S.inner (S.expVec g) w).tsum_eq,← (S.inner (S.expVec (modeCut U V g)) v).tsum_eq]
  apply tsum_congr
  intro n
  rw [sectorInner_congr (S.exponential hg n) (hw n),shellCut_pair,shellCut_exponential,
    sectorInner_congr (S.exponential (modeCut_valid hU hV hg) n) EventuallyEq.rfl]

/-- A kick supported in the same measurable momentum sets as the incident
state, separately for scalar and tensor modes, preserves those sets. -/
theorem sharpReturn_displacement_preserves_modes (S : Sectors H) {U V : Set Space3}
    (hU : MeasurableSet U) (hV : MeasurableSet V) {f : Amp} (hf : Amplitude f)
    (hfSupp : ∀ᵐ k ∂volume, ∀ i, f k i ≠ 0 → k ∈ if i = sc then U else V)
    {v : H.E} (hv : ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n v k σ ≠ 0 →
      ∀ j, k j ∈ if σ j = sc then U else V) :
    ∀ n, ∀ᵐ k ∂volume, ∀ σ, S.wave n (S.displacement f v) k σ ≠ 0 →
      ∀ j, k j ∈ if σ j = sc then U else V := by
  let u := S.displacement f v
  obtain ⟨w,hw⟩ := shellCut_exists S hU hV u
  have hv' (n : ℕ) : S.wave n v =ᵐ[volume] shellCut U V (S.wave n v) := by
    filter_upwards [hv n] with k hk
    funext σ
    by_cases h : ∀ j, allowed U V (k j) (σ j)
    · simp [shellCut,h]
    · rw [shellCut,ite_eq_right h]
      by_contra hn
      exact h (hk σ hn)
  have hfzero : ∀ᵐ k ∂volume, ∀ i, ¬ allowed U V k i → f k i = 0 :=
    hfSupp.mono fun _ h i hi => not_not.mp fun hn => hi (h i hn)
  have heqw : w = u := by
    apply eqByTotal S.total
    rintro ⟨g,hg⟩
    rw [shellCut_coherent_pair S hU hV hw hg]
    have hmove (z : Amp) :
        ⟪S.expVec z,u⟫_ℂ = ⟪S.displacement (-f) (S.expVec z),v⟫_ℂ := by
      rw [← S.displacement_symm hf]
      simpa only [u,LinearIsometryEquiv.apply_symm_apply] using
        (S.displacement f).inner_map_map ((S.displacement f).symm (S.expVec z)) v
    have hpair : pairAmp (-f) (modeCut U V g) = pairAmp (-f) g := by
      apply integral_congr_ae
      filter_upwards [hfzero] with k hk
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h : allowed U V k i <;> simp [modeCut,h,Pi.neg_apply, hk i]
    have hadd : modeCut U V (-f+g) =ᵐ[volume] -f + modeCut U V g := by
      filter_upwards [hfzero] with k hk
      funext i
      by_cases h : allowed U V k i <;> simp [modeCut,h,Pi.add_apply,Pi.neg_apply,hk i]
    rw [hmove,hmove,S.ordinary (amplitude_neg hf) (modeCut_valid hU hV hg),
      S.ordinary (amplitude_neg hf) hg,inner_smul_left,inner_smul_left,shiftCoeff,shiftCoeff,hpair,
      shellCut_coherent_pair S hU hV hv' (amplitude_add (amplitude_neg hf) hg),
      S.expVec_congr (modeCut_valid hU hV (amplitude_add (amplitude_neg hf) hg))
        (amplitude_add (amplitude_neg hf) (modeCut_valid hU hV hg)) hadd]
  intro n
  rw [heqw] at hw
  filter_upwards [hw n] with k hk σ hne
  by_contra h
  exact hne (by rw [hk,shellCut,ite_eq_right (show ¬∀ j, allowed U V (k j) (σ j) from h)])

end QG.Scalar.Fields
