import QG.Scalar.Scattering.LowerClock.LowerClockBareEnds

/-! Bare original pair-clock entries from the odd angular bands. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Canonical ActiveBands
open Canonical.LowerClock (cut)
open private weighted_hasSum weightedMark_hasSum from QG.Canonical.ActiveBands
open private lowerClock_liftElement_activeSum bareLiftMeasure bare_spectatorColumn_aestronglyMeasurable
  summable_bare_spectatorColumn from QG.Scalar.Scattering.LowerClock.LowerClockBareReconstruction

set_option autoImplicit false

private theorem pairClock_originalMark (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    weightedMark A c true (fun _ => 1) p q i j = marked A c false p q i j := by
  unfold weightedMark marked
  simp only [Complex.ofReal_one, one_mul]
  apply Finset.sum_congr rfl
  intro a _
  cases h : j a with
  | inr b => simp [markEntry, h]
  | inl uv => obtain ⟨u, v⟩ := uv; simp [markEntry, h]

private theorem pairClock_reconstruct (d : Data) (A : CollisionData) (c : Constants)
    (h0 : A.adjust = 0) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {p : Shell r} {q : Shell s} (h : OffPairPoles r s p q) (i : Spins r) (j : Spins s) :
    HasSum (fun k => block d A c (2*k+1) r s p q i j) (prescribedBlock A c false r s p q i j) := by
  simp only [block_original]
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals try omega
  · have hPair : pairKernel A c true p q i j = pairKernel A c false p q i j := by
      simp [pairKernel, h0]
    simpa only [originalLaw, prescribedBlock, hPair] using
      weighted_hasSum d _ (pairKernel A c false p q i j) (Or.inl (h i j))
  · simpa [originalLaw, prescribedBlock, pairClock_originalMark] using
      weightedMark_hasSum d A c true p q i j
  rotate_left
  · simpa [originalLaw, prescribedBlock, pairClock_originalMark] using
      (weightedMark_hasSum d A c true q p j i).star
  all_goals simp [originalLaw, prescribedBlock]

variable {c : Constants} {x : Realized c}

private theorem pairClock_bareLift_hasSum (p : Packets x) (A : CollisionData) (d : Data)
    (h0 : A.adjust = 0) {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u v : x.H.E)
    (hDom : ∀ i : Spins n, Integrable (fun z : Shell n × (Shell r × Shell s) =>
      ∑' b, ‖spectatorColumn (block d A c b) r s n u v i z.1 z.2‖)
      (bareLiftMeasure p r s n)) :
    HasSum (fun b => RadialForms.lifted x (RadialForms.entry p (block d A c (2*b+1) r s)) n u v)
      (RadialForms.lifted x (RadialForms.entry p (prescribedBlock A c false r s)) n u v) := by
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  let μ := bareLiftMeasure p r s n
  let odd (b : ℕ) := 2*b+1
  have hOdd : Function.Injective odd := by
    intro a b he
    dsimp only [odd] at he
    omega
  let F (b : ℕ) (i : Spins n) (z : Shell n × (Shell r × Shell s)) :=
    spectatorColumn (block d A c (odd b)) r s n u v i z.1 z.2
  let f (i : Spins n) (z : Shell n × (Shell r × Shell s)) :=
    spectatorColumn (prescribedBlock A c false) r s n u v i z.1 z.2
  have hp := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Shell n)))
    (ν := p.measure r s)).ae (activeBands_offPairPoles p r s hr hs)
  have hPoint (i : Spins n) : ∀ᵐ z ∂μ, HasSum (fun b => F b i z) (f i z) := by
    filter_upwards [hp] with z hz
    unfold F f spectatorColumn contraction
    apply hasSum_sum
    intro a _
    apply hasSum_sum
    intro j _
    exact ((pairClock_reconstruct d A c h0 hr hs hz a j).mul_left _).mul_right _
  have hAll (i : Spins n) (z : Shell n × (Shell r × Shell s)) :=
    summable_bare_spectatorColumn d A hr hs u v i z
  have hOddSum (i : Spins n) (z : Shell n × (Shell r × Shell s)) : Summable (fun b => ‖F b i z‖) :=
    (hAll i z).comp_injective hOdd
  have hBand (b : ℕ) (i : Spins n) : Integrable (F b i) μ := by
    apply (hDom i).mono'
      (bare_spectatorColumn_aestronglyMeasurable p hr hs (block d A c (odd b))
        (measurable_lowerClock_block d A c (odd b) r s hr hs) u v i)
    exact ae_of_all _ fun z => (hAll i z).le_tsum (odd b) (fun _ _ => norm_nonneg _)
  have hOddDom (i : Spins n) : Integrable (fun z => ∑' b, ‖F b i z‖) μ := by
    apply (hDom i).mono'
      (AEMeasurable.tsum (fun b => (hBand b i).norm.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (tsum_nonneg fun b => norm_nonneg (F b i z))]
      exact (hOddSum i z).tsum_le_tsum_of_inj odd hOdd (fun _ _ => norm_nonneg _)
        (fun _ => le_rfl) (hAll i z)
  have hFull (i : Spins n) : Integrable (f i) μ := by
    apply (hOddDom i).mono'
      (bare_spectatorColumn_aestronglyMeasurable p hr hs (prescribedBlock A c false)
        (measurable_prescribedBlock A c false) u v i)
    filter_upwards [hPoint i] with z hz
    change ‖f i z‖ ≤ ∑' b, ‖F b i z‖
    rw [← hz.tsum_eq]
    exact norm_tsum_le_tsum_norm (hOddSum i z)
  have hSum (i : Spins n) := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun b => F b i) (f := f i) (fun b z => ‖F b i z‖)
    (fun b => (hBand b i).aestronglyMeasurable) (fun _ => ae_of_all _ fun _ => le_rfl)
    (ae_of_all _ (hOddSum i)) (hOddDom i) (hPoint i)
  have hFiber (i : Spins n) :
      HasSum (fun b => ∫ k : Shell n, ∫ z, F b i (k,z) ∂p.measure r s)
        (∫ k : Shell n, ∫ z, f i (k,z) ∂p.measure r s) := by
    have hL (b : ℕ) : (∫ z, F b i z ∂μ) = ∫ k : Shell n, ∫ z, F b i (k,z) ∂p.measure r s :=
      integral_prod _ (hBand b i)
    have hR : (∫ z, f i z ∂μ) = ∫ k : Shell n, ∫ z, f i (k,z) ∂p.measure r s :=
      integral_prod _ (hFull i)
    simpa only [hL, hR] using hSum i
  exact (hasSum_sum (fun i _ => hFiber i)).mul_left _

/-- The odd bare entries reconstruct the original pair-clock Wick pairing
on every finite-count gated input when the pair adjustment vanishes. -/
theorem pairClock_bareEntries_hasSum (p : Packets x) (A : CollisionData) (d : Data)
    (h0 : A.adjust = 0) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ N (u v : x.H.E),
      HasSum (fun b =>
        ∑ a ∈ Finset.Icc 2 N, ∑ s ∈ Finset.Icc 2 N, ∑ n ∈ Finset.range (min a s-1),
          RadialForms.lifted x (RadialForms.entry p (block d A c (2*b+1) (a-n) (s-n))) n
            (cut x B N u) (cut x B N v))
        (liftElement p (prescribedBlock A c false) N (cut x B N u) (cut x B N v)) := by
  obtain ⟨E, hE, hEnv⟩ := lowerClock_bareEnvelope p A d hA hS hrows
  refine ⟨E, hE, fun B hB N u v => ?_⟩
  rw [lowerClock_liftElement_activeSum]
  apply hasSum_sum
  intro a _
  apply hasSum_sum
  intro s _
  apply hasSum_sum
  intro n hn
  have hns := Finset.mem_range.mp hn
  have ha : 2 ≤ a - n := by omega
  have hs : 2 ≤ s - n := by omega
  exact pairClock_bareLift_hasSum p A d h0 ha hs (cut x B N u) (cut x B N v)
    (hEnv B hB N u v (a-n) (s-n) n ha hs)

end QG.Scalar.Scattering
