import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSliceDual
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkImage

/-! Closure of the integrated squared response and the ordered mixed test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel

open private softMarkSliceDual_cut softMarkSliceDual_cut_memLp softMarkSliceDual_cut_square
  from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSliceDual

/-- A scaled response with an eventually finite and vanishing squared integral. -/
def SoftMarkSmall (F : ℕ → Shell 1 × Shell 2 → ℂ) : Prop :=
  (∀ᶠ j in atTop, MemLp (F j) 2 volume) ∧
    Tendsto (fun j => ∫ x, ‖F j x‖^2) atTop (𝓝 0)

namespace SoftMarkSmall

variable {F G : ℕ → Shell 1 × Shell 2 → ℂ}

theorem zero : SoftMarkSmall (fun _ _ => 0) := by
  simp [SoftMarkSmall]

theorem add (hF : SoftMarkSmall F) (hG : SoftMarkSmall G) :
    SoftMarkSmall (fun j x => F j x + G j x) := by
  refine ⟨?_, squeeze_zero' (g := fun j => 2 * ((∫ x, ‖F j x‖^2) + (∫ x, ‖G j x‖^2)))
    (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ ?_⟩
  · filter_upwards [hF.1, hG.1] with j hf hg
    exact hf.add hg
  · filter_upwards [hF.1, hG.1] with j hf hg
    have hFi := hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hGi := hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hI := integral_mono ((hf.add hg).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
      ((hFi.add hGi).const_mul 2) (fun x => calc
        _ ≤ (‖F j x‖ + ‖G j x‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ ≤ 2 * (‖F j x‖^2 + ‖G j x‖^2) := by
          nlinarith only [sq_nonneg (‖F j x‖ - ‖G j x‖)])
    simpa only [Pi.add_apply, integral_const_mul, integral_add hFi hGi] using hI
  · simpa only [add_zero, mul_zero] using (hF.2.add hG.2).const_mul (2 : ℝ)

theorem const_mul (hF : SoftMarkSmall F) (z : ℂ) :
    SoftMarkSmall (fun j x => z * F j x) := by
  refine ⟨hF.1.mono fun j hj => hj.const_mul z, ?_⟩
  simpa only [norm_mul, mul_pow, integral_const_mul, mul_zero] using hF.2.const_mul (‖z‖^2)

theorem sum {ι : Type*} (I : Finset ι) {f : ι → ℕ → Shell 1 × Shell 2 → ℂ}
    (h : ∀ i ∈ I, SoftMarkSmall (f i)) :
    SoftMarkSmall (fun j x => ∑ i ∈ I, f i j x) := by
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i I hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i I)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem congr (hF : SoftMarkSmall F) (he : ∀ᶠ j in atTop, F j =ᵐ[volume] G j) :
    SoftMarkSmall G := by
  refine ⟨?_, hF.2.congr' ?_⟩
  · filter_upwards [hF.1, he] with j hf hj
    exact MemLp.ae_eq hj hf
  · filter_upwards [he] with j hj
    exact integral_congr_ae (hj.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖^2) hx)

theorem perm (hF : SoftMarkSmall F) (σ : Equiv.Perm (Fin 2)) :
    SoftMarkSmall (fun j x => F j (x.1,x.2 ∘ σ)) := by
  let e (x : Shell 1 × Shell 2) := (x.1, x.2 ∘ σ)
  have hm : MeasurePreserving e volume volume :=
    (MeasurePreserving.id (volume : Measure (Shell 1))).prod (Boson.shell_perm_preserving σ)
  have he : MeasurableEmbedding e := hm.measurable.measurableEmbedding (by
    intro x y hxy
    have hfirst : (e x).1 = (e y).1 := congrArg Prod.fst hxy
    have hsecond : (e x).2 = (e y).2 := congrArg Prod.snd hxy
    refine Prod.ext hfirst (funext fun i => ?_)
    have hi := congrFun hsecond (σ.symm i)
    simpa only [e, Function.comp_apply, Equiv.apply_symm_apply] using hi)
  exact ⟨hF.1.mono fun _ hj => hj.comp_measurePreserving hm,
    hF.2.congr fun j => (hm.integral_comp he (fun x => ‖F j x‖^2)).symm⟩

/-- A representative that agrees on the ordered band controls the normalized Cartesian pairing. -/
theorem test (hF : SoftMarkSmall F) {c : Constants} {Q : Set (Shell 2)} {a : ℕ → ℝ} {r R : ℝ}
    (hQ : IsCompact Q) (ha : ∀ j, 0 < a j) {v : ℕ → Sector 3}
    (hv : ∀ j, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v j))
    (ho : ∀ j, Ordered (cartesian c (v j))) (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1)
    (i : Spins 3) {f : ℕ → Shell 3 → ℂ} (hf : ∀ j, MemLp (f j) 2 volume)
    (he : ∀ᶠ j in atTop, ∀ᵐ x : Shell 1 × Shell 2 ∂volume,
      ‖c.hbar • x.1 0‖ ∈ Icc r R → x.2 ∈ softMarkPairCut c Q →
        F j x = (a j : ℂ)^9 * f j (Fin.append (a j • x.2) ((a j)^6 • x.1))) :
    Tendsto (fun j => (∫ k, conj (cartesian c (softPacket (a j) (v j)) k i) * f j k) /
      (a j : ℂ)^3) atTop (𝓝 0) := by
  let cut (j : ℕ) := softMarkSliceDual_cut c Q r R (a j) (f j)
  let band := {k : Shell 1 | ‖c.hbar • k 0‖ ∈ Icc r R}
  have hcut (j : ℕ) : Integrable (fun x => ‖cut j x‖^2) volume :=
    (softMarkSliceDual_cut_memLp c hQ r R (ha j) (hf j)).integrable_norm_pow (by decide)
  have hlim : Tendsto (fun j => ∫ x, ‖cut j x‖^2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hF.2
    filter_upwards [hF.1, he] with j hFj hej
    refine integral_mono_ae (hcut j) (hFj.integrable_norm_pow (by decide)) ?_
    filter_upwards [hej] with x hx
    change ‖(band ×ˢ softMarkPairCut c Q).indicator
      (fun x => (a j : ℂ)^9 * f j (Fin.append (a j • x.2) ((a j)^6 • x.1))) x‖^2 ≤ ‖F j x‖^2
    by_cases hm : x ∈ band ×ˢ softMarkPairCut c Q
    · rw [indicator_of_mem hm, ← hx hm.1 hm.2]
    · simpa only [indicator_of_notMem hm, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        using sq_nonneg ‖F j x‖
  apply softMark_slice_dual_integral hQ ha hv ho hn i hf
  refine hlim.congr fun j => ?_
  change (∫ x, ‖cut j x‖^2 ∂(volume : Measure (Shell 1)).prod volume) =
    ∫ k : Shell 1, band.indicator (softMarkSliceEnergy c Q (a j) (f j)) k
  rw [integral_prod _ (hcut j)]
  exact integral_congr_ae (.of_forall (softMarkSliceDual_cut_square c Q r R (a j) (f j)))

end SoftMarkSmall

end QG.Scalar.Scattering
