import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkBound
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkEntry
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSquare
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkPull
import QG.Scalar.Scattering.Trees.Expansion.FastTreeChart
import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
import QG.Scalar.Scattering.Collision.Generators.FullHardStationary

/-! Work on the doubled shell. Only the incident packet is part of
the compact family. The output mask is fixed before taking the square. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private trialWaveSupport trialWaveSupport_at trialWaveSupport_compact
  from QG.Scalar.Scattering.Collision.Generators.FullHardStationary

variable {c : Constants} {P Q : Set (Shell 2)} {F : Set (Sector 2)} {a : ℕ → ℝ}

private theorem softMark_square_bound {K : Set (Shell 2)} (hK : IsCompact K)
    {B R : ℝ} (f : ℕ → Shell 2 → Space3 → ℂ)
    (h : ∀ j q p, q 0 + q 1 ≠ 0 → f j q p ≠ 0 →
      q ∈ K ∧ ‖p‖ ≤ R ∧ ‖f j q p‖ ≤ B * softMarkPole 0 q) :
    ∃ M, Integrable M ∧ ∀ j, ∀ᵐ k ∂volume, ‖softMarkSquare (f j) k‖ ≤ M k := by
  let g := K.indicator (fun q => B^2 * (softMarkPole 0 q)^2)
  have hg : Integrable g := (integrable_indicator_iff hK.measurableSet).mpr
    ((softMarkPole_integrable hK 0).const_mul (B^2))
  have hg₀ (q) : 0 ≤ g q :=
    indicator_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) q
  have hn : ∀ᵐ k : Shell 4 ∂volume, k 0 + k 1 ≠ 0 :=
    (fastTreeIncident_quasi 2).ae (Measure.ae_eval_ne
      (fun _ : Fin 3 => (volume : Measure Space3)) 0 0)
  refine ⟨_,softMark_box hg R,fun j => ?_⟩
  filter_upwards [hn] with k hk
  let q : Shell 2 := ![k 0,k 1]
  change ‖f j q (k 2) * conj (f j q (k 3))‖ ≤
    if ‖k 2‖ ≤ R ∧ ‖k 3‖ ≤ R then g q else 0
  rw [norm_mul,Complex.norm_conj]
  by_cases h₂ : f j q (k 2) = 0
  · rw [h₂,norm_zero,zero_mul]
    split
    exacts [hg₀ q,le_rfl]
  by_cases h₃ : f j q (k 3) = 0
  · rw [h₃,norm_zero,mul_zero]
    split
    exacts [hg₀ q,le_rfl]
  obtain ⟨hq,hk₂,hf₂⟩ := h j q (k 2) hk h₂
  obtain ⟨_,hk₃,hf₃⟩ := h j q (k 3) hk h₃
  rw [ite_eq_left ⟨hk₂,hk₃⟩,show g q = _ from indicator_of_mem hq _,← mul_pow,pow_two]
  exact mul_le_mul hf₂ hf₃ (norm_nonneg _) ((norm_nonneg _).trans hf₂)

private theorem softMark_input_measurable (cross : Bool) (b : Fin 4) (σ : Equiv.Perm (Fin 2)) :
    Measurable (fun k : Shell 4 => softMarkInput cross ![k 0,k 1] (k b) ∘ σ) := by
  refine (shell_perm_preserving σ).measurable.comp ?_
  apply Measurable.of_eval
  intro i
  cases cross <;> fin_cases i <;> simp <;> fun_prop

theorem softMark_envelope (cross : Bool) (X Y : SoftMarkArrow) (D : RareGapCut)
    (σ : Equiv.Perm (Fin 2)) (i : Spins 2)
    (hard : Hard P Q) (hF : SmoothPackets c F P) (ha : Tendsto a atTop (𝓝[>] 0))
    {u : ℕ → Sector 2} (hu : ∀ j, u j ∈ F) :
    let K := {q : Shell 2 | c.hbar • q ∈ permutedShellSet Q}
    let f := fun j q p => K.indicator (fun _ => (1 : ℂ)) q *
      softMarkAmplitude cross X Y c D σ i j (a j) (u j) q p
    FastTreeMoving (fun j => softMarkSquare (f j)) ∧
      ∃ M, Integrable M ∧ ∀ j, ∀ᵐ k ∂volume, ‖softMarkSquare (f j) k‖ ≤ M k := by
  intro K f
  have hK : IsCompact K := by
    have h := trialWaveSupport_compact (c := c) hard.2.1 2
    rw [trialWaveSupport_at] at h
    exact h
  obtain ⟨δ,hδ,R,_,hP,_⟩ := fastCubic_annulus c hard
  let χ := K.indicator (fun _ => (1 : ℂ))
  have hm : FastTreeMoving (fun _ k => χ ![k 0,k 1]) := by
    have hh : Measurable (fun k : Shell 4 => ![k 0,k 1] : Shell 4 → Shell 2) :=
      measurable_fst.comp (softMark_slot_pull 2 (Or.inl rfl)).measurable
    refine ⟨fun _ => ((measurable_const.indicator hK.measurableSet).comp hh).aemeasurable,
      fun _ _ => ⟨id,strictMono_id,_,ae_of_all _ fun _ => tendsto_const_nhds⟩⟩
  have hcopy (b : Fin 4) (hb : b = 2 ∨ b = 3) :
      FastTreeMoving (fun j k => f j ![k 0,k 1] (k b)) := by
    obtain ⟨hm',_⟩ := FastTreeMoving.trial hard.1 hF hδ hP u hu (Equiv.refl _)
      (softMark_input_measurable cross b σ) i
    exact hm.mul ((softMark_moving cross X Y c D ha b hb).mul hm')
  refine ⟨(hcopy 2 (Or.inl rfl)).mul (hcopy 3 (Or.inr rfl)).star,?_⟩
  obtain ⟨A,_,htrial⟩ := fastCubic_trial hard.1 hF hδ hP u hu
  obtain ⟨B,_,R',_,hbound⟩ := softMark_bound c D hard
  refine softMark_square_bound hK (B := B*A) (R := R') f ?_
  intro j q p hsum hne
  have hq : q ∈ K := by
    by_contra hq
    exact hne (by simp [f,hq])
  have he : f j q p = softMarkProduct cross X Y c D j (a j) q p *
      cartesian c (u j) (softMarkInput cross q p ∘ σ) i := by
    simp only [f,indicator_of_mem hq,one_mul,softMarkAmplitude]
  rw [he] at hne ⊢
  have hi : c.hbar • softMarkInput cross q p ∈ permutedShellSet P := by
    refine ⟨σ,fastFive_mem_of_smooth_ne_zero hard.1.isClosed hF (hu j) (i := i) ?_⟩
    intro hz
    change u j (c.hbar • (softMarkInput cross q p ∘ σ)) i = 0 at hz
    exact right_ne_zero_of_mul hne (by rw [cartesian,hz,zero_div])
  obtain ⟨hp,hprod⟩ := hbound cross X Y j (a j) q p hsum hi hq
  refine ⟨hq,hp,?_⟩
  rw [norm_mul,mul_right_comm B A]
  exact mul_le_mul hprod ((htrial (Equiv.refl _)).2.1 j (softMarkInput cross q p ∘ σ) i)
    (norm_nonneg _) ((norm_nonneg _).trans hprod)

end QG.Scalar.Scattering
