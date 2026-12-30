import QG.Scalar.Scattering.SoftLimits.Packets.SoftSlice
import QG.Scalar.Scattering.Shifts.SoftShiftSmooth
import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.Radial.RadialSpectator
import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea

/-! The moving marked image and profile on each cut active slice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator

private def softSliceClose_perm (σ : Equiv.Perm (Fin 2)) : Shell 2 ≃ₗᵢ[ℝ] Shell 2 where
  toLinearEquiv := LinearEquiv.piCongrLeft' ℝ (fun _ : Fin 2 => Space3) σ.symm
  norm_map' q := by
    change ‖q ∘ σ‖ = ‖q‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => norm_le_pi_norm q (σ i))
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        norm_le_pi_norm (q ∘ σ) (σ.symm i)

private theorem softSliceClose_smooth_symmetrize {c : Constants} {U : Set (Shell 2)} {F : Set (Sector 2)}
    (hU : IsCompact U) (hF : SmoothPackets c F U) :
    SmoothPackets c (symmetrize '' F) (permutedShellSet U) := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let e := softSliceClose_perm σ
  let f (u : Sector 2) (i : Spins 2) := fun q => u q i
  let g (u : Sector 2) (i : Spins 2) := f u (i ∘ σ) ∘ e
  have hAvg (u : Sector 2) (i : Spins 2) :
      f (symmetrize u) i = (2 : ℂ)⁻¹ • (f u i + g u i) := by
    funext q
    change symmetrize u q i = (2 : ℂ)⁻¹ * (u q i + u (q ∘ σ) (i ∘ σ))
    rw [symmetrize_two_slots]
    exact div_eq_inv_mul _ _
  have hSmooth (u : Sector 2) (hu : u ∈ F) (i : Spins 2) (m : ℕ) :
      ContDiff ℝ m (f u i) ∧ ContDiff ℝ m (g u i) :=
    ⟨(hF.1 u hu).2.2 i m, ((hF.1 u hu).2.2 (i ∘ σ) m).comp e.contDiff⟩
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact ⟨(ordered_symmetrize (hF.1 u hu).1.1).1, (ordered_symmetrize (hF.1 u hu).1.1).2.2⟩
    · apply Eventually.of_forall
      intro q hq
      funext i
      have hz (π : Equiv.Perm (Fin 2)) : u (q ∘ π) (i ∘ π) = 0 := by
        by_contra hn
        exact hq ⟨π, fastFive_mem_of_smooth_ne_zero hU.isClosed hF hu hn⟩
      simp only [symmetrize, hz, Finset.sum_const_zero, zero_div, Pi.zero_apply]
    · rw [fastTimed_cartesian_symmetrize]
      have hc := ordered_symmetrize (hF.1 u hu).2.1
      exact ⟨hc.1, hc.2.2⟩
    · intro i m
      change ContDiff ℝ m (f (symmetrize u) i)
      rw [hAvg]
      exact ((hSmooth u hu i m).1.add (hSmooth u hu i m).2).const_smul (2 : ℂ)⁻¹
  · intro m
    obtain ⟨B, hB⟩ := hF.2 m
    refine ⟨B, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ i q
    obtain ⟨hf, hg⟩ := hSmooth u hu i m
    have hgB : ‖iteratedFDeriv ℝ m (g u i) q‖ ≤ B := by
      exact (e.norm_iteratedFDeriv_comp_right (f u (i ∘ σ)) q m).trans_le (hB u hu _ _)
    change ‖iteratedFDeriv ℝ m (f (symmetrize u) i) q‖ ≤ B
    have hs : ContDiffAt ℝ m (f u i + g u i) q := (hf.add hg).contDiffAt
    rw [hAvg, iteratedFDeriv_const_smul_apply (a := (2 : ℂ)⁻¹) hs,
      iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt, norm_smul]
    calc
      _ ≤ ‖(2 : ℂ)⁻¹‖ * (B + B) := mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (hB u hu i q) hgB)) (norm_nonneg _)
      _ = B := by rw [norm_inv, Complex.norm_ofNat]; ring

private theorem softSliceClose_cut_bound (c : Constants) {P : Set (Shell 2)} (hP : IsCompact P)
    {d : ℝ} (hd : 0 < d) (hLeg : ∀ q ∈ P, ∀ i, d ≤ ‖q i‖) {A : ℝ} (hA : 0 ≤ A) :
    ∃ M ≥ (0 : ℝ), ∀ w : Sector 2, (∀ q ∈ P, ∀ i, ‖w q i‖ ≤ A) →
      normSector (cartesian c (P.indicator w)) ≤ M := by
  let P' := (fun q : Shell 2 => c.hbar • q) ⁻¹' P
  have hP' : IsCompact P' := by
    let e : Shell 2 ≃ₜ Shell 2 := Homeomorph.smulOfNeZero c.hbar c.quantum.ne'
    change IsCompact (e ⁻¹' P)
    rw [← e.image_symm]
    exact hP.image e.symm.continuous
  let L := Real.sqrt ((2 * Real.pi)^3 * 2 * d / c.hbar^3)
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity [Real.pi_pos, c.quantum])
  let D := (Fintype.card (Spins 2) : ℝ) * (A / L^2)^2
  refine ⟨Real.sqrt (∫ q : Shell 2, P'.indicator (fun _ => D) q), Real.sqrt_nonneg _, ?_⟩
  intro w hw
  rw [normSector, sectorInner_diag_re]
  apply Real.sqrt_le_sqrt
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ((integrableOn_const hP'.measure_lt_top.ne).integrable_indicator hP'.measurableSet)
  apply Eventually.of_forall
  intro q
  by_cases hq : q ∈ P'
  · have hqP : c.hbar • q ∈ P := hq
    have hjac : L ^ 2 ≤ jac c (c.hbar • q) := by
      calc
        L^2 = ∏ _ : Fin 2, L := by simp
        _ ≤ _ := by
          unfold jac
          apply Finset.prod_le_prod₀ (fun _ _ => hL.le)
          intro i _
          apply Real.sqrt_le_sqrt
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hLeg _ hqP i)
            (by positivity [Real.pi_pos])) (by positivity [c.quantum])
    rw [indicator_of_mem hq]
    calc
      _ ≤ ∑ _ : Spins 2, (A / L^2)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀ (norm_nonneg _)
        have hj := (pow_pos hL 2).trans_le hjac
        rw [cartesian, indicator_of_mem hqP, norm_div, Complex.norm_real, Real.norm_of_nonneg hj.le]
        exact (div_le_div_of_nonneg_right (hw _ hqP i) hj.le).trans
          (div_le_div_of_nonneg_left hA (pow_pos hL 2) hjac)
      _ = D := by simp [D]
  · have hqP : c.hbar • q ∉ P := hq
    simp only [cartesian, indicator_of_notMem hqP, indicator_of_notMem hq, Pi.zero_apply,
      zero_div, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, le_refl]

section
variable {c : Constants} {P V U : Set (Shell 2)} {F : Set (Sector 2)} {B r : ℝ}

set_option maxHeartbeats 1700000 in
/-- On the hard-pair cut, the marked image and profile are uniformly bounded.
For almost every soft momentum their active Cartesian difference tends to zero. -/
theorem softSlice_close (hB : 0 < B) (hb : B ≤ c.mass / 2) (h : Hard P V) (hr : 0 < r)
    (R : ℝ) (hU : IsCompact U) (hF : SmoothPackets c F U) {u : ℕ → Sector 2}
    (hu : ∀ n, u n ∈ F) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (t : ℕ → ℝ) :
    let X n k j := P.indicator (softSlice
      (softShiftImage c B c.mass (a n) (t n) (symmetrize (u n))) k j)
    let Y n k j := P.indicator (softSlice
      (softShiftProfile c (a n) (t n) (symmetrize (u n))) k j)
    (∃ M ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ k : Shell 1, ‖k 0‖ ∈ Icc r R → ∀ j,
      normSector (cartesian c (X n k j)) ≤ M ∧ normSector (cartesian c (Y n k j)) ≤ M) ∧
    ∀ j, ∀ᵐ k : Shell 1 ∂volume, ‖k 0‖ ∈ Icc r R →
      Tendsto (fun n => normSector (cartesian c (X n k j - Y n k j))) atTop (𝓝 0) := by
  intro X Y
  let T := {y : Shell 3 | firstTwo y ∈ P ∧ ‖y 2‖ ∈ Icc r R}
  obtain ⟨hT, ⟨δ, hδ, hTLeg⟩, hCone, ⟨C, hC, hEnergy⟩⟩ := softBand_data (R := R) (hard_swap h) hr
  obtain ⟨d, hd, hLeg, _, _⟩ := h.2.2
  have hAppend (q : Shell 2) (hq : q ∈ P) (k : Shell 1) (hk : ‖k 0‖ ∈ Icc r R) :
      Fin.append q k ∈ T := by
    have hFirst : firstTwo (Fin.append q k) = q := by
      funext i
      fin_cases i <;> rfl
    change firstTwo (Fin.append q k) ∈ P ∧ ‖k 0‖ ∈ Icc r R
    exact ⟨hFirst ▸ hq, hk⟩
  let U' (n : ℕ) := symmetrize (u n)
  have hSmooth := softSliceClose_smooth_symmetrize hU hF
  have hU' (n : ℕ) : U' n ∈ symmetrize '' F := mem_image_of_mem _ (hu n)
  obtain ⟨A, hA, hBound⟩ := hardShift_soft_bound hB hb (planck_pos c) ha hSmooth
    (Eventually.of_forall hU') t (show IsCompact T from hT) hδ hC
    (fun k hk => hTLeg k hk 2) (fun k hk => (hCone k hk).1) hEnergy
  obtain ⟨M, hM, hCut⟩ := softSliceClose_cut_bound c h.1 hd (fun q hq => (hLeg q hq).1) hA
  constructor
  · refine ⟨M, hM, ?_⟩
    filter_upwards [hBound] with n hn k hk j
    exact ⟨hCut _ (fun q hq i => (hn _ (hAppend q hq k hk) (Fin.append i j)).1),
      hCut _ (fun q hq i => (hn _ (hAppend q hq k hk) (Fin.append i j)).2)⟩
  · intro j
    have hAlign := Measure.ae_ae_of_ae_prod
      ((append_swap_volume_preserving 2 1).quasiMeasurePreserving.ae softShift_ae_alignment)
    filter_upwards [hAlign] with k hkAlign hk
    let w (n : ℕ) := softSlice (softShiftImage c B c.mass (a n) (t n) (U' n)) k j -
      softSlice (softShiftProfile c (a n) (t n) (U' n)) k j
    have hmeas (n : ℕ) (i : Spins 2) : Measurable (fun q => w n q i) := by
      have hAppendM : Measurable (fun q : Shell 2 => Fin.append q k) :=
        (append_swap_volume_preserving 2 1).measurable.comp (measurable_const.prodMk measurable_id)
      have hh := softShift_measurable c B c.mass (a n) (t n) (u := U' n)
        (fun i => ((hSmooth.1 _ (hU' n)).2.2 i 0).continuous.measurable) (Fin.append i j)
      exact (hh.1.comp hAppendM).sub (hh.2.comp hAppendM)
    have hDom : ∀ᶠ n in atTop, ∀ q ∈ P, ∀ i, ‖w n q i‖ ≤ A + A := by
      filter_upwards [hBound] with n hn q hq i
      have hh := hn _ (hAppend q hq k hk) (Fin.append i j)
      exact (norm_sub_le _ _).trans (add_le_add hh.1 hh.2)
    have hPoint : ∀ᵐ q ∂(volume.restrict P), ∀ i, Tendsto (fun n => w n q i) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem h.1.measurableSet, ae_restrict_of_ae hkAlign] with q hq hgap i
      have hQk := hCone _ (hAppend q hq k hk)
      exact hardShift_soft_pointwise hB hb (planck_pos c) ha hSmooth (Eventually.of_forall hU')
        t (Fin.append q k) hQk.1 hQk.2 hgap (Fin.append i j)
    have he (n : ℕ) : P.indicator (w n) = X n k j - Y n k j := by
      funext q i
      by_cases hq : q ∈ P <;> simp [X, Y, w, U', hq]
    simpa only [he] using
      (softBand_norm c h.1 hd (fun q hq => (hLeg q hq).1) (Eventually.of_forall hmeas)
        (add_nonneg hA hA) hDom).2 hPoint

end

end QG.Scalar.Scattering
