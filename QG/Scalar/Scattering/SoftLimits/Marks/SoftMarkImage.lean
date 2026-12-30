import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkResponse
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkTrace
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceClose
import QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability

/-! The physical divided raising as the incident factor of a connected
pair contraction. The bound on its squared response is uniform on the
soft annulus. Convergence uses the exact formation profile off alignment. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private softSliceClose_smooth_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceClose
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private permutedShellSet_perm_mem from QG.Scalar.Scattering.SoftLimits.Packets.CollisionReachability

variable {c : Constants} {P Q : Set (Shell 2)} {F : Set (Sector 2)}
    {a : ℕ → ℝ} {u : ℕ → Sector 2} {B r R : ℝ}

theorem softMarkPairCut_perm (c : Constants) (P : Set (Shell 2)) (q : Shell 2)
    (σ : Equiv.Perm (Fin 2)) : q ∘ σ ∈ softMarkPairCut c P ↔ q ∈ softMarkPairCut c P :=
  permutedShellSet_perm_mem P σ (c.hbar • q)

/-- A fixed Cartesian component and a fixed last label, in either hard order. -/
def softMarkImage (c : Constants) (B : ℝ) (P : Set (Shell 2)) (a t : ℝ)
    (u : Sector 2) (σ : Equiv.Perm (Fin 2)) (i : Spins 3) (k : Shell 1) : Shell 2 → ℂ :=
  (softMarkPairCut c P).indicator (fun q =>
    cartesian c (softShiftImage c B c.mass a t (symmetrize u)) (Fin.append (q ∘ σ) k) i)

private theorem jac_floor (c : Constants) {m : ℕ} {δ : ℝ} {p : Shell m}
    (h : ∀ i, δ ≤ ‖p i‖) :
    Real.sqrt ((2 * Real.pi)^3 * 2 * δ / c.hbar^3)^m ≤ jac c p := by
  rw [show ∀ x : ℝ, x^m = ∏ _j : Fin m, x from fun _ => by simp]
  refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => ?_
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h i) (by positivity [Real.pi_pos])) (by positivity [c.quantum]))

set_option maxHeartbeats 1700000 in
theorem softMark_image_response (cross : Bool) (X Y : SoftMarkArrow) (D : RareGapCut)
    (σ : Equiv.Perm (Fin 2)) (i : Spins 3) (hB : 0 < B) (hb : B ≤ c.mass / 2)
    (hard : Hard P Q) (hf : SmoothPackets c F P) (hu : ∀ j, u j ∈ F)
    (hr : 0 < r) (R : ℝ) (ha : Tendsto a atTop (𝓝[>] 0))
    (t s d : ℕ → ℝ) (ht : Tendsto (fun j => |t j|) atTop atTop) :
    let K := fun j => softMarkMasked cross X Y c D P Q j (a j)
    let f := fun j => softMarkImage c B P (a j) (d j) (u j) σ i
    let E j k := ∫ q, ‖softMarkResponse cross (K j) (t j) (s j) (f j k) q‖^2
    (∃ C : ℝ, ∀ᶠ j in atTop, ∀ k : Shell 1, ‖c.hbar • k 0‖ ∈ Icc r R → E j k ≤ C) ∧
      ∀ᵐ k : Shell 1 ∂volume, ‖c.hbar • k 0‖ ∈ Icc r R →
        Tendsto (fun j => E j k) atTop (𝓝 0) := by
  intro K f E
  obtain ⟨hK,M,hM,hKM⟩ := softMark_masked cross X Y c D hard ha
  let U j := symmetrize (u j)
  have hF := softSliceClose_smooth_symmetrize hard.1 hf
  have hU (j) : U j ∈ symmetrize '' F := mem_image_of_mem _ (hu j)
  let T := {k : Shell 3 | firstTwo k ∈ permutedShellSet P ∧ ‖k 2‖ ∈ Icc r R}
  have hard' := hard_permutedShellSet hard
  obtain ⟨hT,⟨δ,hδ,hl⟩,hcone,C,hC,hE⟩ := softBand_data (R := R) (hard_swap hard') hr
  let y (k : Shell 1) (q : Shell 2) := Fin.append (q ∘ σ) k
  have hmem (k : Shell 1) (hk : ‖c.hbar • k 0‖ ∈ Icc r R) (q) (hq : q ∈ softMarkPairCut c P) :
      c.hbar • y k q ∈ T := by
    have hhead : firstTwo (c.hbar • y k q) = c.hbar • (q ∘ σ) := by
      funext b; fin_cases b <;> rfl
    exact ⟨hhead.symm ▸ (softMarkPairCut_perm c P q σ).mpr hq,hk⟩
  have hχ := (softMarkPairCut_compact c hard.1).measurableSet
  have hf' (j) (k) : Measurable (f j k) := by
    have hy : Measurable (y k) := (append_swap_volume_preserving 2 1).measurable.comp
      (measurable_const.prodMk (shell_perm_preserving σ).measurable)
    have hy' := (measurable_const_smul c.hbar).comp hy
    have hj : Measurable (fun p : Shell 3 => (jac c p : ℂ)) := by unfold jac; fun_prop
    have hm := (softShift_measurable c B c.mass (a j) (d j) (u := U j)
      (fun l => ((hF.1 _ (hU j)).2.2 l 0).continuous.measurable) i).1
    exact ((hm.comp hy').div (hj.comp hy')).indicator hχ
  obtain ⟨A,hA,hbd⟩ := hardShift_soft_bound hB hb (planck_pos c) ha hF
    (.of_forall hU) d (show IsCompact T from hT) hδ hC
    (fun p hp => hl p hp 2) (fun p hp => (hcone p hp).1) hE
  let L := Real.sqrt ((2 * Real.pi)^3 * 2 * δ / c.hbar^3)^3
  have hL : 0 < L := by unfold L; positivity [Real.pi_pos,c.quantum]
  have hfb : ∀ᶠ j in atTop, ∀ k : Shell 1, ‖c.hbar • k 0‖ ∈ Icc r R →
      ∀ q, ‖f j k q‖ ≤ A/L := by
    filter_upwards [hbd] with j hj k hk q
    by_cases hq : q ∈ softMarkPairCut c P
    · have hm := hmem k hk q hq
      have hjac : L ≤ jac c (c.hbar • y k q) := jac_floor c (hl _ hm)
      dsimp only [f,softMarkImage]
      rw [indicator_of_mem hq,cartesian,norm_div,Complex.norm_real,
        Real.norm_of_nonneg (hL.le.trans hjac)]
      exact div_le_div₀ hA (hj _ hm i).1 hL hjac
    · simp only [f,softMarkImage,indicator_of_notMem hq,norm_zero]
      exact div_nonneg hA hL.le
  constructor
  · refine ⟨∫ k, (A/L)^2 * M k,?_⟩
    filter_upwards [hfb] with j hj k hk
    exact softMark_response_bound cross (hK.measurable j) hM (hKM j) (t j) (s j)
      (hf' j k) (hj k hk)
  have halign := Measure.ae_ae_of_ae_prod
    ((append_swap_volume_preserving 2 1).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3)) c.quantum.ne').ae
        softShift_ae_alignment))
  filter_upwards [halign] with k hk' hk
  have hk₀ := norm_ne_zero_iff.mp (hr.trans_le hk.1).ne'
  let b (q : Shell 2) := c.hbar • (q ∘ σ)
  let w j q := softMarkTrace c (a j) (d j) (c.hbar • k 0) (i 2) (b q)
  let Z : ℂ := ((-c.vertex / (2 * ‖c.hbar • k 0‖) : ℝ) : ℂ) / (jac c (c.hbar • k) : ℂ)
  let price q := Z * ((8 * (total (b q)).1 : ℝ) : ℂ)
  let g j := (softMarkPairCut c P).indicator (fun q =>
    price q * cartesian c (U j) (q ∘ σ) (firstTwo i))
  obtain ⟨ε,hε,R',_,hP,_⟩ := fastCubic_annulus c hard'
  obtain ⟨A',hA',hg'⟩ := fastCubic_trial hard'.1 hF hε hP U hU
  obtain ⟨hm,hh,_,hsub⟩ := hg' (Equiv.refl _)
  have hm' : Measurable b :=
    (measurable_const_smul c.hbar).comp (shell_perm_preserving σ).measurable
  refine softMark_response cross hK hM hKM t s ht (fun j => hf' j k)
    (hfb.mono fun _ hj => hj k hk) w g ?_ ?_ ?_ ?_
    (B := ‖Z‖ * (8*C) * A') ?_ ?_ ?_
  · exact fun j => (softMarkTrace_measurable _ _ _ _ _).comp hm'
  · exact fun j q => softMarkTrace_le c _ _ hk₀ _ _
  · intro j a' h q
    have he : b (a' • q) = a' • b q := smul_comm c.hbar a' (q ∘ σ)
    dsimp only [w]
    rw [he,softMarkTrace_ray _ _ _ _ _ h]
  · intro j
    have he : Measurable price := by
      have ht' : Measurable (fun y : Shell 2 => ((8 * (total y).1 : ℝ) : ℂ)) := by
        unfold total nullVec
        fun_prop
      exact measurable_const.mul (ht'.comp hm')
    exact (he.mul ((hm j (firstTwo i)).comp (shell_perm_preserving σ).measurable)).indicator hχ
  · intro j q
    by_cases hq : q ∈ softMarkPairCut c P
    · have ht' := hE _ (hmem k hk q hq)
      have hu' : 0 ≤ (total (b q)).1 := by
        simp only [total,Prod.fst_sum,nullVec]
        positivity
      have he : (total (b q)).1 ≤ C := by
        have ht₀ : (total (c.hbar • y k q)).1 = (total (b q)).1 + ‖c.hbar • k 0‖ := by
          rw [total,total,Fin.sum_univ_three,Fin.sum_univ_two]
          rfl
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (ht₀ ▸ ht')
      dsimp only [g]
      rw [indicator_of_mem hq,norm_mul]
      have hp : ‖price q‖ ≤ ‖Z‖ * (8*C) := by
        dsimp only [price]
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 8*(total (b q)).1)]
        gcongr
      exact mul_le_mul hp (hh j (q ∘ σ) (firstTwo i)) (norm_nonneg _) (by positivity)
    · simp only [g,indicator_of_notMem hq,norm_zero]
      positivity
  · intro l hl'
    obtain ⟨m,hmm,G,hG⟩ := hsub l hl'
    refine ⟨m,hmm,(softMarkPairCut c P).indicator (fun q => price q * G (q ∘ σ) (firstTwo i)),?_⟩
    intro q
    by_cases hq : q ∈ softMarkPairCut c P
    · simp only [g,indicator_of_mem hq]
      exact (hG (q ∘ σ) (firstTwo i)).const_mul _
    · simp only [g,indicator_of_notMem hq]
      exact tendsto_const_nhds
  · filter_upwards [(shell_perm_preserving σ).quasiMeasurePreserving.ae hk'] with q hq'
    by_cases hq : q ∈ softMarkPairCut c P
    · have hc := hcone _ (hmem k hk q hq)
      have ht' := hardShift_soft_pointwise hB hb (planck_pos c) ha hF (.of_forall hU)
        d (c.hbar • y k q) hc.1 hc.2 hq' i
      have hlim := ht'.div_const (jac c (c.hbar • y k q) : ℂ)
      rw [zero_div] at hlim
      refine hlim.congr fun j => ?_
      dsimp only [f,softMarkImage,g]
      rw [indicator_of_mem hq,indicator_of_mem hq,sub_div]
      have he := softMarkTrace_profile c (a j) (d j) (q ∘ σ) k i (U j)
      exact congrArg (_ - ·) he
    · simp only [f,softMarkImage,g,indicator_of_notMem hq,mul_zero,sub_zero]
      exact tendsto_const_nhds

end QG.Scalar.Scattering
