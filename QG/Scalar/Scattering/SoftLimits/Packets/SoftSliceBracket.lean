import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceSquare
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardBracket
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFormedPair
import QG.Scalar.Scattering.Shifts.SoftShiftAverage
import QG.Scalar.Scattering.Radial.SoftAngularNorm
import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection

/-! The incident soft reading disintegrates into hard conserving brackets. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open private append_update_left from QG.Scalar.Scattering.Radial.RadialSpectator
open private compact_permutedShellSet from QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
open private softHard_profile from QG.Scalar.Scattering.Shifts.SoftShiftAverage

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {F : Set (Sector 2)}
  {r R : ℝ} {u : Sector 2} {v : Sector 3}

private theorem softSliceBracket_first {α : Type} (p : Fin 2 → α) (k : Fin 1 → α) :
    firstTwo (Fin.append p k) = p := by
  funext i
  fin_cases i <;> rfl

private theorem softSliceBracket_last {α : Type} (p : Fin 2 → α) (k : Fin 1 → α) :
    Fin.append p k 2 = k 0 := rfl

private theorem softSliceBracket_ae_append {S : Shell 3 → Prop} (h : ∀ᵐ p ∂volume, S p) :
    ∀ᵐ k : Shell 1 ∂volume, ∀ᵐ q : Shell 2 ∂volume, S (Fin.append q k) := by
  have hA : MeasurePreserving (fun z : Shell 1 × Shell 2 => Fin.append z.2 z.1)
      ((volume : Measure (Shell 1)).prod volume) volume :=
    (fin_append_volume_preserving (V := Space3) 2 1).comp Measure.measurePreserving_swap
  exact Measure.ae_ae_of_ae_prod (hA.quasiMeasurePreserving.ae h)

/-- Almost every fixed spectator produces an ordered pair supported on the hard test set. -/
theorem softSlice_supported
    (hv : supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} v) :
    ∀ j : Spins 1, ∀ᵐ k : Shell 1 ∂volume, supported V (softSlice v k j) := by
  intro j
  have hA : MeasurePreserving (fun z : Shell 2 × Shell 1 => Fin.append z.1 z.2)
      ((volume : Measure (Shell 2)).prod volume) volume := fin_append_volume_preserving 2 1
  have hLp (i : Spins 2) : ∀ᵐ k : Shell 1 ∂volume,
      MemLp (fun q => softSlice v k j q i) 2 volume := by
    have hprod := (hv.1.1 (Fin.append i j)).comp_measurePreserving hA
    filter_upwards [hprod.aestronglyMeasurable.prodMk_right,
      (hprod.integrable_norm_pow (by decide : 2 ≠ 0)).prod_left_ae] with k hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  filter_upwards [ae_all_iff.mpr hLp, softSliceBracket_ae_append hv.1.2,
    softSliceBracket_ae_append hv.2] with k hkLp hkScreen hkSupp
  refine ⟨⟨hkLp, ?_⟩, ?_⟩
  · filter_upwards [hkScreen] with q hq i l
    simpa only [softSlice, append_update_left, Fin.append_left] using
      hq (Fin.append i j) (Fin.castAdd 1 l)
  · filter_upwards [hkSupp] with q hq hn
    have hz := hq (fun hmem => hn ((softSliceBracket_first q k) ▸ hmem.1))
    funext i
    simp only [softSlice, hz, Pi.zero_apply]

private def softSliceBracket_factor (c : Constants) (a t : ℝ) (k : Shell 1) (j : Spins 1)
    (q : Shell 2) : ℂ :=
  ((-c.vertex / (2 * ‖k 0‖) : ℝ) : ℂ) *
    (softTrace c a none q (k 0) (j 0) - softTrace c a (some t) q (k 0) (j 0))

private theorem softSliceBracket_profile_apply (c : Constants) (a t : ℝ) (u : Sector 2)
    (k : Shell 1) (j : Spins 1) (q : Shell 2) (i : Spins 2) :
    softSlice (softShiftProfile c a t (symmetrize u)) k j q i =
      softSliceBracket_factor c a t k j q * symmetrize u q i := by
  simp only [softSlice, softShiftProfile, softSliceBracket_factor, softSliceBracket_first,
    softSliceBracket_last]

private theorem softSliceBracket_scaled_supported {A : Set (Shell 2)} {f : Sector 2}
    {b : Shell 2 → ℂ} {C : ℝ} (hf : Ordered f)
    (hb : ∀ i, AEStronglyMeasurable (fun q => b q * f q i) volume)
    (hzero : ∀ q ∉ A, ∀ i, f q i = 0) (hbound : ∀ q ∈ A, ‖b q‖ ≤ C) :
    supported A (fun q i => b q * f q i) := by
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · refine (hf.1 i).of_le_mul (hb i)
      (c := C) (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ A
    · exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hbound q hq) (norm_nonneg _))
    · simp [hzero q hq i]
  · filter_upwards [hf.2] with q hq i l
    exact Boson.screen_smul (b q) (hq i l)
  · apply ae_of_all
    intro q hq
    funext i
    change b q * f q i = 0
    rw [hzero q hq i, mul_zero]

private theorem softSliceBracket_profile_supported (hU : IsCompact U) (hF : SmoothPackets c F U)
    (hu : u ∈ F) (a t : ℝ) (k : Shell 1) (j : Spins 1) (hk : k 0 ≠ 0) :
    supported (permutedShellSet U) (softSlice (softShiftProfile c a t (symmetrize u)) k j) := by
  obtain ⟨_, _, hinput⟩ := softAngularInput_smooth hU hF
  let b := softSliceBracket_factor c a t k j
  have ht : Continuous (fun q : Shell 2 => (total q).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨D, hD⟩ := (compact_permutedShellSet hU).bddAbove_image ht.continuousOn
  have hcoef (q) (hq : q ∈ permutedShellSet U) :
      ‖b q‖ ≤ ‖((-c.vertex / (2 * ‖k 0‖) : ℝ) : ℂ)‖ * (8 * max D 0) := by
    have hbound : (total q).1 ≤ max D 0 := (hD (mem_image_of_mem _ hq)).trans (le_max_left _ _)
    have htrace (s) := (norm_softTrace_le c a s q hk (j 0)).trans
      (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 4))
    unfold b softSliceBracket_factor
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hh := (norm_sub_le _ _).trans (add_le_add (htrace none) (htrace (some t)))
    linarith
  have he : softSlice (softShiftProfile c a t (symmetrize u)) k j =
      fun q i => b q * symmetrize u q i := funext fun q => funext fun i =>
    softSliceBracket_profile_apply c a t u k j q i
  have hJoin : Measurable (fun q : Shell 2 => Fin.append q k) :=
    (fin_append_volume_preserving (V := Space3) 2 1).measurable.comp
      (measurable_prodMk_right (y := k))
  have hWave (i) : Measurable (fun q => softSlice (softShiftProfile c a t (symmetrize u)) k j q i) :=
    ((softShift_measurable c 0 0 a t (hinput u hu).1 (Fin.append i j)).2).comp hJoin
  have hs := ordered_symmetrize (hF.1 u hu).1.1
  rw [he]
  exact softSliceBracket_scaled_supported ⟨hs.1, hs.2.2⟩
    (fun i => by rw [he] at hWave; exact (hWave i).aestronglyMeasurable) (hinput u hu).2.2 hcoef

/-- Fixing the mark in the incident profile preserves hard-pair support and exchange symmetry. -/
theorem softSlice_profile (hU : IsCompact U) (hF : SmoothPackets c F U)
    (hu : u ∈ F) (a t : ℝ) (k : Shell 1) (j : Spins 1) (hk : k 0 ≠ 0) :
    let f := softSlice (softShiftProfile c a t (symmetrize u)) k j
    supported (permutedShellSet U) f ∧ symmetrize f = f := by
  intro f
  refine ⟨softSliceBracket_profile_supported hU hF hu a t k j hk, ?_⟩
  have ha {α : Type} (p : Fin 2 → α) (s : Fin 1 → α) :
      Fin.append p s ∘ Equiv.swap 0 1 = Fin.append (p ∘ Equiv.swap 0 1) s := by
    funext z
    fin_cases z <;> rfl
  have hSwap (q : Shell 2) (i : Spins 2) :
      f (q ∘ Equiv.swap 0 1) (i ∘ Equiv.swap 0 1) = f q i := by
    have he := softHard_profile c a t u (Fin.append q k) (Fin.append i j)
    rw [ha q k, ha i j] at he
    exact he
  funext q i
  rw [symmetrize_two_slots, hSwap]
  ring

private theorem softSliceBracket_kernel (c : Constants) (a t : ℝ) (u : Sector 2)
    (k : Shell 1) (j : Spins 1) (q : Shell 2) (i : Spins 2) (θ : Angle)
    (hs : symmetrize (softSlice (softShiftProfile c a t (symmetrize u)) k j) =
      softSlice (softShiftProfile c a t (symmetrize u)) k j) :
    softTreeKernel c (softSlice (softShiftProfile c a t (symmetrize u)) k j) q i θ =
      softSliceBracket_factor c a t k j (boostedRestPair (total q) θ) *
        softTreeKernel c u q i θ := by
  simp only [softTreeKernel, hs, softSliceBracket_profile_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem softSliceBracket_at (p : Packets x) (hUV : Hard U V) (hF : SmoothPackets c F U)
    (hu : u ∈ F) (a t : ℝ) (k : Shell 1) (j : Spins 1) (hk : k 0 ≠ 0)
    {g : Sector 2} (hg : supported V g) :
    bracketTree p (softSlice (softShiftProfile c a t (symmetrize u)) k j) g =
      ∫ q, (onShell q : ℂ) * ∑ i, conj (g q i) * softSlice (softIncidentShift c a t u) k j q i := by
  let f := softSlice (softShiftProfile c a t (symmetrize u)) k j
  let A := contraction (treeEntry c) f g
  obtain ⟨hf, hs⟩ := softSlice_profile hUV.1 hF hu a t k j hk
  have hs' : symmetrize f = f := hs
  have hHard := hard_permutedShellSet hUV
  have hg' : supported (permutedShellSet V) g :=
    ⟨hg.1, hg.2.mono fun _ hq hmem => hq fun hm => hmem ⟨Equiv.refl _, hm⟩⟩
  have hLaw := p.coarea 2 2 (by decide) (by decide)
  have hMarg := local_marginals hLaw
  obtain ⟨hL, hR⟩ := ae_shell_projections hLaw hMarg
  obtain ⟨d, hd, hP, hQ, _⟩ := hHard.2.2
  have hm {S : Set (Shell 2)} (hS : ∀ q ∈ S, (∀ i, d ≤ ‖q i‖) ∧ d ≤ invariantMass (total q)) :
      ∀ q ∈ S, massShell q := fun q hq => ⟨fun i => norm_pos_iff.mp (hd.trans_le ((hS q hq).1 i)),
        hd.trans_le (hS q hq).2⟩
  obtain ⟨_, _, hp, hq⟩ := hMarg _ _ hHard.1 hHard.2.1 (hm hP) (hm hQ)
  have hAi : Integrable A (p.measure 2 2) :=
    hard_contraction_integrable hLaw c hHard hf hg' (hL.ae hf.2) (hR.ae hg'.2) hp hq
  have hbr : bracketTree p f g = ∫ z, A z / 2 ∂p.measure 2 2 := by
    unfold bracketTree
    rw [(symmetrize_integrable hLaw (treeEntry_permutation c 2 2) f g hAi).2, integral_div]
    norm_num [A]
  have htimelike {q : Shell 2} (hq' : q ∈ V) : q ∈ pairTimelike :=
    future_total_of_massShell (hm hQ q ⟨Equiv.refl _, hq'⟩)
  have hKernel (q : Shell 2) (hq' : q ∈ V) (i : Spins 2) :
      Integrable (softTreeKernel c f q i) phaseTwo := by
    let T (s) (θ : Angle) :=
      softTrace c a s (boostedRestPair (total q) θ) (k 0) (j 0)
    have hT (s) (θ : Angle) : ‖T s θ‖ ≤ 4 * (total q).1 := by
      simpa only [T, total_boostedRestPair _ (htimelike hq') θ] using
        norm_softTrace_le c a s (boostedRestPair (total q) θ) hk (j 0)
    have hD : AEStronglyMeasurable (fun θ => T none θ - T (some t) θ) phaseTwo :=
      ((softTrace_angle_measurable c a none (total q) (k 0) (j 0)).sub
        (softTrace_angle_measurable c a (some t) (total q) (k 0) (j 0))).aestronglyMeasurable
    have hi := ((softTreeKernel_integrable hUV hF hu hq' i).mul_bdd (c := 8 * (total q).1)
      hD (ae_of_all _ fun θ => by
        have he := (norm_sub_le _ _).trans (add_le_add (hT none θ) (hT (some t) θ))
        linarith)).const_mul ((-c.vertex / (2 * ‖k 0‖) : ℝ) : ℂ)
    refine hi.congr (ae_of_all _ fun θ => ?_)
    rw [softSliceBracket_kernel c a t u k j q i θ hs]
    simp only [softSliceBracket_factor, T]
    ring
  have hSec (q : Shell 2) (i : Spins 2) :
      softHardSection c f q i = softSlice (softIncidentShift c a t u) k j q i := by
    rw [softHardSection]
    simp only [softSlice, softIncidentShift, softSliceBracket_first, softSliceBracket_last]
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro θ
    rw [softSliceBracket_kernel c a t u k j q i θ hs]
    unfold softSliceBracket_factor
    ring
  have hAngular (q : Shell 2) (θ : Angle) :
      A (boostedRestPair (total q) θ, q) / 2 =
        ∑ i, conj (g q i) * softTreeKernel c f q i θ := by
    unfold A contraction softTreeKernel
    simp only [hs', Finset.mul_sum]
    rw [Finset.sum_div, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hbr, softPair_integral p (hAi.div_const 2)]
  calc
    _ = ∫ q in pairTimelike, (onShell q : ℂ) *
        ∑ i, conj (g q i) * softSlice (softIncidentShift c a t u) k j q i := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := pairTimelike) hg.2] with q hgs
      simp only [hAngular]
      by_cases hq' : q ∈ V
      · rw [integral_finsetSum _ (fun i _ => (hKernel q hq' i).const_mul _)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul, ← softHardSection, hSec]
      · simp [hgs hq']
    _ = _ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hg.2] with q hgs hq'
      simp [hgs (mt htimelike hq')]

private theorem softSliceBracket_component (c : Constants) {v g : Sector 3}
    (hv : ∀ i, MemLp (fun k => cartesian c v k i) 2 volume)
    (hg : ∀ i, MemLp (fun k => cartesian c g k i) 2 volume) (i : Spins 3) :
    Integrable (fun k => (onShell k : ℂ) * (conj (v k i) * g k i)) volume := by
  let mask (b : Sector 3) : Sector 3 := fun k j => if j = i then b k j else 0
  have hm {b : Sector 3} (hb : ∀ j, MemLp (fun k => cartesian c b k j) 2 volume)
      (j : Spins 3) : MemLp (fun k => cartesian c (mask b) k j) 2 volume := by
    by_cases hj : j = i
    · simpa [mask, cartesian, hj] using hb j
    · simp [mask, cartesian, hj]
  refine ((softBand_pairing_exact c (mask v) (mask g)).2 (hm hv) (hm hg)).congr
    (ae_of_all _ fun k => ?_)
  change (onShell k : ℂ) * (∑ l, conj (mask v k l) * mask g k l) =
    (onShell k : ℂ) * (conj (v k i) * g k i)
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [mask]
  · intro j _ hj
    simp [mask, hj]
  · simp

/-- The incident three-body reading is the spectator integral of the ordinary hard bracket. -/
theorem softSlice_bracket (p : Packets x) (hUV : Hard U V) (hF : SmoothPackets c F U)
    (hu : u ∈ F) (hr : 0 < r)
    (hv : supported {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R} v) (a t : ℝ) :
    let f := softShiftProfile c a t (symmetrize u)
    let H (j : Spins 1) (k : Shell 1) := if ‖k 0‖ ∈ Icc r R then
      (onShell k : ℂ) * bracketTree p (softSlice f k j) (softSlice v k j) else 0
    (∀ j, Integrable (H j) volume) ∧
      softRead v (softIncidentShift c a t u) = ∑ j, ∫ k, H j k := by
  intro f H
  let P := {y : Shell 3 | firstTwo y ∈ V ∧ ‖y 2‖ ∈ Icc r R}
  let g := softIncidentShift c a t u
  let J (i : Spins 3) (y : Shell 3) := (onShell y : ℂ) * (conj (v y i) * g y i)
  let A (z : Shell 2 × Shell 1) := Fin.append z.1 z.2
  let B (j : Spins 1) (z : Shell 2 × Shell 1) := ∑ i : Spins 2, J (Fin.append i j) (A z)
  obtain ⟨hP, ⟨δ, hδ, hleg⟩, _, _⟩ := softBand_data (R := R) hUV hr
  obtain ⟨C, hC, hbound⟩ := softIncidentShift_bound hUV hF hr R
  have hm (j) : Measurable (fun k => g k j) :=
    softIncidentShift_measurable c a t (u := u)
      (fun i => ((hF.1 u hu).2.2 i 0).continuous.measurable) j
  obtain ⟨_, hG⟩ := (softBand_norm c hP hδ hleg (w := fun _ => g)
    (Eventually.of_forall fun _ => hm) hC
    (Eventually.of_forall fun _ k hk => hbound a t u hu k hk.1 hk.2)).1.exists
  have hJ (i) : Integrable (J i) volume := by
    refine (softSliceBracket_component c (softBand_memLp_cartesian c hv hδ hleg) hG i).congr ?_
    filter_upwards [hv.2] with k hk
    change (onShell k : ℂ) * (conj (v k i) * P.indicator g k i) = J i k
    by_cases hp : k ∈ P
    · exact congrArg (fun b => (onShell k : ℂ) * (conj (v k i) * b i))
        (indicator_of_mem hp g)
    · rw [indicator_of_notMem hp]
      simp [J, hk hp]
  have hA : MeasurePreserving A ((volume : Measure (Shell 2)).prod volume) volume :=
    fin_append_volume_preserving 2 1
  have hB (j) : Integrable (B j) ((volume : Measure (Shell 2)).prod volume) :=
    integrable_finsetSum _ fun i _ => hA.integrable_comp_of_integrable (hJ (Fin.append i j))
  have hSum (j : Spins 1) : Integrable (fun y => ∑ i : Spins 2, J (Fin.append i j) y) volume :=
    integrable_finsetSum _ fun i _ => hJ (Fin.append i j)
  have hFactor (j : Spins 1) (k : Shell 1) : (∫ q, B j (q, k)) =
      (onShell k : ℂ) * ∫ q, (onShell q : ℂ) *
        ∑ i, conj (softSlice v k j q i) * softSlice g k j q i := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro q
    have hw : onShell (Fin.append q k) = onShell q * onShell k := by
      simp only [onShell, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    simp only [B, J, A, softSlice, hw, Complex.ofReal_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hAe (j : Spins 1) : (fun k => ∫ q, B j (q, k)) =ᵐ[volume] H j := by
    filter_upwards [softSlice_supported hv j, softSliceBracket_ae_append hv.2] with k hk hkSupp
    rw [hFactor]
    by_cases hb : ‖k 0‖ ∈ Icc r R
    · have hkne := norm_pos_iff.mp (hr.trans_le hb.1)
      simp only [H, ite_eq_left hb]
      rw [softSliceBracket_at p hUV hF hu a t k j hkne hk]
    · simp only [H, ite_eq_right hb]
      have hz : ∀ᵐ q : Shell 2 ∂volume, softSlice v k j q = 0 := by
        filter_upwards [hkSupp] with q hq
        have hzero := hq (fun hy => hb ((softSliceBracket_last q k) ▸ hy.2))
        funext i
        simp only [softSlice, hzero, Pi.zero_apply]
      have he : (∫ q, (onShell q : ℂ) * ∑ i,
          conj (softSlice v k j q i) * softSlice g k j q i) = 0 := by
        rw [← integral_zero (μ := (volume : Measure (Shell 2))) (G := ℂ)]
        apply integral_congr_ae
        filter_upwards [hz] with q hq
        simp [hq]
      rw [he, mul_zero]
  refine ⟨fun j => (hB j).integral_prod_right.congr (hAe j), ?_⟩
  calc
    softRead v g = ∑ j : Spins 1, ∫ y, ∑ i : Spins 2, J (Fin.append i j) y := by
      rw [← integral_finsetSum Finset.univ (fun j _ => hSum j)]
      apply integral_congr_ae
      apply ae_of_all
      intro y
      simp only [Finset.mul_sum, J]
      rw [Finset.sum_comm]
      exact ((Fin.appendEquiv (α := Component) 2 1).sum_comp _).symm.trans
        (Fintype.sum_prod_type (fun z : Spins 2 × Spins 1 => J (Fin.append z.1 z.2) y))
    _ = ∑ j : Spins 1, ∫ z, B j z ∂(volume : Measure (Shell 2)).prod volume := by
      apply Finset.sum_congr rfl
      intro j _
      have ha : AEStronglyMeasurable (fun y => ∑ i : Spins 2, J (Fin.append i j) y)
          (((volume : Measure (Shell 2)).prod volume).map A) := by
        rw [hA.map_eq]
        exact (integrable_finsetSum _ fun i _ => hJ (Fin.append i j)).aestronglyMeasurable
      have he := integral_map hA.measurable.aemeasurable ha
      rw [hA.map_eq] at he
      exact he
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_prod_symm _ (hB j)]
      exact integral_congr_ae (hAe j)

end QG.Scalar.Scattering
