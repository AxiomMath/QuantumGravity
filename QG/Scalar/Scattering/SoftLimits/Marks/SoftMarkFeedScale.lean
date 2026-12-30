import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkFeed
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSliceDual

/-! Transfer the physical anisotropic hard slice to the doubled
response. The cubic scale factors use only the hard integration chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private spaceDilation_average_change softMarkInput_dilate softMarkAngle_dilate
  from QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDilation

variable {c : Constants} {P Q : Set (Shell 2)} {a B : ℝ} {t s d : ℝ}
    {u : Sector 2} {i : Spins 3}

def softMarkFeedPair (cross : Bool) (X Y : SoftMarkArrow) (c : Constants) (D : RareGapCut)
    (σ : Equiv.Perm (Fin 2)) (i : Spins 3) (j : ℕ) (B a t s d : ℝ) (u : Sector 2)
    (k : Shell 1) (q : Shell 2) : ℂ :=
  ∫ p, cis (softMarkAngle cross t s q p) * (softMarkProduct cross X Y c D j 1 q p *
    softMarkFeed c B a d u (Fin.append (softMarkInput cross q p ∘ σ) (a^6 • k)) i)

private theorem feed_scaled (σ : Equiv.Perm (Fin 2)) (ha : 0 < a)
    (h : ∀ y, softMarkFeed c B a d u y i ≠ 0 → a⁻¹ • firstTwo y ∈ softMarkPairCut c P)
    (q : Shell 2) (k : Shell 1) :
    softMarkFeed c B a d u (Fin.append ((a • q) ∘ σ) (a^6 • k)) i =
      ((a : ℂ)^11)⁻¹ *
        ((softMarkPairCut c P).indicator (fun _ => (1 : ℂ)) q *
          softMarkImage c B P a d u σ i k q) := by
  by_cases hq : q ∈ softMarkPairCut c P
  · rw [softMarkImage,indicator_of_mem hq,indicator_of_mem hq,one_mul]
    exact cartesian_hardShiftFreeMarked_append c B ha d (symmetrize u) (q ∘ σ) k i
  · rw [indicator_of_notMem hq,zero_mul,mul_zero]
    by_contra hn
    have hm := h _ hn
    have he : firstTwo (Fin.append ((a • q) ∘ σ) (a^6 • k)) = a • (q ∘ σ) := by
      funext l; fin_cases l <;> rfl
    rw [he,inv_smul_smul₀ ha.ne'] at hm
    exact hq ((softMarkPairCut_perm c P q σ).mp hm)

theorem softMark_feed_scale (cross : Bool) (X Y : SoftMarkArrow) (D : RareGapCut)
    (σ : Equiv.Perm (Fin 2)) (j : ℕ) (ha : 0 < a)
    (h : ∀ y, softMarkFeed c B a d u y i ≠ 0 → a⁻¹ • firstTwo y ∈ softMarkPairCut c P)
    (t s : ℝ) (k : Shell 1) (Q : Set (Shell 2)) :
    ∀ᵐ q : Shell 2 ∂volume, q ∈ softMarkPairCut c Q →
      (a : ℂ)^9 * softMarkFeedPair cross X Y c D σ i j B a t s d u k (a • q) =
        softMarkResponse cross (softMarkMasked cross X Y c D P Q j a) (a*t) (a*s)
          (softMarkImage c B P a d u σ i k) q := by
  filter_upwards [Measure.ae_ae_of_ae_prod (softMark_scale cross X Y c D j ha)] with q hq hmem
  let G (p : Space3) := cis (softMarkAngle cross t s (a • q) p) *
    (softMarkProduct cross X Y c D j 1 (a • q) p *
      softMarkFeed c B a d u (Fin.append (softMarkInput cross (a • q) p ∘ σ) (a^6 • k)) i)
  have hG : (∫ p, G p) = (a : ℂ)^3 * ∫ p, G (a • p) := by
    rw [← integral_const_mul]
    simpa only [Complex.real_smul,Complex.ofReal_pow] using
      (spaceDilation_average_change G ha).symm
  change (a : ℂ)^9 * (∫ p, G p) = _
  rw [hG,← mul_assoc,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hq] with p hp
  dsimp only [G,softMarkMasked]
  rw [softMarkAngle_dilate cross ha,softMarkInput_dilate,feed_scaled σ ha h,
    indicator_of_mem hmem,one_mul,← hp]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne']

theorem softMark_feed_energy (cross : Bool) (X Y : SoftMarkArrow) (D : RareGapCut)
    (σ τ : Equiv.Perm (Fin 2)) (j : ℕ) (ha : 0 < a)
    (h : ∀ y, softMarkFeed c B a d u y i ≠ 0 → a⁻¹ • firstTwo y ∈ softMarkPairCut c P)
    (t s : ℝ) (k : Shell 1) (z : ℂ) (w : Shell 3 → ℂ)
    (hw : ∀ q ∈ softMarkPairCut c Q, w (Fin.append (a • q) (a^6 • k)) =
      z * softMarkFeedPair cross X Y c D σ i j B a t s d u k ((a • q) ∘ τ)) :
    softMarkSliceEnergy c Q a w k =
      ‖z‖^2 * ∫ q, ‖softMarkResponse cross (softMarkMasked cross X Y c D P Q j a) (a*t) (a*s)
        (softMarkImage c B P a d u σ i k) q‖^2 := by
  let G := softMarkResponse cross (softMarkMasked cross X Y c D P Q j a) (a*t) (a*s)
    (softMarkImage c B P a d u σ i k)
  have he : MeasurableEmbedding (fun q : Shell 2 => q ∘ τ) := by
    rw [← show ⇑(shellPermHomeomorph τ) = fun k : Shell 2 => k ∘ τ from
      funext (shellPermHomeomorph_apply τ)]
    exact (shellPermHomeomorph τ).measurableEmbedding
  have hτ := shell_perm_preserving τ
  rw [softMarkSliceEnergy,← hτ.integral_comp he (fun q => ‖G q‖^2),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hτ.quasiMeasurePreserving.ae (softMark_feed_scale cross X Y D σ j ha h t s k Q)]
    with q hq
  change ‖(softMarkPairCut c Q).indicator
    (fun x => (a : ℂ)^9 * w (Fin.append (a • x) (a^6 • k))) q‖^2 =
      ‖z‖^2 * ‖G (q ∘ τ)‖^2
  by_cases hm : q ∈ softMarkPairCut c Q
  · rw [indicator_of_mem hm,hw q hm,mul_left_comm _ z,norm_mul,mul_pow]
    exact congrArg (fun b : ℂ => ‖z‖^2 * ‖b‖^2) (hq ((softMarkPairCut_perm c Q q τ).mpr hm))
  · have hm' := mt (softMarkPairCut_perm c Q q τ).mp hm
    simp only [indicator_of_notMem hm,G,softMarkResponse,softMarkMasked,indicator_of_notMem hm',
      zero_mul,mul_zero,integral_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]

end QG.Scalar.Scattering
