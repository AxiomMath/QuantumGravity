import QG.Scalar.Laboratory.Newton.Probes.NewtonHitLower
import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSectorSum
import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
import QG.Boson.Vacuum

/-! Spatial translations and their square-integrable clipped annihilation rows. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition Removal QG.Spectral
open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countOuterRow from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private wickVertexDyadic_finset_sectorMass
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicSectorSum

set_option autoImplicit false

def newtonHitTranslate (b : Space3) (f : Amp) : Amp :=
  sharpMomentumPhase (fun k => ⟪k,b⟫_ℝ) 1 f

theorem newtonHitTranslate_valid (b : Space3) {f : Amp} (hf : Amplitude f) :
    Amplitude (newtonHitTranslate b f) :=
  sharpMomentumPhase_valid (measurable_id.inner measurable_const) 1 hf

theorem newtonHitTranslate_continuous {f : Amp} (hf : Amplitude f) :
    Continuous (fun b : Space3 => ampLp (newtonHitTranslate b f)) := by
  have he (b : Space3) : newtonHitTranslate b f = DS.translate (-b) f := by
    funext k
    simp [newtonHitTranslate, sharpMomentumPhase, wave, DS.translate, cis, inner_neg_right]
  simp_rw [he]
  exact (Geometry.ampLp_translate_continuous hf).comp continuous_neg

/-- At fixed count, the translated lowering varies continuously in operator norm. -/
theorem newtonHitLower_translate_continuous (n : ℕ) {f : Amp} (hf : Amplitude f) :
    Continuous (fun b : Space3 => newtonHitLower n (newtonHitTranslate_valid b hf)) := by
  refine continuous_iff_continuousAt.mpr fun b => tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun c => newtonHitLower_lipschitz n (newtonHitTranslate_valid c hf)
      (newtonHitTranslate_valid b hf)) ?_
  have h := tendsto_iff_dist_tendsto_zero.mp
    ((newtonHitTranslate_continuous hf).continuousAt (x := b)).tendsto
  simpa only [mul_zero] using h.const_mul (∑ k ∈ Finset.range n, Real.sqrt ((k : ℝ) + 1))

private theorem hitTranslate_probe (b : Space3) (f : Amp) :
    relativeEntry_countProbe (newtonHitTranslate b f) 0 = relativeEntry_countProbe f b := by
  funext a
  simp [relativeEntry_countProbe, newtonHitTranslate, sharpMomentumPhase, Pi.smul_apply,
    smul_eq_mul, wave, cis, ← Complex.exp_conj]

private theorem hitTranslate_annihilation_congr (k : ℕ) {K J : Modes 1 → ℂ}
    (hK : MemLp K 2 (dm 1)) (hJ : MemLp J 2 (dm 1)) (he : K = J) :
    relativeEntry_countAnnihilation completedSectors k hK =
      relativeEntry_countAnnihilation completedSectors k hJ := by
  subst J
  rfl

private theorem hitTranslate_lower_sum (n : ℕ) {f : Amp} (hf : Amplitude f)
    (v : completedHilbert.E) (b : Space3) :
    newtonHitLower n (newtonHitTranslate_valid b hf) v =
      ∑ k ∈ Finset.range n, countOuterRow completedSectors k hf v b := by
  rw [newtonHitLower, sum_apply]
  exact Finset.sum_congr rfl fun k _ =>
    DFunLike.congr_fun (hitTranslate_annihilation_congr k _ _ (hitTranslate_probe b f)) v

/-- The momentum phase gives the exact spatial conjugate of the clipped lowering. -/
theorem newtonHitLower_translate_spatial {hbar : ℝ} (hh : hbar ≠ 0) (n : ℕ)
    {f : Amp} (hf : Amplitude f) (v : completedHilbert.E) (b : Space3) :
    newtonHitLower n (newtonHitTranslate_valid b hf) v =
      countSpatial completedSectors hbar b
        (newtonHitLower n hf (countSpatial completedSectors hbar (-b) v)) := by
  rw [hitTranslate_lower_sum n hf v b, newtonHitLower, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ =>
    relativeEntry_countAnnihilation_spatial completedSectors hh k hf v b

/-- The translated clipped lowering is square integrable in the spatial
parameter, uniformly over unit inputs at a fixed count ceiling. -/
theorem newtonHitLower_translate_memLp (n : ℕ) {f : Amp} (hf : Amplitude f)
    {M : ℝ} (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : completedHilbert.E,
      let A := fun b : Space3 => newtonHitLower n (newtonHitTranslate_valid b hf) v
      MemLp A 2 volume ∧ (∫ b, ‖A b‖ ^ 2) ≤ C * ‖v‖ ^ 2 := by
  let S := completedSectors
  let K : ℝ := (Fintype.card (Spins 1) : ℝ) * ((2 * Real.pi)^3 * M^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(n : ℝ) * (K * n), by positivity, ?_⟩
  intro v A
  let I := Finset.range n
  let R (k : ℕ) := countOuterRow S k hf v
  let mass (k : ℕ) := (sectorInner (S.wave (1+k) v) (S.wave (1+k) v)).re
  have hA (b : Space3) : A b = ∑ k ∈ I, R k b := hitTranslate_lower_sum n hf v b
  have hRow (k : ℕ) := relativeEntry_countPhysicalRow_sq S one_ne_zero k hf hSup v
  have hLp : MemLp A 2 volume := by
    rw [funext hA]
    exact memLp_finsetSum I fun k _ => (hRow k).1
  have hInt (k : ℕ) : Integrable (fun b => ‖R k b‖ ^ 2) :=
    (hRow k).1.integrable_norm_pow (by decide : 2 ≠ 0)
  have hBound (k : ℕ) (hk : k ∈ I) :
      (∫ b, ‖R k b‖ ^ 2) ≤ (K * n) * mass k := by
    have hk' : (k : ℝ) + 1 ≤ n := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hMass : 0 ≤ mass k := by
      change 0 ≤ (sectorInner (S.wave (1+k) v) (S.wave (1+k) v)).re
      rw [← sector_integral_sq (S.valid (1+k) v)]
      positivity
    refine (hRow k).2.trans ?_
    change K * (((k : ℝ) + 1) * mass k) ≤ (K * n) * mass k
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk' hMass) hK
  have hFinite : (∑ k ∈ I, mass k) ≤ ‖v‖ ^ 2 :=
    wickVertexDyadic_finset_sectorMass S v (f := fun k => 1+k)
      (fun _ _ he => Nat.add_left_cancel he) I
  refine ⟨hLp, ?_⟩
  calc
    _ ≤ ∫ b, (n : ℝ) * ∑ k ∈ I, ‖R k b‖ ^ 2 := by
      refine integral_mono (hLp.integrable_norm_pow (by decide : 2 ≠ 0))
        ((integrable_finsetSum I fun k _ => hInt k).const_mul _) (fun b => ?_)
      rw [hA]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simpa only [I, Finset.card_range] using
        sq_sum_le_card_mul_sum_sq (s := I) (f := fun k => ‖R k b‖)
    _ = (n : ℝ) * ∑ k ∈ I, ∫ b, ‖R k b‖ ^ 2 := by
      rw [integral_const_mul, integral_finsetSum I (fun k _ => hInt k)]
    _ ≤ (n : ℝ) * ((K * n) * ‖v‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum hBound).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hFinite (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private theorem hitTranslate_vacuum_cut {g : Amp} (hg : Amplitude g) :
    newtonHitQ 0 (completedSectors.expVec g) = (completedSectors.fock 1).o := by
  let S := completedSectors
  let F := S.fock 1
  apply S.ext
  intro m
  have hCut : S.wave m (newtonHitQ 0 (S.expVec g)) =ᵐ[volume]
      if m ≤ 0 then S.wave m (S.expVec g) else 0 :=
    particleCut_wave S 0 m (S.expVec g)
  cases m with
  | zero =>
    filter_upwards [hCut, S.exponential hg 0, S.exponential zero_amplitude 0] with k hc hg' hv
    change S.wave 0 (newtonHitQ 0 (S.expVec g)) k = S.wave 0 (S.expVec 0) k
    rw [hc, ite_eq_left le_rfl, hg', hv]
    funext i
    simp [exponentialSector]
  | succ m =>
    rw [ite_eq_right (Nat.not_succ_le_zero m)] at hCut
    exact hCut.trans (vacuum_positive F (Nat.succ_ne_zero m)).symm

/-- Pairing the translated bounded mode with any physical amplitude gives
a square-integrable scalar function of the translation parameter. -/
theorem newtonHitTranslate_pair_memLp {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {M : ℝ} (hSup : ∀ i, ∀ᵐ k ∂volume, ‖f k i‖ ≤ M) :
    MemLp (fun b : Space3 => pairAmp (newtonHitTranslate b f) g) 2 volume := by
  let S := completedSectors
  let F := S.fock 1
  obtain ⟨_, _, h⟩ := newtonHitLower_translate_memLp 1 hf hSup
  have hp := MemLp.const_inner (𝕜 := ℂ) F.o (h (S.expVec g)).1
  have he (b : Space3) :
      ⟪F.o, newtonHitLower 1 (newtonHitTranslate_valid b hf) (S.expVec g)⟫_ℂ =
        pairAmp (newtonHitTranslate b f) g := by
    rw [newtonHitLower_coherent 0 (newtonHitTranslate_valid b hf) hg,
      hitTranslate_vacuum_cut hg, inner_smul_right, vacuum_unit, mul_one]
  exact (memLp_congr_ae (ae_of_all _ he)).mp hp

end QG.Scalar.Laboratory
