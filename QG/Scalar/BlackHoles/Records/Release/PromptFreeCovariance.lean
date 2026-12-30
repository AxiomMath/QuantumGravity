import QG.Canonical.BlackHoles.OldPrompt
import QG.Boson.Ordinary

/-! Weyl covariance for the literal outer-band modulation in the released row. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH QG.Boson Recognition

variable {c : Constants} {x : Realized c}

private def bandAngle (c : Constants) (R u : ℝ) (X k : Space3) : ℝ :=
  if outerBand R (frequency c k) then -(⟪X, c.length • k⟫_ℝ + u * frequency c k) else 0

private def modAmp (c : Constants) (R u : ℝ) (X : Space3) (g : Amp) : Amp :=
  fun k => cis (bandAngle c R u X k) • g k

private theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private theorem modAmp_valid (R u : ℝ) (X : Space3) {g : Amp} (hg : Amplitude g) :
    Amplitude (modAmp c R u X g) := by
  have hb : MeasurableSet {k : Space3 | outerBand R (frequency c k)} :=
    measurableSet_Icc.preimage (by unfold frequency; fun_prop)
  have hm : Measurable (bandAngle c R u X) := by
    exact Measurable.ite hb (by unfold frequency; fun_prop) measurable_const
  refine ⟨fun a => ?_, ?_⟩
  · have hcis : Continuous cis := by unfold cis; fun_prop
    refine (hg.1 a).congr_norm ((hcis.measurable.comp hm).aestronglyMeasurable.mul
      (hg.1 a).aestronglyMeasurable) ?_
    exact ae_of_all _ fun k => by simp [modAmp, norm_cis]
  · filter_upwards [hg.2] with k hk
    exact screen_smul _ hk

private theorem modAmp_add (R u : ℝ) (X : Space3) (f g : Amp) :
    modAmp c R u X (f + g) = modAmp c R u X f + modAmp c R u X g := by
  funext k
  exact smul_add _ _ _

private theorem modAmp_pair (R u : ℝ) (X : Space3) (f g : Amp) :
    pairAmp (modAmp c R u X f) (modAmp c R u X g) = pairAmp f g := by
  unfold pairAmp
  congr 1
  funext k
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : conj (cis (bandAngle c R u X k)) * cis (bandAngle c R u X k) = 1 := by
    rw [Complex.conj_mul', norm_cis]
    norm_num
  simp only [modAmp, Pi.smul_apply, smul_eq_mul, map_mul]
  calc
    _ = (conj (cis (bandAngle c R u X k)) * cis (bandAngle c R u X k)) *
        (conj (f k a) * g k a) := by ring
    _ = _ := by rw [h, one_mul]

private theorem bandPhase_prod (R u : ℝ) (X : Space3) {n : ℕ} (k : Shell n) (j : Spins n) :
    cis (-(⟪X, momentumBand c R k⟫_ℝ + u * sectorCharge c R 0 false n k j)) =
      ∏ a, cis (bandAngle c R u X (k a)) := by
  have he : -(⟪X, momentumBand c R k⟫_ℝ + u * sectorCharge c R 0 false n k j) =
      ∑ a, bandAngle c R u X (k a) := by
    rw [momentumBand, inner_sum, sectorCharge, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : outerBand R (frequency c (k a)) <;> simp [bandAngle, ha]
  rw [he]
  simp only [cis, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

private theorem free_on_exp (R u : ℝ) (X : Space3) (U : Unitary x.H x.H)
    (hU : ∀ v, freePhase x R u X v (U v)) {g : Amp} (hg : Amplitude g) :
    U (x.F.expVec g) = x.F.expVec (modAmp c R u X g) := by
  let F := x.F
  let S : Sectors x.H := ⟨F.wave, F.valid, F.inner, F.full⟩
  apply S.ext
  intro n
  change x.F.wave n (U (x.F.expVec g)) =ᵐ[volume] x.F.wave n (x.F.expVec (modAmp c R u X g))
  filter_upwards [hU (x.F.expVec g) n, x.F.exponential _ hg n,
    x.F.exponential _ (modAmp_valid (c := c) R u X hg) n] with k h hf hg'
  funext j
  rw [h, hf, hg', bandPhase_prod]
  simp only [exponentialSector, modAmp, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    mul_div_assoc]

private theorem fock_total (F : Fock x.H c.hbar) :
    Total (fun g : ValidAmp => F.expVec g) := by
  exact (totalSpan _).mpr ((coherent_range F.expVec).symm ▸ F.total)

private theorem fock_D_ae (F : Fock x.H c.hbar) {f g : Amp} (hf : Amplitude f)
    (hg : Amplitude g) (he : f =ᵐ[volume] g) : F.D f = F.D g := by
  let S : Sectors x.H := ⟨F.wave, F.valid, F.inner, F.full⟩
  apply unitaryOnTotal (fock_total F)
  rintro ⟨a, ha⟩
  change F.D f (F.expVec a) = F.D g (F.expVec a)
  rw [F.ordinary _ _ hf ha, F.ordinary _ _ hg ha, realFrame_pair_congr he he,
    realFrame_pair_congr he (Filter.EventuallyEq.rfl (f := a))]
  congr 1
  apply S.ext
  intro n
  have h := S.expVec_congr (amplitude_add hf ha) (amplitude_add hg ha)
    (he.add Filter.EventuallyEq.rfl)
  change F.wave n (F.expVec (f + a)) =ᵐ[volume] F.wave n (F.expVec (g + a))
  calc
    _ =ᵐ[volume] exponentialSector (f + a) n := F.exponential _ (amplitude_add hf ha) n
    _ =ᵐ[volume] S.wave n (S.expVec (f + a)) := (S.exponential (amplitude_add hf ha) n).symm
    _ =ᵐ[volume] S.wave n (S.expVec (g + a)) := by rw [h]
    _ =ᵐ[volume] exponentialSector (g + a) n := S.exponential (amplitude_add hg ha) n
    _ =ᵐ[volume] _ := (F.exponential _ (amplitude_add hg ha) n).symm

/-- The outer-band phase of the canonical modulation conjugates the
ordinary Weyl into the one-particle recentered Weyl at the join date. -/
theorem freePhase_joinWeyl (R : ℝ) (l : Tag) (U : Unitary x.H x.H)
    (hU : ∀ v, freePhase x R (Canonical.OldPrompt.joinAge R l) (centre l) v (U v))
    (g : Amp) (hg : Amplitude g)
    (hband : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0) (v : x.H.E) :
    U (x.F.D g v) = x.F.D (Canonical.OldPrompt.atJoin c R l g) (U v) := by
  let u := Canonical.OldPrompt.joinAge R l
  let T := modAmp c R u (centre l)
  have hd : U (x.F.D g v) = x.F.D (T g) (U v) := by
    have he : (x.F.D g).trans U = U.trans (x.F.D (T g)) := by
      apply unitaryOnTotal (fock_total x.F)
      intro ⟨a, ha⟩
      change U (x.F.D g (x.F.expVec a)) = x.F.D (T g) (U (x.F.expVec a))
      rw [x.F.ordinary _ _ hg ha, map_smul, free_on_exp R u (centre l) U hU (amplitude_add hg ha),
        free_on_exp R u (centre l) U hU ha,
        x.F.ordinary _ _ (modAmp_valid (c := c) R u (centre l) hg) (modAmp_valid (c := c) R u (centre l) ha)]
      simp only [modAmp_add, modAmp_pair]
    exact DFunLike.congr_fun he v
  have hsame : T g =ᵐ[volume] Canonical.OldPrompt.atJoin c R l g := by
    filter_upwards [hband] with k hk
    funext a
    rw [Canonical.OldPrompt.atJoin_phase]
    by_cases hb : outerBand R (frequency c k)
    · simp [T, u, modAmp, bandAngle, hb]
    · simp [T, modAmp, hk hb]
  have hv : Amplitude (Canonical.OldPrompt.atJoin c R l g) := by
    refine ⟨fun a => (modAmp_valid (c := c) R u (centre l) hg).1 a |>.ae_eq ?_, ?_⟩
    · exact hsame.fun_comp (fun z => z a)
    · filter_upwards [(modAmp_valid (c := c) R u (centre l) hg).2, hsame] with k hk he
      rwa [← he]
  rw [hd, fock_D_ae x.F (modAmp_valid (c := c) R u (centre l) hg) hv hsame]

end QG.Scalar.Records
