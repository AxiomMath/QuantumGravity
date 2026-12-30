import QG.Scalar.Scattering.Clustering.FastConversionPhysical
import QG.Scalar.Scattering.Clustering.FastConversionPair
import QG.Scalar.Scattering.Clustering.FastShiftTrial
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! `sp:II:five`. The two surviving pair conversions with one cubic, tested on the hard
incoming and outgoing packets. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical Canonical.LogMass

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}

private theorem conversion_weak_bound (u : ℕ → x.H.E)
    (hw : ∀ v, Tendsto (fun j => ⟪v,u j⟫_ℂ) atTop (𝓝 0)) :
    ∃ B : ℝ, ∀ j, ‖u j‖ ≤ B := by
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun j => innerSL ℂ (u j)) (by
    intro v
    obtain ⟨D,hD⟩ := (hw v).norm.bddAbove_range
    refine ⟨D,fun j => ?_⟩
    rw [innerSL_apply_apply, norm_inner_symm]
    exact hD (mem_range_self j))
  exact ⟨C,fun j => by simpa only [innerSL_apply_norm] using hC j⟩

private theorem conversion_weight {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    (f z : ℕ → ℂ) (hz : Tendsto z atTop (𝓝 0))
    (hf : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ‖f j - (a j : ℂ)^2 * z j‖ < ε * a j ^ 2) :
    Tendsto (fun j => (a j : ℂ) * f j / (a j : ℂ)^3) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ha.eventually self_mem_nhdsWithin, hf _ (half_pos hε),
    hz.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < ε/2 by simpa using half_pos hε))]
    with j ha' h₁ h₂
  have hj : 0 < a j := ha'
  have hz' : ‖(a j : ℂ)^2 * z j‖ < ε/2 * a j ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hj.le, mul_comm]
    exact mul_lt_mul_of_pos_right h₂ (by positivity)
  have h : ‖f j‖ < ε * a j ^ 2 :=
    (norm_le_norm_sub_add _ _).trans_lt ((add_lt_add h₁ hz').trans_eq (by ring))
  rw [dist_zero_right, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hj.le, div_lt_iff₀ (by positivity)]
  exact (mul_lt_mul_of_pos_left h hj).trans_eq (by ring)

private theorem conversion_trial_one {n : ℕ} (p : Packets x) (u : Sector n) :
    p.trial 1 u = p.inject n u := by
  exact congrArg (p.inject n) (by funext k i; simp [rescalePacket])

/-- With a weakly null divided scalar split and a strongly null divided
tensor join, both weight-three contributions from the lower product
vanish. The angular caps, both shifts and the six-leg remainder are
included. Either experiment is allowed by the choice of `out`. -/
theorem fastConversion_one_cubic
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (gain : LowerGainOrdinaryRows p A)
    {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)} {G : Set (Sector 3)}
    (hard : Hard P Q) (hF' : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hsc : ∀ u ∈ F, ScalarPair u) (hten : ∀ v ∈ G, TensorTriple v)
    {a t s : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun j => a j * t j) atTop (times out))
    (hs : Tendsto (fun j => a j * s j) atTop (times (!out)))
    (f : ℕ → Sector 2) (g' : ℕ → Sector 3) (hf : ∀ j, f j ∈ F) (hg : ∀ j, g' j ∈ G)
    (U V : ℕ → x.H.E) {D : ℝ}
    (he : ∀ j, boundedEnergy x D (U j) ∧ boundedEnergy x D (V j))
    (hn : ∀ j, x.F.number.P {3} (U j) = U j ∧ x.F.number.P {2} (V j) = V j)
    (hU : ∀ j, fastTwoScalars x (U j) = U j)
    (hV : ∀ j, ∀ᵐ l ∂volume, ∀ i, x.F.wave 2 (V j) l i ≠ 0 → ∀ b, i b ≠ sc)
    (hw : ∀ v, Tendsto (fun j => ⟪v,U j⟫_ℂ) atTop (𝓝 0))
    (hz : Tendsto V atTop (𝓝 0)) :
    Tendsto (fun j => ⟪datedLower L (s j) (p.trial (a j) (g' j)),
      datedLower L (t j) ((a j : ℂ) • x.F.scaling (a j)⁻¹ (U j))⟫_ℂ /
      (a j : ℂ)^3) atTop (𝓝 0) ∧
    Tendsto (fun j => ⟪datedLower L (s j) ((a j : ℂ) • x.F.scaling (a j)⁻¹ (V j)),
      datedLower L (t j) (p.trial (a j) (f j))⟫_ℂ / (a j : ℂ)^3) atTop (𝓝 0) := by
  obtain ⟨E,hE,K,hK,htrial⟩ := fastTrial_window p hard hF' hG
  obtain ⟨δ,_,hspin⟩ := fastShift_trial_pos p hard hF' hG hsc hten
  obtain ⟨B₁,hB₁⟩ := conversion_weak_bound U hw
  obtain ⟨B₂,hB₂⟩ := hz.norm.bddAbove_range
  let M := max K (max B₁ B₂)
  have hM : 0 < M := hK.trans_le (le_max_left _ _)
  have hD' : 0 < max D E := hE.trans_le (le_max_right _ _)
  have hbound (j : ℕ) := htrial 1 one_pos (f j) (hf j) (g' j) (hg j)
  have hsp (j : ℕ) := hspin 1 one_pos (f j) (hf j) (g' j) (hg j)
  simp only [one_mul, conversion_trial_one] at hbound hsp
  obtain ⟨_,hQ,r,hr,_,hleg,_⟩ := hard
  constructor
  · obtain ⟨T,Y,C,hC,_,_,hT,happrox⟩ :=
      fastConversion_lower S hF L hp h g gain hD' 1 le_rfl ha out ht hs
    have hz' := fastConversion_split_pair p hQ hr (fun k hk => (hleg k hk).1) hG
      (Y := conj (if out then -Complex.I else Complex.I) • Y.adjoint)
      hC (fun v => hT v) hB₁ hw g' hg
    have hlim := conversion_weight ha
      (fun j => datedLowerEntry L (a j) (t j) (s j) (U j) (p.inject 3 (g' j))) _ hz' (by
        intro ε hε
        filter_upwards [happrox M hM ε hε] with j hj
        obtain ⟨_,hV',_,hVn⟩ := hbound j
        obtain ⟨_,hnv,_,_,htens⟩ := hsp j
        exact hj _ _ (boundedEnergy_mono (le_max_left _ _) (he j).1)
          (boundedEnergy_mono (le_max_right _ _) hV')
          ((hB₁ j).trans ((le_max_left _ _).trans (le_max_right _ _)))
          (hVn.trans (le_max_left _ _)) (by simpa using (hn j).1) (by simpa using hnv) (hU j)
          (htens.mono fun _ hl i hi b => (hl i hi b).1))
    refine hlim.congr' ?_
    filter_upwards [ha.eventually self_mem_nhdsWithin] with j hj
    rw [fastConversion_trial_dilate p hj _ (hG.1 _ (hg j)).2.1, map_smul, inner_smul_right]
    rfl
  · obtain ⟨T,_,C,hC,_,_,_,happrox⟩ :=
      fastConversion_lower S hF L hp h g gain hD' 0 (by decide) ha out ht hs
    have hz' : Tendsto (fun j => ⟪V j,T j (p.inject 2 (f j))⟫_ℂ) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hlim := hz.norm.mul_const (C*K)
      rw [norm_zero, zero_mul] at hlim
      have hC' := (norm_nonneg _).trans (hC 0)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (((T j).le_of_opNorm_le (hC j) _).trans
          (mul_le_mul_of_nonneg_left (hbound j).2.2.1 hC')) (norm_nonneg _))
    have hlim := conversion_weight ha
      (fun j => datedLowerEntry L (a j) (t j) (s j) (p.inject 2 (f j)) (V j)) _ hz' (by
        intro ε hε
        filter_upwards [happrox M hM ε hε] with j hj
        obtain ⟨hU',_,hUn,_⟩ := hbound j
        obtain ⟨hnu,_,hsc',_⟩ := hsp j
        exact hj _ _ (boundedEnergy_mono (le_max_right _ _) hU')
          (boundedEnergy_mono (le_max_left _ _) (he j).2)
          (hUn.trans (le_max_left _ _))
          ((hB₂ (mem_range_self j)).trans ((le_max_right _ _).trans (le_max_right _ _)))
          (by simpa using hnu) (by simpa using (hn j).2) hsc' (hV j))
    refine hlim.congr' ?_
    filter_upwards [ha.eventually self_mem_nhdsWithin] with j hj
    rw [fastConversion_trial_dilate p hj _ (hF'.1 _ (hf j)).2.1, map_smul, inner_smul_left,
      Complex.conj_ofReal]
    rfl

end QG.Scalar.Scattering
