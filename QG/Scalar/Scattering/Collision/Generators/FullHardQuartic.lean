import QG.Scalar.Scattering.Collision.Generators.FullHardLeading
import QG.Scalar.Scattering.Collision.Generators.FullSmallGraph
import QG.Scalar.Scattering.Collision.Angular.PairHardError

/-! Undated valence-four hard scattering for the installed full spectrum. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 250000 in
private theorem full_pair_lifted_hard {c : Constants} {x : Realized c} (p : Packets x) (A : CollisionData)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {P Q : Set (Shell 2)} (h : Hard P Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v →
      ‖lifted p (prescribedBlock A c true) 2 2 0 (p.trial a u) (p.trial a v) -
        a ^ 2 * bracketTree p u v‖ ≤
        C * a ^ 4 * (1 + |Real.log a|) ^ (2 : ℕ) *
        normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨D, hD, hcontraction⟩ := pairHard_contraction_bound p h
  obtain ⟨B, hB, hpoint⟩ := full_pairKernel_hard A c hcharge (hard_permutedShellSet h)
  refine ⟨D * B, mul_nonneg hD hB, ?_⟩
  filter_upwards [hpoint, self_mem_nhdsWithin] with a hap ha u v hu hv
  have ha' : 0 < a := ha
  obtain ⟨hou, hov⟩ := hard_cartesian c h hu hv
  let M : KernelRS 2 2 := fun k l => pairKernel A c true (a • k) (a • l)
  let T : KernelRS 2 2 := fun k l i j => treeEntry c (a • k) (a • l) i j / 2
  let E : KernelRS 2 2 := fun k l i j => M k l i j - T k l i j
  let μ := p.measure 2 2
  let U := symmetrize u
  let V := symmetrize v
  let S := a^4 * (1 + |Real.log a|)^ (2 : ℕ)
  let e (z : Shell 2 × Shell 2) : Shell 2 × Shell 2 := (a • z.1, a • z.2)
  have hscale : Measurable e :=
    ((measurable_const_smul a).comp measurable_fst).prodMk
      ((measurable_const_smul a).comp measurable_snd)
  have hm (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j) := by
    change Measurable ((fun z : Shell 2 × Shell 2 => pairKernel A c true z.1 z.2 i j) ∘ e)
    exact (measurable_pairKernel A c true i j).comp hscale
  have ht (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => T z.1 z.2 i j) := by
    change Measurable (fun z => ((fun k : Shell 2 × Shell 2 => treeEntry c k.1 k.2 i j) ∘ e) z / 2)
    exact ((measurable_treeEntry c i j).comp hscale).div_const 2
  have he (i j : Spins 2) : Measurable (fun z : Shell 2 × Shell 2 => E z.1 z.2 i j) :=
    (hm i j).sub (ht i j)
  have hb : ∀ k ∈ permutedShellSet P, ∀ l ∈ permutedShellSet Q, total k = total l →
      ∀ i j, ‖E k l i j‖ ≤ B * S := by
    intro k hk l hl htot i j
    have hh := hap k hk l hl (by rw [signedLegs_sum_eq, htot, sub_self]) i j
    simpa only [E, M, T, S, mul_assoc] using hh
  obtain ⟨heInt, heBound⟩ := hcontraction E (B*S) (by dsimp only [S]; positivity) he hb u v hu hv
  have hTpoint (z : Shell 2 × Shell 2) :
      contraction T U V z = (((a^2 : ℝ) : ℂ) / 2) * contraction (treeEntry c) U V z := by
    simp only [T, contraction, treeEntry_dilate c a ha', Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hTInt : Integrable (contraction T U V) μ :=
    (((hard_integrable (p.coarea 2 2 (by decide) (by decide)) c h hu hv).1).const_mul
      (((a^2 : ℝ) : ℂ) / 2)).congr (ae_of_all μ fun z => (hTpoint z).symm)
  have hDpoint (z : Shell 2 × Shell 2) : contraction E U V z =
      contraction M U V z - contraction T U V z := by
    simp only [E, contraction, mul_sub, sub_mul, Finset.sum_sub_distrib]
  have hMInt : Integrable (contraction M U V) μ :=
    (heInt.add hTInt).congr (ae_of_all _ fun z => by
      change contraction E U V z + contraction T U V z = contraction M U V z
      rw [hDpoint, sub_add_cancel])
  have hlift : lifted p (prescribedBlock A c true) 2 2 0 (p.trial a u) (p.trial a v) =
      ∫ z, contraction M U V z ∂μ := by
    change lifted p (prescribedBlock A c true) 2 2 0
      (p.inject 2 (rescalePacket a u)) (p.inject 2 (rescalePacket a v)) = _
    rw [lifted_no_spectators p _ (by decide) (by decide)
      (ordered_rescale c a ha' u hou) (ordered_rescale c a ha' v hov)]
    exact pairHard_contraction_rescale p (pairKernel A c true) a ha' u v
  have htree : (∫ z, contraction T U V z ∂μ) = (a^2 : ℝ) * bracketTree p u v := by
    rw [integral_congr_ae (ae_of_all _ hTpoint), integral_const_mul, bracketTree]
    have hnorm : Real.sqrt ((2 : ℕ).factorial * (2 : ℕ).factorial : ℝ) = 2 := by norm_num
    simp only [hnorm, Complex.ofReal_ofNat]
    ring
  rw [hlift, ← Complex.ofReal_pow, ← htree, ← integral_sub hMInt hTInt, integral_congr_ae (ae_of_all _ fun z => (hDpoint z).symm)]
  exact heBound.trans_eq (by dsimp only [S]; ring)

private theorem full_hard_graph_scale {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    (a * D) ^ 2 * (1 + |Real.log (a * D)|) ^ 6 ≤
      (D ^ 2 * (1 + |Real.log D|) ^ 6) * (a ^ 2 * (1 + |Real.log a|) ^ 6) := by
  have hlog : 1 + |Real.log (a * D)| ≤ (1 + |Real.log D|) * (1 + |Real.log a|) := by
    rw [Real.log_mul ha.ne' hD.ne']
    calc
      _ ≤ 1 + (|Real.log a| + |Real.log D|) := add_le_add_right (abs_add_le _ _) _
      _ ≤ _ := by nlinarith only [mul_nonneg (abs_nonneg (Real.log D)) (abs_nonneg (Real.log a))]
  calc
    _ ≤ (a * D) ^ 2 * ((1 + |Real.log D|) * (1 + |Real.log a|)) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog _) (sq_nonneg _)
    _ = _ := by simp only [mul_pow]; ac_rfl

private theorem full_stationary_hard_of_lifted_fixed {full : Bool} {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A full)
    (hsmall : ∃ d > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Ioc (0 : ℝ) d,
      ∀ N u v, boundedEnergy x D u → finiteCount x N u → Graph x.K.operator u v →
        ‖v‖ ≤ C * ((N : ℝ) + 1) * (D ^ 2 * (1 + |Real.log D|) ^ 6) * ‖u‖)
    {U V : Set (Shell 2)} (hUV : Hard U V) {B : ℝ}
    (hlead : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖lifted p (prescribedBlock A c full) 2 2 0 (p.trial a u) (p.trial a v) -
          a ^ 2 * bracketTree p u v‖ ≤
        B * a ^ 4 * (1 + |Real.log a|) ^ (12 : ℕ) *
          normSector (cartesian c u) * normSector (cartesian c v)) :
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖⟪p.trial a v, (collision x 1 - 1) (p.trial a u)⟫_ℂ / Complex.I -
          a ^ 2 * bracketTree p u v‖ ≤
        B * a ^ 4 * (1 + |Real.log a|) ^ (12 : ℝ) *
          normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨d, hd, C, hC, hgraph⟩ := hsmall
  have htotal : Continuous (fun q : Shell 2 => (total q).1) := by
    unfold total nullVec
    fun_prop
  obtain ⟨E, hE⟩ := hUV.1.bddAbove_image htotal.continuousOn
  obtain ⟨F, hF⟩ := hUV.2.1.bddAbove_image htotal.continuousOn
  let D := max 1 (max E F)
  have hD : 0 < D := one_pos.trans_le (le_max_left _ _)
  have hDU (k) (hk : k ∈ U) : (total k).1 ≤ D :=
    (hE (mem_image_of_mem _ hk)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hDV (k) (hk : k ∈ V) : (total k).1 ≤ D :=
    (hF (mem_image_of_mem _ hk)).trans ((le_max_right _ _).trans (le_max_right _ _))
  let J := (3 * C) * (D ^ 2 * (1 + |Real.log D|) ^ 6)
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨B + J ^ 2, ?_⟩
  filter_upwards [hlead, Ioc_mem_nhdsGT (div_pos hd hD)] with a haLead ha u v hu hv
  have ha₀ := ha.1
  have haD : a * D ∈ Ioc (0 : ℝ) d := ⟨mul_pos ha₀ hD, (le_div_iff₀ hD).mp ha.2⟩
  obtain ⟨hou, hov⟩ := hard_cartesian c hUV hu hv
  have hu' := supported_rescale hu ha₀
  have hv' := supported_rescale hv ha₀
  have hUV' := hard_dilate hUV ha₀
  obtain ⟨hou', hov'⟩ := hard_cartesian c hUV' hu' hv'
  obtain ⟨y, hy, hval⟩ := generator_hard g (by decide) (by decide) hUV' hu' hv'
  obtain ⟨z, hz, _⟩ := generator_hard g (by decide) (by decide) (hard_swap hUV') hv' hu'
  have hscale {T : Set (Shell 2)} (hT : ∀ k ∈ T, (total k).1 ≤ D) :
      ∀ k ∈ (fun l : Shell 2 => a • l) '' T, (total k).1 ≤ a * D := by
    rintro _ ⟨k, hk, rfl⟩
    rw [total_smul a ha₀.le]
    exact mul_le_mul_of_nonneg_left (hT k hk) ha₀.le
  let S := a^2 * (1 + |Real.log a|)^6
  have hS : 0 ≤ S := by unfold S; positivity
  have hpoint {f : Sector 2} {T : Set (Shell 2)} {w : x.H.E}
      (hf : supported ((fun l : Shell 2 => a • l) '' T) (rescalePacket a f))
      (ho : Ordered (cartesian c f)) (ho' : Ordered (cartesian c (rescalePacket a f)))
      (hT : ∀ k ∈ T, (total k).1 ≤ D) (hw : Graph x.K.operator (p.trial a f) w) :
      ‖w‖ ≤ J * S * normSector (cartesian c f) := by
    have hbound := hgraph _ haD 2 _ _ (inject_boundedEnergy p hf ho' _ (hscale hT))
      (inject_finiteCount p ho') hw
    have hn : ‖p.trial a f‖ ≤ normSector (cartesian c f) :=
      (inject_rescale p a ha₀ ho).le.trans (inject_norm_le_normSector p ho)
    calc
      _ ≤ C * ((2 : ℝ) + 1) * ((a*D)^2 * (1 + |Real.log (a*D)|)^6) *
          ‖p.trial a f‖ := by simpa only [Packets.trial, Nat.cast_ofNat] using hbound
      _ ≤ C * ((2 : ℝ) + 1) * ((D^2 * (1 + |Real.log D|)^6) * S) *
          normSector (cartesian c f) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (full_hard_graph_scale ha₀ hD)
          (by positivity)) hn (norm_nonneg _) (by positivity)
      _ = _ := by unfold J; ring
  have hrem := collision_remainder_le hy hz
  have hmate : ⟪p.trial a v, y⟫_ℂ =
      lifted p (prescribedBlock A c full) 2 2 0 (p.trial a u) (p.trial a v) :=
    hval.trans (lifted_no_spectators p _ (by decide) (by decide) hou' hov').symm
  change ‖(⟪p.trial a v, collision x 1 (p.trial a u) - p.trial a u⟫_ℂ) / Complex.I -
    a^2 * bracketTree p u v‖ ≤ _
  rw [inner_sub_right, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ ‖(⟪p.trial a v, collision x 1 (p.trial a u)⟫_ℂ -
        ⟪p.trial a v, p.trial a u⟫_ℂ) / Complex.I - ⟪p.trial a v, y⟫_ℂ‖ +
        ‖⟪p.trial a v, y⟫_ℂ - a^2 * bracketTree p u v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (J * S * normSector (cartesian c u)) * (J * S * normSector (cartesian c v)) +
        B * a ^ 4 * (1 + |Real.log a|) ^ (12 : ℕ) *
          normSector (cartesian c u) * normSector (cartesian c v) := by
      exact add_le_add (hrem.trans (mul_le_mul (hpoint hu' hou hou' hDU hy)
        (hpoint hv' hov hov' hDV hz) (norm_nonneg _) (by unfold normSector; positivity)))
        (hmate ▸ haLead u v hu hv)
    _ = _ := by unfold S; ring
/-- For the full signed realization, the undated valence-four error obeys
the required hard-support estimate in the original conserving measure. -/
theorem FullCollisionCoreBounds.hardError_quartic {p : Packets x} {A : CollisionData}
    (h : FullCollisionCoreBounds p A) (hreserve : OrdinaryBandReserve p A)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {f : Factors h.fullSignedRealization} {w : Field h.fullSignedRealization}
    {z : Residues h.fullSignedPackets f w} (m : Ends z)
    {U V : Set (Shell 2)} (hUV : Hard U V) :
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v))
        (h.fullSignedPackets.measure 2 2) ∧
      hardError m none none u v a none ≤ B * a ^ 4 * (1 + |Real.log a|) ^ (12 : ℝ) *
        normSector (cartesian c u) * normSector (cartesian c v) := by
  let q := h.fullSignedPackets
  obtain ⟨B, hB, hlift⟩ := full_pair_lifted_hard q A hcharge hUV
  have hlead : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖lifted q (prescribedBlock A c true) 2 2 0 (q.trial a u) (q.trial a v) -
          a ^ 2 * bracketTree q u v‖ ≤
        B * a ^ 4 * (1 + |Real.log a|) ^ (12 : ℕ) *
          normSector (cartesian c u) * normSector (cartesian c v) := by
    filter_upwards [hlift] with a ha u v hu hv
    refine (ha u v hu hv).trans ?_
    have hlog : 1 ≤ 1 + |Real.log a| := le_add_of_nonneg_right (abs_nonneg _)
    have hpow := pow_le_pow_right₀ hlog (show (2 : ℕ) ≤ 12 by decide)
    gcongr <;> exact Real.sqrt_nonneg _
  obtain ⟨C, hC⟩ := full_stationary_hard_of_lifted_fixed h.fullSignedRealization_generator
    (h.exists_small_graph_bound hreserve) hUV hlead
  refine ⟨C, ?_⟩
  filter_upwards [hC] with a ha u v hu hv
  exact ⟨(hard_integrable (q.coarea 2 2 le_rfl le_rfl) c hUV hu hv).1,
    (hardError_quartic_undated m none none u v a).le.trans (ha u v hu hv)⟩

end QG.Scalar.Scattering
