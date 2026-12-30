import QG.Scalar.Scattering.Radial.FockRadialAssembly
import QG.Scalar.Scattering.SoftLimits.Packets.HardGenerator
import QG.Scalar.Scattering.Collision.Angular.PacketNorm
import QG.Scalar.Scattering.Collision.Occupation.PairEnergyFixedBound
import QG.Scalar.Scattering.PhaseSpace.PairMeasurable
import QG.Scalar.Scattering.PairComparison.PairLiftIntegrability

/-! The hard two-body pairing and its stationary remainder. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

/-- Symmetrization contracts the ordered Cartesian sector norm. -/
theorem inject_norm_le_normSector (p : Packets x) {n : ℕ} {u : Sector n}
    (hu : Ordered (cartesian c u)) : ‖p.inject n u‖ ≤ normSector (cartesian c u) := by
  classical
  let f := cartesian c u
  let d : ℝ := n.factorial
  have hd : 0 < d := by unfold d; positivity
  let g (σ : Equiv.Perm (Fin n)) (k : Shell n) := ∑ i : Spins n, ‖f (k ∘ σ) (i ∘ σ)‖ ^ 2
  have hg (σ : Equiv.Perm (Fin n)) : Integrable (g σ) := by
    apply integrable_finsetSum
    intro i _
    have hi := (hu.1 (i ∘ σ)).comp_measurePreserving (Boson.shell_perm_preserving σ)
    exact hi.integrable_norm_pow (p := 2) (by decide)
  have hgint (σ : Equiv.Perm (Fin n)) :
      ∫ k, g σ k = ∫ k, ∑ i : Spins n, ‖f k i‖ ^ 2 := by
    have he (k : Shell n) : g σ k = ∑ i : Spins n, ‖f (k ∘ σ) i‖ ^ 2 := by
      let e : Spins n ≃ Spins n := Equiv.arrowCongr σ.symm (Equiv.refl _)
      exact Equiv.sum_comp e (fun i => ‖f (k ∘ σ) i‖ ^ 2)
    simp_rw [he]
    have hσ : MeasurePreserving (shellPermHomeomorph σ) volume volume := by
      have hfun : (shellPermHomeomorph σ : Shell n → Shell n) = fun k => k ∘ σ :=
        funext (shellPermHomeomorph_apply σ)
      rw [hfun]
      exact Boson.shell_perm_preserving σ
    simpa only [shellPermHomeomorph_apply] using
      hσ.integral_comp (shellPermHomeomorph σ).measurableEmbedding
        (fun k => ∑ i : Spins n, ‖f k i‖ ^ 2)
  have hpoint (k : Shell n) :
      (∑ i : Spins n, ‖symmetrize f k i‖ ^ 2) ≤ (∑ σ, g σ k) / d := by
    have hentry (i : Spins n) :
        ‖symmetrize f k i‖ ^ 2 ≤ (∑ σ : Equiv.Perm (Fin n), ‖f (k ∘ σ) (i ∘ σ)‖ ^ 2) / d := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Equiv.Perm (Fin n) => (1 : ℝ)) (fun σ => ‖f (k ∘ σ) (i ∘ σ)‖)
      have h' : (∑ σ : Equiv.Perm (Fin n), ‖f (k ∘ σ) (i ∘ σ)‖) ^ 2 ≤
          d * ∑ σ : Equiv.Perm (Fin n), ‖f (k ∘ σ) (i ∘ σ)‖ ^ 2 := by
        simpa [d, Fintype.card_perm] using h
      simp only [symmetrize, norm_div, Complex.norm_natCast]
      change (‖∑ σ : Equiv.Perm (Fin n), f (k ∘ σ) (i ∘ σ)‖ / d) ^ 2 ≤ _
      rw [div_pow]
      apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
      have he : (∑ σ : Equiv.Perm (Fin n), ‖f (k ∘ σ) (i ∘ σ)‖ ^ 2) / d * d ^ 2 =
          d * ∑ σ : Equiv.Perm (Fin n), ‖f (k ∘ σ) (i ∘ σ)‖ ^ 2 := by
        field_simp
      rw [he]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans h'
    calc
      _ ≤ ∑ i : Spins n, (∑ σ : Equiv.Perm (Fin n), ‖f (k ∘ σ) (i ∘ σ)‖ ^ 2) / d :=
        Finset.sum_le_sum fun i _ => hentry i
      _ = _ := by simp only [← Finset.sum_div, g]; rw [Finset.sum_comm]
  have hfs : Integrable (fun k => ∑ i : Spins n, ‖symmetrize f k i‖ ^ 2) :=
    integrable_finsetSum _ fun i _ => ((ordered_symmetrize hu).1 i).integrable_norm_pow (p := 2) (by decide)
  have hs := integral_mono hfs ((integrable_finsetSum _ fun σ _ => hg σ).div_const d) hpoint
  rw [integral_div, integral_finsetSum _ (fun σ _ => hg σ)] at hs
  simp only [hgint, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hs
  have hs' : (∫ k, ∑ i : Spins n, ‖symmetrize f k i‖ ^ 2) ≤
      ∫ k, ∑ i : Spins n, ‖f k i‖ ^ 2 := by
    convert hs using 1
    change (∫ k, ∑ i : Spins n, ‖f k i‖ ^ 2) = d * (∫ k, ∑ i : Spins n, ‖f k i‖ ^ 2) / d
    field_simp
  have hnorm : ‖p.inject n u‖ ^ 2 = ∫ k, ∑ i : Spins n, ‖symmetrize f k i‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inject_inner p hu hu]
    exact sectorInner_diag_re (symmetrize f)
  calc
    ‖p.inject n u‖ = Real.sqrt (‖p.inject n u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ normSector (cartesian c u) := by
      rw [hnorm, normSector, sectorInner_diag_re]
      exact Real.sqrt_le_sqrt hs'

private theorem pair_hard_graph_scale {a D : ℝ} (ha : 0 < a) (hD : 0 < D) :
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

theorem pair_stationary_hard_of_lifted_fixed {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A false)
    (hsmall : ∃ d > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Ioc (0 : ℝ) d,
      ∀ N u v, boundedEnergy x D u → finiteCount x N u → Graph x.K.operator u v →
        ‖v‖ ≤ C * ((N : ℝ) + 1) * (D ^ 2 * (1 + |Real.log D|) ^ 6) * ‖u‖)
    {U V : Set (Shell 2)} (hUV : Hard U V) {B : ℝ}
    (hlead : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖lifted p (prescribedBlock A c false) 2 2 0 (p.trial a u) (p.trial a v) -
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
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pair_hard_graph_scale ha₀ hD)
          (by positivity)) hn (norm_nonneg _) (by positivity)
      _ = _ := by unfold J; ring
  have hrem := collision_remainder_le hy hz
  have hmate : ⟪p.trial a v, y⟫_ℂ =
      lifted p (prescribedBlock A c false) 2 2 0 (p.trial a u) (p.trial a v) :=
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
theorem pair_stationary_hard_of_lifted {p : Packets x} {A : CollisionData}
    (g : GeneratorLaw p A false)
    (hsmall : ∃ d > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Ioc (0 : ℝ) d,
      ∀ N u v, boundedEnergy x D u → finiteCount x N u → Graph x.K.operator u v →
        ‖v‖ ≤ C * ((N : ℝ) + 1) * (D ^ 2 * (1 + |Real.log D|) ^ 6) * ‖u‖)
    {U V : Set (Shell 2)} (hUV : Hard U V) {B : ℝ}
    (hlead : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖lifted p (prescribedBlock A c false) 2 2 0 (p.trial a u) (p.trial a v) -
          a ^ 2 * bracketTree p u v‖ ≤
        B * a ^ 4 * (1 + |Real.log a|) ^ (12 : ℕ) *
          normSector (cartesian c u) * normSector (cartesian c v)) :
    ∃ B b : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖⟪p.trial a v, (collision x 1 - 1) (p.trial a u)⟫_ℂ / Complex.I -
          a ^ 2 * bracketTree p u v‖ ≤
        B * a ^ 4 * (1 + |Real.log a|) ^ b *
          normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨C, hC⟩ := pair_stationary_hard_of_lifted_fixed g hsmall hUV hlead
  exact ⟨C, 12, hC⟩


end QG.Scalar.Scattering
