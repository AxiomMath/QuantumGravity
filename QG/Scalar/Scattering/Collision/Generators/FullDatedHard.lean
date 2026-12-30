import QG.Scalar.Scattering.Collision.Generators.FullDatedEnds
import QG.Scalar.Scattering.Collision.Generators.FullHardUndated
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! Reduction of the quantitative physical-date theorem to radial estimates
of the actual free-back columns on the hard smooth families. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}
variable {z : Residues p f w}

private theorem smoothPackets_cartesian_norm_le {n : ℕ} {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ) (hlegs : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖)
    (hF : SmoothPackets c F P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ F, normSector (cartesian c u) ≤ C := by
  classical
  obtain ⟨B, hB⟩ := hF.2 0
  let P' := (fun k : Shell n => c.hbar • k) ⁻¹' P
  have hP' : IsCompact P' := by
    let e : Shell n ≃ₜ Shell n := Homeomorph.smulOfNeZero c.hbar c.quantum.ne'
    change IsCompact (e ⁻¹' P)
    rw [← e.image_symm]
    exact hP.image e.symm.continuous
  let J : ℝ := Real.sqrt ((2 * Real.pi)^3 * 2 * δ / c.hbar^3)
  have hJ : 0 < J := Real.sqrt_pos.2 (by positivity [Real.pi_pos, c.quantum])
  have hjac (k : Shell n) (hk : k ∈ P') : J^n ≤ jac c (c.hbar • k) := by
    calc
      J^n = ∏ _j : Fin n, J := by simp
      _ ≤ _ := by
        unfold jac
        refine Finset.prod_le_prod₀ (fun _ _ => hJ.le) fun j _ => ?_
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hlegs _ hk j)
          (by positivity [Real.pi_pos])) (by positivity [c.quantum])
  let K := max B 0 * (J^n)⁻¹
  let R := (Fintype.card (Spins n) : ℝ) * K ^ 2
  refine ⟨Real.sqrt (R * volume.real P'), Real.sqrt_nonneg _, fun u hu => ?_⟩
  have hb (k : Shell n) (i : Spins n) : ‖u k i‖ ≤ max B 0 :=
    (by simpa using hB u hu i k : ‖u k i‖ ≤ B).trans (le_max_left _ _)
  have hpoint (k : Shell n) (hk : k ∈ P') (i : Spins n) : ‖cartesian c u k i‖ ≤ K := by
    have hle := hjac k hk
    have hp := (pow_pos hJ n).trans_le hle
    rw [cartesian, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le, div_eq_mul_inv]
    exact mul_le_mul (hb _ _) (inv_anti₀ (pow_pos hJ n) hle)
      (inv_nonneg.mpr hp.le) (le_max_right _ _)
  let h := fun k : Shell n => ∑ i : Spins n, ‖cartesian c u k i‖ ^ 2
  have hi : Integrable h := integrable_finsetSum _ fun i _ =>
    ((hF.1 u hu).2.1.1 i).integrable_norm_pow (by decide)
  have hbound : ∀ᵐ k ∂(volume : Measure (Shell n)), h k ≤ P'.indicator (fun _ => R) k := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
      c.quantum.ne').ae (hF.1 u hu).1.2] with k hk
    by_cases hmem : k ∈ P'
    · rw [indicator_of_mem hmem]
      calc
        h k ≤ ∑ _i : Spins n, K ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hpoint k hmem i) _
        _ = R := by simp [R]
    · rw [indicator_of_notMem hmem]
      simp [h, cartesian, hk hmem]
  have hmeasure : volume P' < ⊤ := hP'.measure_lt_top
  have hI : Integrable (P'.indicator (fun _ => R)) :=
    (integrableOn_const hmeasure.ne).integrable_indicator hP'.measurableSet
  rw [normSector, sectorInner_diag_re]
  apply Real.sqrt_le_sqrt
  exact (integral_mono_ae hi hI hbound).trans_eq (by
    rw [integral_indicator hP'.measurableSet, setIntegral_const, smul_eq_mul, mul_comm])

/-- The precise remaining radial pairings. The power of the waiting time and
logarithm exponent are chosen before the arity split, supports and families.
The marked corrections are taken at their own dates in the physical energy
representation. All four bounds hold uniformly at independently late ends. -/
def UniformDatedEnergyPairings (m : Ends z) (d : ℕ) (b P : ℝ) : Prop :=
  ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d → ∀ U : Set (Shell r), ∀ V : Set (Shell s), Hard U V →
    ∀ F G, SmoothPackets c F U → SmoothPackets c G V →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t : Dates, a^(-P) ≤ t.length →
      ∀ u ∈ F, ∀ v ∈ G, ∀ i j,
      let C₀ := B * a^d * (1+|Real.log a|)^b
      let incoming := datedEnergyColumn m none t.incoming (rescalePacket a u)
      let outgoing := datedEnergyColumn m none t.outgoing (rescalePacket a v)
      let incomingCorrection := markedEnergyCorrection m i t.incoming (rescalePacket a u)
      let outgoingCorrection := markedEnergyCorrection m j t.outgoing (rescalePacket a v)
      ‖⟪outgoing, incoming⟫_ℂ - tested m none none (rescalePacket a u) (rescalePacket a v) none‖ ≤ C₀ ∧
      ‖⟪outgoing, incomingCorrection⟫_ℂ‖ ≤ C₀ ∧ ‖⟪outgoingCorrection, incoming⟫_ℂ‖ ≤ C₀ ∧
      ‖⟪outgoingCorrection, incomingCorrection⟫_ℂ‖ ≤ C₀

namespace FullCollisionCoreBounds

/-- The checked undated result and the four quantified radial input
pairings imply the full hard estimate with the original quantifiers. -/
theorem hardEstimates_of_datedEnergyPairings {A : CollisionData} (h : FullCollisionCoreBounds p A)
    (hreserve : OrdinaryBandReserve p A)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {f : Factors h.fullSignedRealization} {w : Field h.fullSignedRealization}
    {z : Residues h.fullSignedPackets f w} (m : Ends z)
    (hdates : ∀ d ≥ 4, ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings m d b P) : HardEstimates m := by
  intro d hd
  obtain ⟨b₀, hs⟩ := h.hardError_undated_full hreserve hcharge m d hd
  obtain ⟨b₁, P, hP, ht⟩ := hdates d hd
  refine ⟨max b₀ b₁, P, hP, ?_⟩
  intro r s hr hs' hrs U V hUV
  obtain ⟨C, hC⟩ := hs r s hr hs' hrs U V hUV
  have hlog (a : ℝ) : 1 ≤ 1 + |Real.log a| := le_add_of_nonneg_right (abs_nonneg _)
  have hwide (a : ℝ) (b : ℝ) (hb : b ≤ max b₀ b₁) :
      (1+|Real.log a|)^b ≤ (1+|Real.log a|)^(max b₀ b₁) :=
    Real.rpow_le_rpow_of_exponent_le (hlog a) hb
  let C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hstationary : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v))
        (h.fullSignedPackets.measure r s) ∧
      hardError m none none u v a none ≤ C' * a^d * (1+|Real.log a|)^(max b₀ b₁) *
        normSector (cartesian c u) * normSector (cartesian c v) := by
    filter_upwards [hC, self_mem_nhdsWithin] with a ha ha' u v hu hv
    have ha₀ : 0 < a := ha'
    obtain ⟨hi, he⟩ := ha u v hu hv
    refine ⟨hi, he.trans ?_⟩
    have hn {n} (u : Sector n) : 0 ≤ normSector (cartesian c u) := Real.sqrt_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ha₀.le _))
        (hwide a b₀ (le_max_left _ _)) (by positivity) (by positivity)) (hn u)) (hn v)
  refine ⟨⟨C', hstationary⟩, ?_⟩
  intro F G hF hG
  have hUV' := hUV
  obtain ⟨hU, hV, δ, hδ, hlegsU, hlegsV, _⟩ := hUV'
  obtain ⟨K, hK, hKu⟩ := smoothPackets_cartesian_norm_le hU hδ (fun k hk => (hlegsU k hk).1) hF
  obtain ⟨L, hL, hLv⟩ := smoothPackets_cartesian_norm_le hV hδ (fun k hk => (hlegsV k hk).1) hG
  obtain ⟨B, hB, hpair⟩ := ht r s hr hs' hrs U V hUV F G hF hG
  refine ⟨C' * K * L + 4 * B, ?_⟩
  filter_upwards [hpair, hstationary, self_mem_nhdsWithin] with a hp hst ha t hlate u hu v hv i j
  have ha₀ : 0 < a := ha
  let R := a^d * (1+|Real.log a|)^(max b₀ b₁)
  have hR : 0 ≤ R := by positivity
  have he : hardError m none none u v a none ≤ C' * K * L * R := by
    calc
      _ ≤ C' * a^d * (1+|Real.log a|)^(max b₀ b₁) *
          normSector (cartesian c u) * normSector (cartesian c v) :=
        (hst u v (hF.1 u hu).1 (hG.1 v hv).1).2
      _ = C' * R * (normSector (cartesian c u) * normSector (cartesian c v)) := by unfold R; ring
      _ ≤ C' * R * (K * L) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hKu u hu) (hLv v hv) (Real.sqrt_nonneg _) hK) (by positivity)
      _ = C' * K * L * R := by ring
  let T := B * a^d * (1+|Real.log a|)^b₁
  have hT : T ≤ B * R := by
    unfold T R
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hwide a b₁ (le_max_right _ _)) (by positivity)
  obtain ⟨hidentity, hin, hout, hboth⟩ := hp t hlate u hu v hv i j
  have hdated := hardError_dated_le_of_energy_pairings m i j u v a t hidentity hin hout hboth
  calc
    _ ≤ C' * K * L * R + (B * R + B * R + B * R + B * R) :=
      hdated.trans (add_le_add he (add_le_add (add_le_add (add_le_add hT hT) hT) hT))
    _ = _ := by unfold R; ring

end FullCollisionCoreBounds
end QG.Scalar.Scattering
