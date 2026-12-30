import QG.Scalar.Scattering.RegisteredHard
import QG.Scalar.Scattering.Probability
import QG.Scalar.Scattering.SoftLimits.Packets.LocalHard
import QG.Scalar.Scattering.Trees.Vertices.Bracket

/-! Uniform undated hard estimates at the installed signed generator. -/

noncomputable section

open Filter Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering.FullCollisionCoreBounds
open ScalarModel
open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  (h : FullCollisionCoreBounds p A) {f : Factors x} {w : Field x} {z : Residues p f w}
  (g : GeneratorLaw p A true) (hreserve : OrdinaryBandReserve p A)
  (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
    |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
  (e : Ends z)

include h g hreserve hcharge in
/-- On each hard support and Cartesian norm ball, the undated remainder is
uniformly little-o of the leading tree order. -/
theorem uniform_stationary_hard {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {U : Set (Shell r)} {V : Set (Shell s)} (hUV : Hard U V) :
    ∀ C ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      normSector (cartesian c u) ≤ C → normSector (cartesian c v) ≤ C →
      ∀ i j, hardError e i j u v a none < ε * a^(r+s-2) := by
  obtain ⟨b, hb⟩ := h.hardError_undated_installed g hreserve hcharge e (r+s) (by omega)
  obtain ⟨B, hbound⟩ := hb r s hr hs rfl U V hUV
  intro C ε hε
  let q := max b 0
  let K := max B 0 * C^2 * (2 : ℝ)^q
  have hlim : Tendsto (fun a : ℝ => K * (a^2 * |Real.log a|^q)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (power_mul_log_limit q).const_mul K
  filter_upwards [hbound, Ioc_mem_nhdsGT (Real.exp_pos (-1)), hlim.eventually (gt_mem_nhds hε)]
    with a ha hnear hsmall u v hu hv hCu hCv i j
  have ha₀ : 0 < a := hnear.1
  have hlog : 1 ≤ |Real.log a| := by
    have hle := Real.log_le_log ha₀ hnear.2
    rw [Real.log_exp] at hle
    linarith [neg_le_abs (Real.log a)]
  have hgrowth : (1+|Real.log a|)^b ≤ (2 : ℝ)^q * |Real.log a|^q := by
    calc
      _ ≤ (1+|Real.log a|)^q :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      _ ≤ (2 * |Real.log a|)^q :=
        Real.rpow_le_rpow (by positivity) (by linarith) (le_max_right _ _)
      _ = _ := Real.mul_rpow (by norm_num) (abs_nonneg _)
  let L := normSector (cartesian c u)
  let R := normSector (cartesian c v)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hnorm : L * R ≤ C^2 := by
    rw [pow_two]
    exact mul_le_mul hCu hCv hR (hL.trans hCu)
  have hcoef : B * a^(r+s) * (1+|Real.log a|)^b ≤
      max B 0 * a^(r+s) * ((2 : ℝ)^q * |Real.log a|^q) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left B 0) (pow_nonneg ha₀.le _))
      hgrowth (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hpow : a^(r+s) = a^2 * a^(r+s-2) := by
    rw [← pow_add]
    congr 1
    omega
  change hardError e none none u v a none < _
  calc
    _ ≤ B * a^(r+s) * (1+|Real.log a|)^b * L * R := (ha u v hu hv).2
    _ = (B * a^(r+s) * (1+|Real.log a|)^b) * (L * R) := by ring
    _ ≤ (max B 0 * a^(r+s) * ((2 : ℝ)^q * |Real.log a|^q)) * C^2 :=
      mul_le_mul hcoef hnorm (mul_nonneg hL hR) (by positivity)
    _ = (K * (a^2 * |Real.log a|^q)) * a^(r+s-2) := by rw [hpow]; unfold K; ring
    _ < ε * a^(r+s-2) := mul_lt_mul_of_pos_right hsmall (pow_pos ha₀ _)

include h g hreserve hcharge in
/-- The undated hard term in the soft-column estimate is uniform over the
entire unit output ball. -/
theorem soft_hard_undated {U V : Set (Shell 2)} (hUV : Hard U V)
    {F : Set (Sector 2)} (hF : SmoothPackets c F U)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u ∈ F, ∀ y, supported V y →
      normSector (cartesian c y) ≤ 1 → ∀ i j, hardError e i j u y (a n) none < ε * a n ^ 2 := by
  obtain ⟨δ, hδ, hlegs, _, _⟩ := hUV.2.2
  obtain ⟨C, _, hC⟩ := smoothPackets_cartesian_norm_le hUV.1 hδ (fun k hk => (hlegs k hk).1) hF
  intro ε hε
  have he := h.uniform_stationary_hard g hreserve hcharge e le_rfl le_rfl hUV (max C 1) ε hε
  filter_upwards [ha.eventually he] with n hn u hu y hy hyNorm i j
  exact hn u y (hF.1 u hu).1 hy ((hC u hu).trans (le_max_left _ _))
    (hyNorm.trans (le_max_right _ _)) i j

include h g hreserve hcharge in
/-- Both undated five-leg readings have the exchanged tree bracket for any
smooth packets on the given hard supports. -/
theorem five_hard_undated {U : Set (Shell 2)} {V : Set (Shell 3)} (hUV : Hard U V)
    {F : Set (Sector 2)} {G : Set (Sector 3)} (hF : SmoothPackets c F U) (hG : SmoothPackets c G V)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v ∈ G, ∀ i j,
      hardError e i j u v (a n) none < ε * a n ^ 3 ∧
      hardError e j i v u (a n) none < ε * a n ^ 3 ∧
      bracketTree p v u = conj (bracketTree p u v) := by
  obtain ⟨δ, hδ, hlegsU, hlegsV, _⟩ := hUV.2.2
  obtain ⟨C, _, hC⟩ := smoothPackets_cartesian_norm_le hUV.1 hδ (fun k hk => (hlegsU k hk).1) hF
  obtain ⟨D, _, hD⟩ := smoothPackets_cartesian_norm_le hUV.2.1 hδ (fun k hk => (hlegsV k hk).1) hG
  intro ε hε
  have hforward := h.uniform_stationary_hard g hreserve hcharge e le_rfl (by decide) hUV (max C D) ε hε
  have hreverse := h.uniform_stationary_hard g hreserve hcharge e (by decide) le_rfl (hard_swap hUV)
    (max C D) ε hε
  filter_upwards [ha.eventually hforward, ha.eventually hreverse] with n hn hn' u hu v hv i j
  have hu' := (hF.1 u hu).1
  have hv' := (hG.1 v hv).1
  have hCu := (hC u hu).trans (le_max_left C D)
  have hCv := (hD v hv).trans (le_max_right C D)
  exact ⟨hn u v hu' hv' hCu hCv i j, hn' v u hv' hu' hCv hCu j i,
    bracketTree_adjoint p le_rfl (by decide) u v⟩

end QG.Scalar.Scattering.FullCollisionCoreBounds
