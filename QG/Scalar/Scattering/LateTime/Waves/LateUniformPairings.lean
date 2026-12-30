import QG.Scalar.Scattering.LateTime.Waves.LateEstimates

/-! Uniformize the late packet bounds before taking their energy pairings. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
  {w : Field x} {z : Residues p f w}

private theorem late_uniform_exponents (E : ℕ → ℕ → ℕ → ℝ → Prop) (d : ℕ)
    (h : ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d → ∃ b H, E r s b H) :
    ∃ b : ℕ, ∃ P > (0 : ℝ), ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d →
      ∃ k ≤ b, ∃ H ≤ P, E r s k H := by
  classical
  have he (i : Fin (d+1)) : ∃ b H, (2 ≤ (i : ℕ) ∧ 2 ≤ d-(i : ℕ)) →
      E i (d-(i : ℕ)) b H := by
    by_cases hi : 2 ≤ (i : ℕ) ∧ 2 ≤ d-(i : ℕ)
    · obtain ⟨b, H, hh⟩ := h i (d-(i : ℕ)) hi.1 hi.2 (by omega)
      exact ⟨b, H, fun _ => hh⟩
    · exact ⟨0, 0, fun hh => (hi hh).elim⟩
  choose b H hE using he
  let S : Finset (Fin (d+1)) := Finset.univ
  let P := S.sup' Finset.univ_nonempty H
  refine ⟨S.sup b, max 1 P, one_pos.trans_le (le_max_left _ _), ?_⟩
  intro r s hr hs hrs
  let i : Fin (d+1) := ⟨r, by omega⟩
  have hi : i ∈ S := Finset.mem_univ _
  refine ⟨b i, Finset.le_sup hi, H i, (Finset.le_sup' H hi).trans (le_max_right _ _), ?_⟩
  have heq : d-r = s := by omega
  simpa only [i, heq] using hE i (by exact ⟨hr, heq ▸ hs⟩)

private theorem late_uniform_wait {a H P : ℝ} (ha : a ∈ Ioo 0 1) (h : H ≤ P) :
    a^(-H) ≤ a^(-P) :=
  Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2.le (neg_le_neg h)

/-- The identity estimate uses a single pair of exponents across all splits of the degree. -/
theorem late_uniform_identity (M : Ends z) (d : ℕ)
    (h₀ : ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d → ∃ b : ℕ, ∃ H : ℝ, LateIdentity M r s b H) :
    ∃ b : ℕ, ∃ P > (0 : ℝ), ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d → LateIdentity M r s b P := by
  obtain ⟨b, P, hP, h⟩ := late_uniform_exponents (LateIdentity M) d h₀
  refine ⟨b, P, hP, ?_⟩
  intro r s hr hs hrs U V hUV F G hF hG
  obtain ⟨k, hk, H, hH, hI⟩ := h r s hr hs hrs
  obtain ⟨C, hC, hI'⟩ := hI hUV hF hG
  refine ⟨C, hC, ?_⟩
  filter_upwards [hI', Ioo_mem_nhdsGT one_pos] with a hI' ha t ht u hu v hv
  exact (hI' t ((late_uniform_wait ha hH).trans ht) u hu v hv).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hk)
      (mul_nonneg hC (pow_nonneg ha.1.le _)))

/-- One pair of exponents and one family-dependent coefficient control the four dated energy pairings. -/
theorem late_uniform_pairings (M : Ends z) (d : ℕ)
    (h₀ : ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d → ∃ b : ℕ, ∃ H : ℝ, LateIdentity M r s b H)
    (h₁ : ∀ r s, 2 ≤ r → 2 ≤ s → r+s = d → ∃ b : ℕ, ∃ H : ℝ, LateMarkedChange M r s b H) :
    ∃ b P : ℝ, 0 < P ∧ UniformDatedEnergyPairings M d b P := by
  obtain ⟨b₀, P₀, hP₀, hI⟩ := late_uniform_identity M d h₀
  obtain ⟨b₁, P₁, _, hM⟩ := late_uniform_exponents (LateMarkedChange M) d h₁
  let b := max b₀ b₁
  let P := max P₀ P₁
  refine ⟨(b : ℝ), P, hP₀.trans_le (le_max_left _ _), ?_⟩
  intro r s hr hs hrs U V hUV F G hF hG
  obtain ⟨C₀, hC₀, hId⟩ := hI r s hr hs hrs hUV hF hG
  obtain ⟨k, hk, H, hH, hMarked⟩ := hM r s hr hs hrs
  obtain ⟨C₁, hC₁, hMd⟩ := hMarked hUV hF hG
  let B := max C₀ (3*C₁)
  refine ⟨B, hC₀.trans (le_max_left _ _), ?_⟩
  filter_upwards [hId, hMd, Ioo_mem_nhdsGT one_pos] with a hd hm ha t ht u hu v hv i j
  let R := a^d * (1+|Real.log a|)^b
  have hR : 0 ≤ R := by dsimp only [R]; positivity [ha.1]
  have hprice (C : ℝ) (hC : 0 ≤ C) (k' : ℕ) (hk' : k' ≤ b) :
      C * a^(r+s) * (1+|Real.log a|)^k' ≤ C * R := by
    dsimp only [R]
    rw [hrs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hk')
      (mul_nonneg hC (pow_nonneg ha.1.le _))
  let u' := rescalePacket a u
  let v' := rescalePacket a v
  let incoming := datedEnergyColumn M none t.incoming u'
  let outgoing := datedEnergyColumn M none t.outgoing v'
  let δin := markedEnergyCorrection M i t.incoming u'
  let δout := markedEnergyCorrection M j t.outgoing v'
  let D (i' : EndKind r) (j' : EndKind s) :=
    tested M i' j' u' v' (some t) - tested M none none u' v' (some t)
  have hzero :
      ‖⟪outgoing, incoming⟫_ℂ - tested M none none u' v' none‖ ≤ C₀ * R := by
    rw [← tested_datedEnergyColumn M none none u' v' t]
    exact (hd t ((late_uniform_wait ha (le_max_left _ _)).trans ht) u hu v hv).trans
      (hprice C₀ hC₀ b₀ (le_max_left _ _))
  have hmark (i' : EndKind r) (j' : EndKind s) : ‖D i' j'‖ ≤ C₁ * R :=
    (hm t ((late_uniform_wait ha (hH.trans (le_max_right _ _))).trans ht) u hu v hv i' j').trans
      (hprice C₁ hC₁ k (hk.trans (le_max_right _ _)))
  have hin : ⟪outgoing, δin⟫_ℂ = D i none := by
    simp only [outgoing, δin, D, markedEnergyCorrection, inner_sub_right, tested_datedEnergyColumn]
  have hout : ⟪δout, incoming⟫_ℂ = D none j := by
    simp only [incoming, δout, D, markedEnergyCorrection, inner_sub_left, tested_datedEnergyColumn]
  have hboth : ⟪δout, δin⟫_ℂ = D i j - D i none - D none j := by
    simp only [δout, δin, D, markedEnergyCorrection, inner_sub_left, inner_sub_right,
      tested_datedEnergyColumn]
    abel
  have hB : B * a^d * (1+|Real.log a|)^(b : ℝ) = B * R := by
    dsimp only [R]
    rw [Real.rpow_natCast, mul_assoc]
  change ‖⟪outgoing, incoming⟫_ℂ - tested M none none u' v' none‖ ≤ _ ∧
    ‖⟪outgoing, δin⟫_ℂ‖ ≤ _ ∧ ‖⟪δout, incoming⟫_ℂ‖ ≤ _ ∧ ‖⟪δout, δin⟫_ℂ‖ ≤ _
  rw [hB, hin, hout, hboth]
  have h₃ : 3*C₁ ≤ B := le_max_right _ _
  have h₁B : C₁ ≤ B := (by linarith : C₁ ≤ 3*C₁).trans h₃
  refine ⟨hzero.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR),
    (hmark i none).trans (mul_le_mul_of_nonneg_right h₁B hR),
    (hmark none j).trans (mul_le_mul_of_nonneg_right h₁B hR), ?_⟩
  calc
    _ ≤ (C₁ * R + C₁ * R) + C₁ * R :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (hmark i j) (hmark i none))) (hmark none j))
    _ = (3*C₁) * R := by ring
    _ ≤ B * R := mul_le_mul_of_nonneg_right h₃ hR

end QG.Scalar.Scattering
