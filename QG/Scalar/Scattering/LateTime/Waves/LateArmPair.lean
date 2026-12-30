import QG.Scalar.Scattering.LateTime.Waves.LateArmDate
import QG.Scalar.Scattering.LateTime.Waves.LatePhasePrice
import QG.Scalar.Scattering.LateTime.Waves.LateEstimates

/-! Quantitative comparison of opposite ordered columns at independent
dates. Only a column containing a split sets the oscillatory scale. -/

noncomputable section
open Filter Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {M : Ends z} {r s : ℕ}

set_option maxHeartbeats 600000 in
theorem late_arm_pair {i j : Bool} (h : i = true ∨ j = true)
    (hi : LateArmControl M r (r+s) i) (hj : LateArmControl M s (r+s) j) :
    ∃ h : ℕ, ∀ H ≥ h, ∀ {P : Set (Shell r)} {Q : Set (Shell s)}, Hard P Q →
    ∀ {F : Set (Sector r)} {G : Set (Sector s)}, SmoothPackets c F P → SmoothPackets c G Q →
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t : Dates, a^(-((H*H : ℕ) : ℝ)) ≤ t.length →
      ∀ u ∈ F, ∀ v ∈ G, ∀ k l,
        ‖⟪lateArm M j l t.outgoing (rescalePacket a v),
           lateArm M i k t.incoming (rescalePacket a u)⟫_ℂ‖ ≤ C * a^(r+s) := by
  obtain ⟨N,hi₀,hI⟩ := hi
  obtain ⟨L,hj₀,hO⟩ := hj
  obtain ⟨B,hB,hprice⟩ := late_phase_price N L
  refine ⟨18+(r+s)+hi₀+hj₀,?_⟩
  intro H hH P Q hard F G hF hG
  obtain ⟨hP,hQ,δ,hδ,hp,hq,_⟩ := hard
  obtain ⟨C,hC,hU⟩ := hI H (by omega) hP hF hδ (fun q hq => (hp q hq).1)
  obtain ⟨D,hD,hV⟩ := hO H (by omega) hQ hG hδ (fun q hp => (hq q hp).1)
  let K := C+D
  have hK : 0 ≤ K := add_nonneg hC hD
  have hc : C ≤ K := le_add_of_nonneg_right hD
  have hd : D ≤ K := le_add_of_nonneg_left hC
  refine ⟨B+3*K^2,by positivity,?_⟩
  filter_upwards [hU,hV,Ioc_mem_nhdsGT one_pos] with a hu hv ha t ht u h₁ v h₂ k l
  have ht₁ : a^(-((H*H : ℕ) : ℝ)) ≤ |t.incoming| := by
    rw [abs_of_neg t.order.1]
    exact ht.trans (min_le_left _ _)
  have ht₂ : a^(-((H*H : ℕ) : ℝ)) ≤ |t.outgoing| := by
    rw [abs_of_pos t.order.2]
    exact ht.trans (min_le_right _ _)
  obtain ⟨σ,hσ,hσ'⟩ := late_arm_date (by omega : 0 < H) ha.1 ht₁
  obtain ⟨τ,hτ,hτ'⟩ := late_arm_date (by omega : 0 < H) ha.1 ht₂
  obtain ⟨hnu,y,he,hy⟩ := hu u h₁ k hσ hσ'
  obtain ⟨hnv,z,he',hz⟩ := hv v h₂ l hτ hτ'
  exact hprice (by omega) (by omega : r+s ≤ H) ha hK t.order.1.le t.order.2.le
    hσ hτ hσ' hτ' h (hnu.trans hc) (hnv.trans hd)
    (he.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg ha.1.le _)))
    (he'.trans (mul_le_mul_of_nonneg_right hd (pow_nonneg ha.1.le _))) hy hz

/-- The three cross terms exhaust the marked change. All powers
are chosen before the hard sets and the two smooth families. -/
theorem late_arm_change (h₁ : LateArmControl M r (r+s) false)
    (h₂ : LateArmControl M s (r+s) false) (h₃ : LateArmControl M r (r+s) true)
    (h₄ : LateArmControl M s (r+s) true) : ∃ H, LateMarkedChange M r s 0 H := by
  obtain ⟨b₁,hI⟩ := late_arm_pair (Or.inl rfl) h₃ h₂
  obtain ⟨b₂,hO⟩ := late_arm_pair (Or.inr rfl) h₁ h₄
  obtain ⟨b₃,hB⟩ := late_arm_pair (Or.inl rfl) h₃ h₄
  let H := b₁+b₂+b₃
  refine ⟨((H*H : ℕ) : ℝ),?_⟩
  intro P Q hard F G hF hG
  obtain ⟨U,hU,hU'⟩ := hI H (by unfold H; omega) hard hF hG
  obtain ⟨V,hV,hV'⟩ := hO H (by unfold H; omega) hard hF hG
  obtain ⟨D,hD,hD'⟩ := hB H (by unfold H; omega) hard hF hG
  refine ⟨U+V+D,by positivity,?_⟩
  filter_upwards [hU',hV',hD'] with a hu hv hd t ht u hfu v hgv i j
  let X := rescalePacket a u
  let Y := rescalePacket a v
  have he {n : ℕ} (k : EndKind n) (s : ℝ) (Z : Sector n) :
      datedEnergyColumn M k s Z =
        lateArm M false k s Z + lateArm M true k s Z := by
    simp only [lateArm,markedEnergyCorrection,Bool.false_eq_true,ite_false,ite_true]
    abel
  rw [tested_datedEnergyColumn,tested_datedEnergyColumn,he j,he i,
    inner_add_left,inner_add_right,inner_add_right,pow_zero,mul_one,add_mul,add_mul]
  have hi : ⟪lateArm M false j t.outgoing Y, lateArm M false i t.incoming X⟫_ℂ =
      ⟪datedEnergyColumn M none t.outgoing Y, datedEnergyColumn M none t.incoming X⟫_ℂ := rfl
  rw [hi,show ∀ a b c d : ℂ, a+b+(c+d)-a = b+c+d from fun _ _ _ _ => by ring]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hu t ht u hfu v hgv i j) (hv t ht u hfu v hgv i j)))
    (hd t ht u hfu v hgv i j))

end QG.Scalar.Scattering
