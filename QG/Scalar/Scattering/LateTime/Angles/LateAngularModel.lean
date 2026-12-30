import QG.Scalar.Scattering.LateTime.Angles.LateAngularPrices

/-! The two alternatives at fixed active energy. A retained piece has
a moving shape chart and a matched partition. The secant on the
discarded part need only be polynomial in the aperture. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxHeartbeats 140000

variable {c : Constants} {m l n : ℕ} {t E D L κ ε α δ e J B : ℝ}
    {π : SignedPhasePartition (2+m+n)} {K H : KernelRS (2+m) (2+l)}
    {F G : Shell n × Shell (2+l) → ℂ}

theorem LateAngularApprox.add_exact (h : LateAngularApprox c t E 0 D L F)
    (h' : LateAngularApprox c t E 0 D L G) : LateAngularApprox c t E 0 (2*D) (2*L) (F+G) := by
  obtain ⟨u,hu,v,hv,hg⟩ := h
  obtain ⟨u',hu',v',hv',hg'⟩ := h'
  have huv : u = v := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))
  have huv' : u' = v' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv' (norm_nonneg _)))
  subst v v'
  rw [two_mul,two_mul]
  exact ⟨u+u',(Lp.coeFn_add u u').trans (hu.add hu'),u+u',by rw [sub_self,norm_zero],
    (LateGroupSum.linear c l n).add hg hg'⟩

def LateAngularKeep (c : Constants) (K : KernelRS (2+m) (2+l))
    (π : SignedPhasePartition (2+m+n)) (κ ε α δ e J : ℝ) : Prop :=
  LateLabFloor κ K ∧ (∀ i j, Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j)) ∧
    ∃ σ : SignedPhasePartition (2+l+n), FieldMany σ ∧ ∃ β ∈ Icc (0:ℝ) α,
      ∃ U ≤ J, LateAngularChart c K π σ ε β δ e U

def LateAngularPoles (c : Constants) (n : ℕ) (K : KernelRS (2+m) (2+l)) (κ ε α δ e J : ℝ) : Prop :=
  ∀ π : SignedPhasePartition (2+m+n), FieldMany π →
    ∃ P Q : KernelRS (2+m) (2+l), LateAngularKeep (n:=n) c P π κ ε α δ e J ∧
      LateAngularKeep (n:=n) c Q π κ ε α δ e J ∧
      ∀ {D : ℝ} {U : Shell n × Shell (2+m) → ℂ},
        Measurable U → (∀ z, ‖U z‖ ≤ D) →
        (∀ z, U z ≠ 0 → ‖z.1‖ ≤ 1 ∧ LateLabRegion δ e (c.hbar • z.2)) →
        ∀ (i : Spins (2+m)) (j : Spins (2+l)), lateAngularRow c K i j U =
          lateAngularRow c P i j U + lateAngularRow c Q i j U

def LateAngularCorrection (c : Constants) (n : ℕ) (K H : KernelRS (2+m) (2+l))
    (δ ε : ℝ) : Prop :=
  ∀ {D : ℝ} {U : Shell n × Shell (2+m) → ℂ}, 0 ≤ D → Measurable U → (∀ z, ‖U z‖ ≤ D) →
    (∀ z, U z ≠ 0 → ‖z.1‖ ≤ 1 ∧ LateLabRegion δ 1 (c.hbar • z.2)) →
    ∀ (i : Spins (2+m)) (j : Spins (2+l)),
      (∫⁻ z, ENNReal.ofReal (‖lateAngularRow c K i j U z-lateAngularRow c H i j U z‖^2)
        ∂(volume : Measure (Shell n)).prod volume) ≤ ENNReal.ofReal ((D*ε)^2)

theorem LateAngularCorrection.refl : LateAngularCorrection c n K K δ ε := by
  intro D U _ _ _ _ i j
  simp

def LateAngularModel (c : Constants) (n : ℕ) (S : Set (KernelRS (2+m) (2+l))) : Prop :=
  ∃ κ ∈ Ioc (0:ℝ) 1, ∃ e ∈ Ioc (0:ℝ) 1, ∃ a b : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ α ∈ Ioc (0:ℝ) ε, ∀ K ∈ S,
      (∀ i j, Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j)) ∧
      ∃ H, LateAngularCorrection c n K H (ε^25) ε ∧ LateLabFloor κ H ∧
        (∀ i j, Measurable (fun z : Shell (2+m) × Shell (2+l) => H z.1 z.2 i j)) ∧
        (∃ J ≤ (ε^a)⁻¹, LateLabChart H (ε^25) e J) ∧
        (LateAngularBound H (ε^25) e (α^b)⁻¹ ∨
          LateAngularPoles c n H κ ε α (ε^25) e (ε^a)⁻¹)

set_option maxHeartbeats 700000 in
theorem late_angular_keep (c : Constants) (m l n : ℕ) :
    ∃ a : ℕ, ∃ C ≥ (1:ℝ),
    ∀ {δ ε E e D L α B J κ t : ℝ} {K : KernelRS (2+m) (2+l)}
      {π : SignedPhasePartition (2+m+n)} {f : Shell n × Shell (2+m) → ℂ},
      δ ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 → ε ≤ c.hbar → δ ≤ ε^3 →
      κ ∈ Ioc (0:ℝ) 1 → 2*δ ≤ κ*(ε^3)^8 → E < e → e ≤ 1 → E ≤ c.hbar →
      0 ≤ D → 0 ≤ L → C/δ^a ≤ B → J ≤ B →
      FieldMany π → LateGroupProfile c E D L f →
      (∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k)) →
      LateAngularKeep c K π κ ε α δ e J → ∀ i j,
        LateAngularApprox c t E 0 (4*D*B^5) (16*(D+L+|t| *α*D)*B^9)
          (lateAngularRow c K i j (lateGroupTerm c π t f)) := by
  obtain ⟨a,C,hC,h⟩ := late_angular_profile c m l n
  refine ⟨a,C,hC,?_⟩
  rintro δ ε E e D L α B J κ t K π f hδ hε hh hd hκ hd' he he' hE hD hL hB hJ
    hπ hf hr ⟨hfloor,hm,σ,hσ,β,hβ,U,hU,hchart⟩ i j
  have hB₀ := zero_le_one.trans ((late_one_le_price hδ hC).trans hB)
  obtain ⟨g,hg,hg'⟩ := h (t:=t) hδ hε hh hd hκ hd' he he' hE hD hL hβ.1 hB
    (hU.trans hJ) hπ hσ hf hr hfloor hchart i j (hm i j)
  rw [hg']
  refine (LateAngularApprox.single hσ (by positivity) (by positivity [hβ.1]) hg).mono le_rfl le_rfl ?_
  gcongr
  exact hβ.2

end QG.Scalar.Scattering
