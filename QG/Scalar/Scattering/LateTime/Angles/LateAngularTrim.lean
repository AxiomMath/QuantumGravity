import QG.Scalar.Scattering.LateTime.Groups.LateGroupTrim
import QG.Scalar.Scattering.LateTime.Angles.LateAngularCut
import QG.Scalar.Scattering.LateTime.Angles.LateAngularSplitPhase
import QG.Scalar.Scattering.Products.FieldBlockTransport

/-! Choose the trim before applying the bounded angular letter. It is
uniform in the band. A nontransporting partition has one fixed pair of
active slots with a lower bound on the tangent slope. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

set_option synthInstance.maxHeartbeats 140000
open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

variable {m n : ℕ}

def LateAngularSplit (π : SignedPhasePartition (2+m+n)) (ε : ℝ)
    (f : Shell n × Shell (2+m) → ℂ) : Prop :=
  ∃ (B C : Finset (Fin (2+m+n))) (a b : Fin (2+m)),
    (B,false) ∈ π ∧ (C,false) ∈ π ∧ B ≠ C ∧ a.castAdd n ∈ B ∧ b.castAdd n ∈ C ∧
    a ≠ b ∧ ∀ k, f k ≠ 0 →
      ε^4 ≤ lateAngularSlope B C (a.castAdd n) (b.castAdd n) (lateGroupLabel k)

def LateAngularTransport (c : Constants) (π : SignedPhasePartition (2+m+n)) (l : ℕ) : Prop :=
  ∃ σ : SignedPhasePartition (2+l+n), FieldMany σ ∧
    ∀ (p : Shell (2+m)) (q : Shell (2+l)) (w : Shell n), total p = total q →
      signedPhaseEnergy c π (Fin.append (c.hbar⁻¹ • p) w) =
        signedPhaseEnergy c σ (Fin.append (c.hbar⁻¹ • q) w)

set_option maxHeartbeats 650000 in
theorem late_angular_trim (c : Constants) (m l n : ℕ) :
    ∃ r : ℕ, ∀ᶠ η in 𝓝[>] (0:ℝ),
      ∀ {t E D L : ℝ} {u : LowerClockCartesianL2 m n} {π : SignedPhasePartition (2+m+n)}
        {f : Shell n × Shell (2+m) → ℂ},
      0 ≤ D → 0 ≤ L → FieldMany π → LateGroupProfile c E D L f →
      ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t f →
      ∃ (v : LowerClockCartesianL2 m n) (g : Shell n × Shell (2+m) → ℂ),
        ‖u-v‖ ≤ D*η ∧ LateGroupProfile c E D (L+D*(η^r)⁻¹) g ∧
        (∀ k, g k ≠ 0 → LateGroupRegular (η^8) (lateGroupLabel k)) ∧
        (LateAngularTransport (m:=m) (n:=n) c π l ∨ LateAngularSplit π (η^8) g) ∧
        ⇑v =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t g := by
  obtain ⟨r,htrim⟩ := late_group_trim c m n
  obtain ⟨s,hcut⟩ := late_angular_cut (2+m+n)
  refine ⟨r+s,?_⟩
  filter_upwards [htrim,hcut,Ioc_mem_nhdsGT one_pos] with η htrim' hcut' hη
    t E D L u π f hD hL hπ hf hu
  have hle {j : ℕ} (hj : j ≤ r+s) : L + D*(η^j)⁻¹ ≤ L + D*(η^(r+s))⁻¹ :=
    add_le_add_right (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hη.1 _)
      (pow_le_pow_of_le_one hη.1.le hη.2 hj)) hD) _
  obtain ⟨d,hb,hd,hsp⟩ := hπ
  rcases fieldBlockTransport c (a:=m) (b:=l) (n:=n) hb hd hsp with
    ⟨B,C,a,b,hB,hC,hBC,ha,hb',hcard⟩ | ⟨d',σ,hσ,hg,hg',he⟩
  · have hdisj := (fieldPairEnergy c hb hB hC hBC _ _ ha hb' 0).1
    have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (by rwa [h])
    obtain ⟨χ,hχ,hLip,hGood,hVol⟩ := hcut' B C _ _ hdisj ha hb' hcard
    obtain ⟨v,g,hv,hg,hs,he⟩ := hf.trim hD hL (inv_nonneg.mpr (pow_nonneg hη.1.le s))
      hη.1.le hu χ hχ hLip hVol
    refine ⟨v,g,hv,hg.mono le_rfl le_rfl (hle (by omega)),fun k hk => (hGood _ (hs k hk).2).1,
      Or.inr ⟨B,C,a,b,hB,hC,hBC,ha,hb',hab,?_⟩,he⟩
    intro k hk
    rw [← pow_mul]
    exact (hGood _ (hs k hk).2).2
  obtain ⟨v,g,hv,hprof,hr,heq⟩ := htrim' hD hL ⟨d,hb,hd,hsp⟩ hf hu
  exact ⟨v,g,hv,hprof.mono le_rfl le_rfl (hle (by omega)),fun k hk => (hr _ hk).1,
    Or.inl ⟨σ,⟨d',hσ,hg,hg'⟩,he⟩,heq⟩

end QG.Scalar.Scattering
