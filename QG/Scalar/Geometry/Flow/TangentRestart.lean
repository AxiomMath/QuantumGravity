import QG.Scalar.Geometry.Flow.TangentStability

/-! Composition in either time direction of the actual first derivatives,
including restarts from an arbitrary representative of the reached state. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Geometry.EinsteinFlow
open ScalarModel Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

variable {c : Constants} {F : EinsteinFlow c} {K L T S t a b : ℝ} {x z v w : Amp}

namespace TangentInterval

theorem linear (h : F.TangentInterval K x T) (ht : |t| < T)
    (hv : SmoothEnergy v) (hw : SmoothEnergy w) (α : ℝ) :
    F.tangent x (α • v + w) t =ᵐ[volume] α • F.tangent x v t + F.tangent x w t := by
  have hy (s : ℝ) (hs : |s| ≤ |t|) :
      inBall F.gradient.radius (F.flow x s) ∧ SmoothEnergy (F.flow x s) := by
    obtain ⟨hb, hy, _⟩ := h.solved.2 s (abs_le.mp (hs.trans ht.le))
    exact ⟨⟨hb.1, hb.2.trans_le F.subset⟩, hy⟩
  have hlin := F.gradient.tangent_linearCombination ht hy (h.equation v hv) (h.equation w hw) α 1
  simp only [one_smul] at hlin
  have hsum : SmoothEnergy (α • v + w) := fun m => x_add (x_smul α (hv m)) (hw m)
  exact h.unique ht.le (F.gradient.tangent_mono (h.equation _ hsum) ht.le) hlin
    ((h.initial _ hsum).trans (((h.initial v hv).const_smul α).add (h.initial w hw)).symm) t le_rfl

/-- A tangent propagated across a restart agrees with direct propagation. -/
theorem compose (h : F.TangentInterval K x T) (h' : F.TangentInterval L z S)
    (hab : |a| + |b| ≤ T) (hb : |b| ≤ S) (hxz : F.flow x a =ᵐ[volume] z)
    (hv : SmoothEnergy v) (hvw : F.tangent x v a =ᵐ[volume] w) (hw : SmoothEnergy w) :
    F.tangent x v (a + b) =ᵐ[volume] F.tangent z w b := by
  have ha : |a| ≤ T := (le_add_of_nonneg_right (abs_nonneg b)).trans hab
  have hbase (s : ℝ) (hs : |s| ≤ |b|) : F.flow x (a + s) =ᵐ[volume] F.flow z s :=
    F.solves_autonomy h.solved h'.solved ha (hxz.trans h'.solved.1.symm)
      ((abs_add_le _ _).trans ((add_le_add le_rfl hs).trans hab)) (hs.trans hb)
  have hshift := F.gradient.tangent_shift (h.equation v hv) hab
  have hinit : F.tangent x v (a + 0) =ᵐ[volume] F.tangent z w 0 := by
    rw [add_zero]
    exact hvw.trans (h'.initial w hw).symm
  exact h'.unique hb (F.gradient.tangent_base_congr hshift hbase)
    (F.gradient.tangent_mono (h'.equation w hw) hb) hinit b le_rfl

theorem inverse (h : F.TangentInterval K x T) (h' : F.TangentInterval L z S)
    (ht : 2 * |t| ≤ T) (ht' : |t| ≤ S) (hxz : F.flow x t =ᵐ[volume] z)
    (hv : SmoothEnergy v) :
    F.tangent z (F.tangent x v t) (-t) =ᵐ[volume] v := by
  have ht₀ : |t| ≤ T := by linarith [abs_nonneg t]
  have he := h.compose (b := -t) h' (by rw [abs_neg]; linarith) (by rwa [abs_neg])
    hxz hv Filter.EventuallyEq.rfl ((h.equation v hv t ht₀).1)
  rw [add_neg_cancel] at he
  exact he.symm.trans (h.initial _ hv)

end TangentInterval

/-- A common macroscopic signed lifespan on which forward and reverse
tangents are defined at the actual endpoints, with a uniform energy bound. -/
theorem reversible_intervals (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ K ≥ 1,
      ∀ {δ t : ℝ} {x : Amp}, δ ∈ Ioc 0 d → SmoothEnergy x → xNorm 6 x ≤ δ →
        |t| ≤ τ / δ →
        ∃ T S, |t| < T ∧ 2 * |t| ≤ T ∧ |t| < S ∧ 2 * |t| ≤ S ∧
          F.TangentInterval K x T ∧ F.TangentInterval K (F.flow x t) S ∧
          F.flow (F.flow x t) (-t) =ᵐ[volume] x := by
  obtain ⟨d, hd, hdF, K, hK, h⟩ := F.tangent_intervals
  have hg : 1 ≤ F.growth := F.bound_ge_one.trans F.sizes.2.2.1
  have hg₀ := zero_lt_one.trans_le hg
  let τ := F.time / F.growth / 2
  have hτ := half_pos (div_pos F.sizes.2.1 hg₀)
  have hτF : τ ≤ F.time :=
    (half_le_self (div_pos F.sizes.2.1 hg₀).le).trans (div_le_self F.sizes.2.1.le hg)
  refine ⟨d / F.growth, div_pos hd hg₀, (div_le_self hd.le hg).trans hdF, τ, hτ,
    hτF, K, hK, ?_⟩
  intro δ t x hδ hx hsize ht
  have hδd : δ ∈ Ioc 0 d := ⟨hδ.1, hδ.2.trans (div_le_self hd.le hg)⟩
  have hδg : F.growth * δ ∈ Ioc 0 d :=
    ⟨mul_pos hg₀ hδ.1, (mul_comm _ _).le.trans ((le_div_iff₀ hg₀).mp hδ.2)⟩
  let T := F.time / δ
  let S := F.time / (F.growth * δ)
  have hδ₀ := hδ.1
  have hST : S ≤ T := div_le_div_of_nonneg_left F.sizes.2.1.le hδ₀
    (le_mul_of_one_le_left hδ₀.le hg)
  have hhalf : τ / δ = S / 2 := by dsimp only [τ, S]; field_simp
  rw [hhalf] at ht
  have htS := ht.trans_lt (half_lt_self (div_pos F.sizes.2.1 hδg.1))
  have h2 : 2 * |t| ≤ S := by linarith
  have htT := htS.trans_le hST
  have h₁ := h hδd hx hsize
  have htx := (h₁.solved.2 t (abs_le.mp htT.le)).2.1
  have htg := ((F.dynamics hx hsize ⟨hδ₀, hδd.2.trans hdF⟩).2.2 t htT.le).1
  have h₂ := h hδg htx htg
  refine ⟨T, S, htT, h2.trans hST, htS, h2, h₁, h₂, ?_⟩
  have he := F.solves_autonomy h₁.solved h₂.solved htT.le h₂.solved.1.symm
    (b := -t) (by rw [add_neg_cancel, abs_zero]; exact (abs_nonneg t).trans htT.le)
    (by rw [abs_neg]; exact htS.le)
  rw [add_neg_cancel] at he
  exact he.symm.trans h₁.solved.1

end QG.Scalar.Geometry.EinsteinFlow
