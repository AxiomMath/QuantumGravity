import QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
import QG.Scalar.Scattering.LowerClock.LowerClockTotalAction

/-! Comparison of the operator entry with the canonical finite-test splice. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Canonical.LowerClock
open ScalarModel LogMass RadialForms QG.Scalar.Scattering

variable {c : Constants} {x : Realized c}
variable {p : Packets x} {A : CollisionData} {full : Bool} {ϑ : Cutoff}
variable {w : ℕ → Option ℝ}

private theorem totalEntry_value_unique {T : Op x.H} {u v : x.H.E} {a b : ℂ}
    (ha : totalEntry x T u v a) (hb : totalEntry x T u v b) : a = b := by
  obtain ⟨Ua, Va, hua, hva, rfl⟩ := ha
  obtain ⟨Ub, Vb, hub, hvb, rfl⟩ := hb
  obtain ⟨hUa, rfl⟩ := hua
  obtain ⟨hVa, rfl⟩ := hva
  obtain ⟨hUb, rfl⟩ := hub
  obtain ⟨hVb, rfl⟩ := hvb
  rfl

def gateCore (B : ℝ) (u : collisionCoreSubmodule x) : collisionCoreSubmodule x :=
  ⟨gate x B u, by
    obtain ⟨N, _, _, hN⟩ := u.property
    exact ⟨N, B, gate_boundedEnergy x B u, gate_finiteCount x B hN⟩⟩

/-- The finite-test splice has an exact entry given by the two total
actions and the summed canonical active entry. -/
theorem splice_iff_summed_entry (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∀ N (u v : collisionCoreSubmodule x),
      finiteCount x N u → finiteCount x N v →
      ∀ z : ℂ, splice p A ϑ d B T.op N u v z ↔
        z = ⟪(v : x.H.E), totalAction g T B u⟫_ℂ +
          ((∑' j, band p A ϑ d j N (cut x B N u) (cut x B N v)) -
          ⟪(gateCore B v : x.H.E), totalAction g T B (gateCore B u)⟫_ℂ) := by
  obtain ⟨E₀, hE₀, hsum⟩ := lowerClock_gatedBand_hasSum p d A hA hS ϑ
  let E := min E₀ (min (c.mass / 4) (c.vertex⁻¹ / 2))
  have hm := planck_pos c
  have hv := vertex_pos c
  refine ⟨E, lt_min hE₀ (lt_min (by positivity) (by positivity)), ?_⟩
  intro B hB N u v hu hvN z
  have hB₀ : B ∈ Ioc 0 E₀ := ⟨hB.1, hB.2.trans (min_le_left _ _)⟩
  have hB₁ : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹) := by
    refine ⟨hB.1, lt_min ?_ ?_⟩
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((hB.2.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt
        (by linarith [inv_pos.mpr hv])
  have hU : (gateCore B u : x.H.E) = cut x B N u := (cut_eq_gate_of_finiteCount x B hu).symm
  have hV : (gateCore B v : x.H.E) = cut x B N v := (cut_eq_gate_of_finiteCount x B hvN).symm
  have hall := totalAction_entry (p := p) g T B u v
  have hin : totalEntry x (totalRadial T B) (cut x B N u) (cut x B N v)
      ⟪(gateCore B v : x.H.E), totalAction g T B (gateCore B u)⟫_ℂ := by
    nth_rewrite 1 [← hU, ← hV]
    exact totalAction_entry (p := p) g T B (gateCore B u) (gateCore B v)
  have hG := hsum B hB₀ N u v
  constructor
  · rintro ⟨all, inside, adjusted, h1, h2, _, h3, rfl⟩
    rw [totalEntry_value_unique h1 hall, totalEntry_value_unique h2 hin, h3.unique hG]
  · intro hz
    exact ⟨_, _, _, hall, hin, fun j => lowerClock_allBandDomain p d A hA hS hrows ϑ hB₁ j N u v,
      hG, hz⟩

/-- Identify the full canonical splice on each finite-count test for which
the adjusted operator represents the angular series. The total action and
its subtraction use the same carrier and the same generator graph. -/
theorem splice_iff_operator_entry (g : GeneratorLaw p A full) (T : Carrier x ϑ w)
    (d : ActiveBands.Data) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) {B : ℝ}
    (hB : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹))
    (G : Op x.H) (N : ℕ) (u v : collisionCoreSubmodule x)
    (hu : finiteCount x N u) (hv : finiteCount x N v)
    (hG : HasSum (fun j => band p A ϑ d j N (cut x B N u) (cut x B N v)) ⟪(v : x.H.E), G u⟫_ℂ)
    (z : ℂ) :
    splice p A ϑ d B T.op N u v z ↔ z = ⟪(v : x.H.E),
      totalAction g T B u + (G u - gate x B (totalAction g T B (gateCore B u)))⟫_ℂ := by
  have hU : (gateCore B u : x.H.E) = cut x B N u := (cut_eq_gate_of_finiteCount x B hu).symm
  have hV : (gateCore B v : x.H.E) = cut x B N v := (cut_eq_gate_of_finiteCount x B hv).symm
  have hall := totalAction_entry (p := p) g T B u v
  have hin := totalAction_entry (p := p) g T B (gateCore B u) (gateCore B v)
  have hin' : totalEntry x (totalRadial T B) (cut x B N u) (cut x B N v)
      ⟪(gateCore B v : x.H.E), totalAction g T B (gateCore B u)⟫_ℂ := by
    nth_rewrite 1 [← hU, ← hV]
    exact hin
  have hP (y : x.H.E) : ⟪(v : x.H.E), gate x B y⟫_ℂ = ⟪(gateCore B v : x.H.E), y⟫_ℂ := by
    rw [← (gate x B).adjoint_inner_left, (gate_isSelfAdjoint x B).adjoint_eq]
    rfl
  rw [inner_add_right, inner_sub_right, hP]
  constructor
  · rintro ⟨all, inside, adjusted, h1, h2, _, h3, rfl⟩
    rw [totalEntry_value_unique h1 hall, totalEntry_value_unique h2 hin', h3.unique hG]
  · intro hz
    exact ⟨_, _, _, hall, hin', fun j => lowerClock_allBandDomain p d A hA hS hrows ϑ hB j N u v,
      hG, hz⟩

end QG.Canonical.LowerClock
