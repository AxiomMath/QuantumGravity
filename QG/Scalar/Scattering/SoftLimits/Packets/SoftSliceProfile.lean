import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceOperators
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceClose
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceCompact

/-! The pointwise hard-dual comparison for the predicted incoming
profile. At bounded scaled shift dates compactness gives strong convergence. -/

noncomputable section
open Filter Set MeasureTheory
open scoped InnerProductSpace Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical.ActiveBands Canonical.LogMass

variable {c : Constants} {x : Realized c} {U V P : Set (Shell 2)}
  {F : Set (Sector 2)} {u : ℕ → Sector 2} {a t s : ℕ → ℝ}

def softSliceIdeal (c : Constants) (a t : ℝ) (u : Sector 2) (k : Shell 1) (j : Spins 1) :=
  softSlice (softShiftProfile c a t (symmetrize u)) k j

theorem softSlice_ideal (hU : IsCompact U) (hP : U ⊆ P) (hF : SmoothPackets c F U)
    {z : Sector 2} (hz : z ∈ F) (a t : ℝ) (k : Shell 1) (j : Spins 1) (hk : k 0 ≠ 0) :
    let f := softSliceIdeal c a t z k j
    supported (permutedShellSet P) f ∧ (∀ q ∉ permutedShellSet P, ∀ i, f q i = 0) ∧
      (permutedShellSet P).indicator f = f ∧ symmetrize f = f := by
  intro f
  obtain ⟨hf,hs⟩ := softSlice_profile hU hF hz a t k j hk
  obtain ⟨_,_,hzero⟩ := softAngularInput_smooth hU hF
  have h : ∀ q ∉ permutedShellSet P, ∀ i, f q i = 0 := by
    intro q hq i
    have hn : q ∉ permutedShellSet U := by
      rintro ⟨σ,hσ⟩
      exact hq ⟨σ,hP hσ⟩
    have hq' : firstTwo (Fin.append q k) = q := by funext b; fin_cases b <;> rfl
    dsimp only [f,softSliceIdeal,softSlice,softShiftProfile]
    rw [hq',(hzero z hz).2.2 q hn,mul_zero]
  refine ⟨⟨hf.1,ae_of_all _ fun q hq => funext (h q hq)⟩,h,?_,hs⟩
  funext q i
  by_cases hq : q ∈ permutedShellSet P
  · rw [indicator_of_mem hq]
  rw [indicator_of_notMem hq,h q hq]
  rfl

theorem softSlice_inject_sub (p : Packets x) {f g : Sector 2}
    (hf : Ordered (cartesian c f)) (hg : Ordered (cartesian c g)) :
    ‖p.inject 2 f - p.inject 2 g‖ ≤ normSector (cartesian c (f - g)) := by
  have hord : Ordered (cartesian c (f-g)) := by
    simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using ordered_packet_linear c hg hf (-1)
  have hsub : p.inject 2 (f-g) = p.inject 2 f - p.inject 2 g := by
    simpa only [neg_one_smul,sub_eq_add_neg,add_comm] using ordered_inject_linear p hg hf (-1)
  rw [← hsub]
  exact inject_norm_le_normSector p hord

/-- The signed residual on a single test slice. The comparison constant
may be set to zero when the incident angular wave escapes. -/
def SoftSliceLimit (p : Packets x) (A : CollisionData) (d : Data) (ϑ : Cutoff)
    (V : Set (Shell 2)) (a t s : ℕ → ℝ) (u : ℕ → Sector 2) (μ : ℂ) : Prop :=
  ∀ (k : Shell 1) (j : Spins 1), k 0 ≠ 0 → ∀ ε > (0:ℝ),
    ∀ᶠ n in atTop, ∀ v, supported V v → (∀ q ∉ V, ∀ i, v q i = 0) →
      let f := softSliceIdeal c (a n) (t n) (u n) k j
      ‖softSlicePair p A d ϑ (a n) (s n) f v + μ * bracketTree p f v‖ ≤
        ε * normSector (cartesian c v)

theorem softSlice_finite (p : Packets x) (A : CollisionData) (d : Data) (ϑ : Cutoff)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) (hF : SmoothPackets c F U) (hu : ∀ n, u n ∈ F)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (hs : Tendsto (fun n => a n * s n) atTop (times out))
    {w : ℝ} (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (𝓝 w)) :
    let σ := if out then Complex.I else -Complex.I
    SoftSliceLimit p A d ϑ V a t s u (σ/2) := by
  intro σ k j hk ε hε
  let f n := softSliceIdeal c (a n) (t n) (u n) k j
  have hPV := softInput_enclosure h
  obtain ⟨X,Y,_,_,hb,hread,hl⟩ := softSlice_operators p A d ϑ hc hPV ha out hs
  have hcomp : TotallyBounded (range (fun n => p.inject 2 (f n))) :=
    softSlice_compact p h hF hu ha ht k j hk
  have hlim := softSlice_compact_limit (x := x) (Y := (-(σ/2)) • Y) hb hl hcomp
  filter_upwards [hread,hlim.norm.eventually_le_const (by rwa [norm_zero] : ‖(0 : x.H.E)‖ < ε)]
    with n he hn v hv hv₀
  obtain ⟨hf,hf₀,_⟩ := softSlice_ideal h.1 Subset.rfl hF (hu n) (a n) (t n) k j hk
  obtain ⟨h₁,h₂⟩ := he hf hv hf₀ hv₀
  have hvo := (hard_cartesian c hPV hf hv).2
  change ‖X n (p.inject 2 (f n)) - (-(σ/2)) • Y (p.inject 2 (f n))‖ ≤ ε at hn
  rw [neg_smul,sub_neg_eq_add] at hn
  change ‖softSlicePair p A d ϑ (a n) (s n) (f n) v + σ/2 * bracketTree p (f n) v‖ ≤ _
  rw [h₁,h₂,← inner_smul_right,← inner_add_right]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (inject_norm_le_normSector p hvo)
    hn (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

end QG.Scalar.Scattering
