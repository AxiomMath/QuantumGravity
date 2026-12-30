import QG.Scalar.Scattering.LateTime.Groups.LateTableDefect
import QG.Scalar.Scattering.Collision.Angular.SubleadingPhase

/-! A small table gives contractions at every step and controls the ordered pairings. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering.LateTable
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {ϑ : Cutoff}
    {d : Data} {L : ℕ} {B R : ℝ} (T : LateTable p A ϑ d L B R)

/-- Individual table entries and the two summed steps are contractions at every cutoff and date. -/
def Small : Prop :=
  ∀ (M : ℕ) (t : ℝ), (∀ z, ‖T.step M t z‖ ≤ 1) ∧ (∀ z, ‖T.conserving M t z‖ ≤ 1) ∧
    ‖∑ z, T.step M t z‖ ≤ 1 ∧ ‖∑ z, T.conserving M t z‖ ≤ 1

/-- The logarithmic table price permits one small scale for every cutoff and date. -/
theorem eventually_small (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : Data) (L : ℕ)
    {D : ℝ} (hD : 0 ≤ D) (q : ℕ) :
    ∀ᶠ B in 𝓝[>] (0 : ℝ), ∀ T : LateTable p A ϑ d L B (D * (1+|Real.log B|)^q), T.Small := by
  let C : ℝ := Fintype.card ↥(lateIndices L)
  let E := (C+1)*D
  have hlim : Tendsto (fun B : ℝ => E * (B * (1+|Real.log B|)^q)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (subleading_log_price q).const_mul E
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    hlim.eventually (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with B hB he T M t
  let R := D * (1+|Real.log B|)^q
  let W := R*B
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hW : 0 ≤ W := mul_nonneg hR hB.1.le
  have hsmall : (C+1)*W ≤ 1 := by
    calc
      _ = E * (B * (1+|Real.log B|)^q) := by dsimp only [W, R, E]; ring
      _ ≤ 1 := le_of_lt he
  have hsingle : W ≤ 1 := by
    calc
      W = 1*W := (one_mul W).symm
      _ ≤ (C+1)*W := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity [C])) hW
      _ ≤ 1 := hsmall
  have hsum (X : ↥(lateIndices L) → Op x.H) (hX : ∀ z, ‖X z‖ ≤ W) : ‖∑ z, X z‖ ≤ 1 := by
    calc
      _ ≤ ∑ z, ‖X z‖ := norm_sum_le _ _
      _ ≤ ∑ _z : ↥(lateIndices L), W := Finset.sum_le_sum fun z _ => hX z
      _ = C*W := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
      _ ≤ (C+1)*W := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hW
      _ ≤ 1 := hsmall
  have hpow (z : ↥(lateIndices L)) : R * B^(lateExcess z.val + 2) ≤ W := by
    refine mul_le_mul_of_nonneg_left (?_ : B^(lateExcess z.val + 2) ≤ B) hR
    simpa only [pow_one] using pow_le_pow_of_le_one hB.1.le hB.2 (show 1 ≤ lateExcess z.val+2 by omega)
  have hstep (z : ↥(lateIndices L)) : ‖T.step M t z‖ ≤ W := (T.step_norm hB.1 hR M t z).trans (hpow z)
  have hcons (z : ↥(lateIndices L)) : ‖T.conserving M t z‖ ≤ W :=
    (T.conserving_norm hB.1 hR M t z).trans (hpow z)
  exact ⟨fun z => (hstep z).trans hsingle, fun z => (hcons z).trans hsingle,
    hsum _ hstep, hsum _ hcons⟩

/-- The defect hypothesis on every conserving prefix along one date. -/
def prefixJets (M : ℕ → ℕ) (t : ℝ) (i : ℕ) (u : x.H.E) (ε K : ℝ) : Prop :=
  ∀ j < i, T.ApproxJets (M j)
    (latePrefix (fun k => ∑ z, T.conserving (M k) t z) j u) ε K

/-- The ordered pairing pays only the defects on the conserving prefixes at the two dates. -/
theorem compare_prefix (hs : T.Small) {M : ℕ → ℕ} {t₀ t₁ : ℝ} {i j : ℕ} {u v : x.H.E}
    {ε K N : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (hN : 1 ≤ N)
    (ht₀ : N^3 ≤ |t₀/c.hbar|) (ht₁ : N^3 ≤ |t₁/c.hbar|)
    (hu : T.prefixJets M t₀ i u ε K) (hv : T.prefixJets M t₁ j v ε K) :
    ‖⟪latePrefix (fun k => ∑ z, T.step (M k) t₁ z) j v,
        latePrefix (fun k => ∑ z, T.step (M k) t₀ z) i u⟫_ℂ -
      ⟪latePrefix (fun k => ∑ z, T.conserving (M k) t₁ z) j v,
        latePrefix (fun k => ∑ z, T.conserving (M k) t₀ z) i u⟫_ℂ‖ ≤
      ((i : ℝ)*‖v‖+(j : ℝ)*‖u‖)*((Fintype.card ↥(lateIndices L) : ℝ)*(2*ε+K/N)) := by
  have hE : 0 ≤ (Fintype.card ↥(lateIndices L) : ℝ)*(2*ε+K/N) := by
    have hN₀ : 0 < N := zero_lt_one.trans_le hN
    positivity
  refine late_replace_pair (fun k => ∑ z, T.step (M k) t₀ z)
    (fun k => ∑ z, T.step (M k) t₁ z)
    (fun k => ∑ z, T.conserving (M k) t₀ z)
    (fun k => ∑ z, T.conserving (M k) t₁ z) u v i j hE
    (fun k _ => (hs (M k) t₀).2.2.1)
    (fun k _ => (hs (M k) t₁).2.2.1)
    (fun k _ => (hs (M k) t₀).2.2.2) ?_ ?_
  · intro k hk
    exact T.step_defect hε hK hN ht₀ (hs (M k) t₀).1 (hs (M k) t₀).2.1 (hu k hk)
  · intro k hk
    exact T.step_defect hε hK hN ht₁ (hs (M k) t₁).1 (hs (M k) t₁).2.1 (hv k hk)

end QG.Scalar.Scattering.LateTable
