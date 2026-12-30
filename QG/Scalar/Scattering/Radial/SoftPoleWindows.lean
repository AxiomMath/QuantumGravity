import QG.Scalar.Scattering.SoftLimits.Packets.SoftLastBlock
import QG.Scalar.Scattering.Collision.Occupation.MarkedBoostedBound
import QG.Canonical.ActiveBands

/-! The two different radial widths use the same last-slot coefficient
on disjoint species. The weight is kept before either radial transform. -/

noncomputable section
open Filter Set
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands
open private softLastAngular_eq softLastScalar_eq from QG.Scalar.Scattering.SoftLimits.Packets.SoftLastBlock

def softOriginal (i : Spins 2) (j : Spins 3) : Bool :=
  decide (allScalar i ∧ ∀ b, b ≠ 2 → j b = sc)

theorem softPole_windows (A : CollisionData) (c : Constants)
    {δ K : ℝ} (hd : 0 < δ) (hK : 0 < K) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (p : Shell 2) (q : Shell 3), total p = total q →
      invariantMass (total p) ∈ Icc (δ*a) (K*a) →
      markedRho p q 2 ∈ Icc (δ*a^5) (K*a^5) →
      (∀ j, j ≠ 2 → δ ≤ markedRho p q j) →
      markedWindow A c p q 2 = softLastAngular A c p q ∧
      ∀ (original : Bool) (w : ℝ → ℝ) (i : Spins 2) (j : Spins 3),
        weightedMark A c original w p q i j =
          if softOriginal i j = original then
            (w (markDistance original p q 2) : ℂ) * softLastBlock A c p q i j
          else 0 := by
  obtain ⟨M,hM,hcut⟩ := softShell_cuts A c
  filter_upwards [Ioc_mem_nhdsGT (div_pos hM hK), softMarkPlateau A c hd hK]
    with a ha hplateau p q htot hm hr hhard
  obtain ⟨hc,hrat,hz,hl,hu,hoff⟩ := hplateau p q hm hr hhard
  have hr' : markedRho p q 2 ≤ markedZ c p ^ 4 := by
    have hpos := (mul_pos hd (pow_pos ha.1 5)).trans_le hr.1
    by_contra! hbad
    have hzero := A.step.2.1 _ ((div_le_one hpos).mpr hbad.le)
    exact zero_ne_one (hzero.symm.trans hu)
  have hM' : invariantMass (total p) ≤ M :=
    hm.2.trans ((mul_comm K a).trans_le ((le_div_iff₀ hK).mp ha.2))
  obtain ⟨_,hp,hq⟩ := hcut p q htot ⟨(mul_pos hd ha.1).trans_le hm.1,hM'⟩ hr'
  have hA := softLastAngular_eq A c p q hz hl hu hp hq
  have hS := softLastScalar_eq A c p q hc hrat
  refine ⟨hA,?_⟩
  intro o w i j
  unfold weightedMark
  rw [Finset.sum_eq_single (2 : Fin 3)]
  · rcases h : j 2 with ⟨u,v⟩ | _
    · by_cases hi : allScalar i ∧ ∀ b, b ≠ 2 → j b = sc
      · simp only [markEntry,h,softOriginal,softLastBlock,ite_eq_left hi, decide_eq_true hi]
        cases o <;> simp [hS]
      · simp only [markEntry,h,softOriginal,softLastBlock,ite_eq_right hi, decide_eq_false hi]
        cases o <;> simp [hA]
    · simp [markEntry,softLastBlock,h]
  · intro b _ hb
    obtain ⟨hw,hs⟩ := hoff b hb
    rcases h : j b with ⟨u,v⟩ | _ <;> simp [markEntry,h,hw,hs]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

end QG.Scalar.Scattering
