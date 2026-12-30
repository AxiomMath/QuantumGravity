import QG.Scalar.Scattering.Radial.SoftAngularEntry

/-! Divided conserving entries tested by arbitrary readable packets on the dilated chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialForms

open private softTriple_scaled softTriple_scaled_bound
  from QG.Scalar.Scattering.Radial.SoftAngularEntry
open private softDilation softDilation_apply softPacket_pullback
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation

attribute [local instance] pairSpectralMeasureFiniteMeasure

/-- A readable test supported on the dilated patch evaluates the divided entry
against the dilated angular image restricted to the original patch. -/
theorem softEnlarged_entry {c : Constants} {x : Realized c} {a C M : ℝ}
    {u : Sector 2} {P : Set (Shell 2)} {Q : Set (Shell 3)} {B : KernelRS 2 3}
    (p : Packets x) (ha : 0 < a) (h : ∀ k ∈ Q, total (firstTwo k) ∈ futureCone)
    (hB : ∀ i j, Measurable (fun z : Shell 2 × Shell 3 => B z.1 z.2 i j))
    (hC : 0 ≤ C) (hb : SoftAngularBound P Q C a (softScaledBlock B a))
    (hu : SoftAngularInput P M u) (v : Sector 3)
    (hv : ∀ᵐ q ∂volume, q ∉ (fun k : Shell 3 => ![a • k 0, a • k 1, a ^ 6 • k 2]) '' Q →
      ∀ j, v q j = 0)
    (hi : readable p B (rescalePacket a u) v) :
    entry p B (rescalePacket a u) v / ((a ^ 3 : ℝ) : ℂ) =
      softRead v (softPacket a (Q.indicator (softAngularImage (softScaledBlock B a) a u))) / 3 := by
  classical
  let E (k : Shell 3) : Shell 3 := ![a • k 0, a • k 1, a ^ 6 • k 2]
  let U := rescalePacket a u
  let K (j : Spins 3) (z : Shell 2 × Shell 3) := ∑ i, B z.1 z.2 i j * U z.1 i
  have hui (i : Spins 2) : Measurable (fun q => U q i) :=
    measurable_const.mul ((hu.1 i).comp (measurable_const_smul _))
  have hK (j : Spins 3) : Measurable (K j) :=
    Finset.measurable_sum _ fun i _ => (hB i j).mul ((hui i).comp measurable_fst)
  have hcon (z : Shell 2 × Shell 3) :
      contraction B U v z = ∑ j, conj (v z.2 j) * K j z := by
    simp only [K, contraction, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_comm
  have hentry : entry p B U v = softRead v (softTripleImage B U) := by
    rw [entry, softTriple_integral p hi, softRead]
    apply integral_congr_ae
    filter_upwards [hv] with q hq
    by_cases hqQ : q ∈ E '' Q
    · obtain ⟨k, hk, rfl⟩ := hqQ
      have hj (j : Spins 3) : Integrable
          (fun θ => conj (v (E k) j) * softTripleSum B U (E k) j θ) phaseTwo := by
        have hmap : Measurable (fun θ => (boostedRestPair (total (E k)) θ, E k)) :=
          measurable_boostedRestPair.of_uncurry_left.prodMk measurable_const
        refine ((integrable_const (Fintype.card (Spins 2) * (C * M) / (Real.sqrt 3 * a ^ 5))).mono'
          ((hK j).comp hmap).aestronglyMeasurable (ae_of_all _ fun θ => ?_)).const_mul _
        change ‖softTripleSum B U (E k) j θ‖ ≤ _
        dsimp only [E]
        rw [← softRecoilShell_scale]
        exact softTriple_scaled_bound ha hC hb hu hk (h k hk) j θ
      change (onShell (E k) : ℂ) * (∫ θ,
        contraction B U v (boostedRestPair (total (E k)) θ, E k) ∂phaseTwo) = _
      simp_rw [hcon]
      change (onShell (E k) : ℂ) * (∫ θ, ∑ j,
        conj (v (E k) j) * softTripleSum B U (E k) j θ ∂phaseTwo) = _
      rw [integral_finsetSum _ fun j _ => hj j]
      simp only [softTripleImage, integral_const_mul]
    · simp [contraction, hq hqQ]
  let A := softAngularImage (softScaledBlock B a) a u
  have hscale : (Real.sqrt 3 * a ^ (-8 : ℤ)) * (Real.sqrt 3 * a ^ 5) = 3 / a ^ 3 := by
    rw [show a ^ (-8 : ℤ) = (a ^ (8 : ℕ))⁻¹ from zpow_neg a (8 : ℤ)]
    calc
      _ = (Real.sqrt 3) ^ 2 * (a ^ 5 * (a ^ 8)⁻¹) := by ring
      _ = _ := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        field_simp
  have hpacket (k : Shell 3) (hk : k ∈ Q) (j : Spins 3) :
      softPacket a (Q.indicator A) (E k) j =
        ((3 / a ^ 3 : ℝ) : ℂ) * softTripleImage B U (E k) j := by
    have hangle : A k j =
        ((Real.sqrt 3 * a ^ 5 : ℝ) : ℂ) * softTripleImage B U (E k) j := by
      rw [show E k = a • softRecoilShell a k from (softRecoilShell_scale a k).symm]
      dsimp only [A]
      rw [softAngularImage, softTripleImage, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun θ => (softTriple_scaled ha (h k hk) j θ).symm)
    have hE : E k = softDilation ha k := (softDilation_apply ha k).symm
    rw [softPacket_pullback ha]
    change ((Real.sqrt 3 * a ^ (-8 : ℤ) : ℝ) : ℂ) *
      (Q.indicator A) ((softDilation ha).symm (E k)) j = _
    rw [hE, (softDilation ha).symm_apply_apply, indicator_of_mem hk, ← hE, hangle,
      ← mul_assoc, ← Complex.ofReal_mul, hscale]
  rw [hentry, softRead, softRead, ← integral_div, ← integral_div]
  apply integral_congr_ae
  filter_upwards [hv] with q hq
  by_cases hqQ : q ∈ E '' Q
  · obtain ⟨k, hk, rfl⟩ := hqQ
    change ((onShell (E k) : ℂ) * ∑ j, conj (v (E k) j) * softTripleImage B U (E k) j) / _ =
      ((onShell (E k) : ℂ) * ∑ j, conj (v (E k) j) * softPacket a (Q.indicator A) (E k) j) / _
    simp_rw [hpacket k hk, mul_left_comm (conj (v (E k) _)), ← Finset.mul_sum]
    push_cast
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp
  · simp [hq hqQ]

end QG.Scalar.Scattering
