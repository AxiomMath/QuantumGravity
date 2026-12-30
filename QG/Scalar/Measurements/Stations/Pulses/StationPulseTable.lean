import QG.Scalar.Measurements.Stations.Pulses.StationPulseFactors
import QG.Scalar.Measurements.Stations.Pulses.StationPulseGraph

/-! Spectral expansion through the available number of insertions on both flag columns. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical.StationFlags
open private first zeroPair from QG.Scalar.Measurements.Stations.Pulses.StationPulseGraph

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {H Z : Hilbert} {ι : Type} [Fintype ι]
    {E : Submodule ℂ Z.E} {R : AxisIndex ι → Module.End ℂ Z.E}
    {W : Matrix (AxisIndex ι) (AxisIndex ι) ℝ}
    {G : Spectrum H} {U : ℝ → Unitary H H} {F : Unitary H H} {B : Op H}
    {V : Bool → Unitary Z H} {A C D : Bool → Module.End ℂ Z.E}
    {σ r s b : ℝ} {v : Z.E}

private theorem pulseTable_two
    (ha : ∀ i, StationMomentStep E R W (A i) r)
    (hc : ∀ i, StationMomentStep E R W (C i) r)
    (hd : ∀ i, StationMomentStep E R W (A i - C i) (σ*r^2))
    (hv : StationMomentControl E R W 3 v b) (i j : Bool) :
    ‖A i (A j v) - C i (C j v)‖ ≤ 2*σ*b*r^3 := by
  have h₁ := ha i (hd j hv)
  have h₂ := hd i (hc j hv)
  have he : A i (A j v) - C i (C j v) =
      A i ((A j - C j) v) + (A i - C i) (C j v) := by
    simp only [LinearMap.sub_apply,map_sub]
    abel
  rw [he]
  exact ((norm_add_le _ _).trans (add_le_add h₁.base.2 h₂.base.2)).trans_eq (by ring)

private theorem pulseTable_pair
    (hU : Stone G U) (hF : ∀ w, F (F w) = w)
    (hf : ∀ i u, F (V i u) = V (!i) u)
    (hg : ∀ i u, u ∈ E → Graph G.operator (V i u) (V i (A i u)))
    (ha : ∀ i, StationMomentStep E R W (A i) r)
    (hc : ∀ i, StationMomentStep E R W (C i) r)
    (hd : ∀ i, StationMomentStep E R W (A i - C i) (σ*r^2))
    (he : ∀ i, StationMomentStep E R W (A i - (C i + (s:ℂ) • D i)) (σ^2*r^3))
    (hs : |s| ≤ σ) (hr : 0 ≤ r) (hv : StationMomentControl E R W 3 v b)
    (ht : ∀ i, ‖B (V i v) - U (-s) (F (U s (V i v)))‖ ≤ 2*b*(σ*r)^3) :
    let x := (2:ℂ)⁻¹ • (C false - C true)
    let y := (2:ℂ)⁻¹ • (D false v - D true v) -
      (Complex.I/4) • (C true (C false v) - C false (C true v))
    let z := x (x v)
    let L := (-Complex.I) • (B - unitaryOp F)
    let u := V false v
    let q := 8*b*(σ*r)^3
    ‖L u - ((2*(s:ℂ)) • F (V false (x v)) + (2*(s:ℂ)^2) • F (V false y) +
      (2*Complex.I*(s:ℂ)^2) • F (V false z))‖ ≤ 4*q ∧
    ‖L (F u) - ((-(2*(s:ℂ))) • V false (x v) - (2*(s:ℂ)^2) • V false y +
      (2*Complex.I*(s:ℂ)^2) • V false z)‖ ≤ 4*q := by
  intro x y z L u q
  have hσ := (abs_nonneg s).trans hs
  have hb := (norm_nonneg v).trans hv.base.2
  have hflip (i : Bool) (w : Z.E) (hw : w ∈ E) :
      Graph G.operator (F (V i w)) (V (!i) (A (!i) w)) := by
    rw [hf]; exact hg _ w hw
  have hcut (i : Bool) : ‖B (V i v) - U (-s) (F (U s (V i v)))‖ ≤ q :=
    (ht i).trans (by dsimp only [q]; gcongr; norm_num)
  have h₀ (i : Bool) :
      ‖V i (A i v) - (V i (C i v) + (s:ℂ) • V i (D i v))‖ ≤ b*(σ^2*r^3) := by
    rw [← map_smul, ← map_add, ← map_sub, (V i).norm_map]
    exact (he i hv).base.2
  have h₁ (i j : Bool) :
      ‖V i (A i (A j v)) - V i (C i (C j v))‖ ≤ 2*σ*b*r^3 := by
    rw [← map_sub, (V i).norm_map]
    exact pulseTable_two ha hc hd hv i j
  have h₂ (i j k : Bool) : ‖V i (A i (A j (A k v)))‖ ≤ b*r*r*r := by
    rw [(V i).norm_map]; exact (ha i (ha j (ha k hv))).base.2
  let a := V false (C false v)
  let a' := V true (C true v)
  let c := V false (C false (C false v))
  let d := V true (C true (C false v))
  let e := V true (C true (C true v))
  let f := V false (C false (C true v))
  let p := V false (D false v)
  let p' := V true (D true v)
  have hx : stationPulseX F a a' = V false (x v) := by
    simp only [stationPulseX, a, a', x, hf, Bool.not_true, LinearMap.smul_apply,
      LinearMap.sub_apply, map_smul, map_sub]
  have hy : stationPulseY F p p' d f = V false y := by
    simp only [stationPulseY, p, p', d, f, y, hf, Bool.not_true, map_smul, map_sub]
  have hz : stationPulseZ F c d e f = V false z := by
    simp only [stationPulseZ, c, d, e, f, z, x, hf, Bool.not_true, LinearMap.smul_apply,
      LinearMap.sub_apply, map_smul, map_sub]
    module
  have h := stationPulseFitPair (r := q) hU F hF B s a a' c d e f p p'
    (hg false v hv.base.1) (hflip false v hv.base.1)
    (hg false _ (ha false hv).base.1) (hflip false _ (ha false hv).base.1)
    (hg true _ (ha true hv).base.1) (hflip true _ (ha true hv).base.1)
    (hg false _ (ha false (ha false hv)).base.1) (hflip false _ (ha false (ha false hv)).base.1)
    (hg true _ (ha true (ha false hv)).base.1) (hg true _ (ha true (ha true hv)).base.1)
    (hflip true _ (ha true (ha true hv)).base.1) (hg false _ (ha false (ha true hv)).base.1)
    (hcut false) (by rw [hf]; exact hcut true)
  dsimp only at h
  rw [hx,hy,hz] at h
  apply h
  · apply (mul_le_mul hs (add_le_add (h₀ false) (h₀ true)) (by positivity) hσ).trans
    dsimp only [q]
    linarith only [mul_nonneg hb (pow_nonneg (mul_nonneg hσ hr) 3)]
  · apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg s) hs 2)
      (add_le_add (add_le_add (add_le_add (h₁ false false) (h₁ true false)) (h₁ true true))
        (h₁ false true)) (by positivity) (sq_nonneg σ)).trans_eq
    dsimp only [q]
    ring
  · apply (mul_le_mul (pow_le_pow_left₀ (abs_nonneg s) hs 3)
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (h₂ false false false) (h₂ true false false)) (h₂ true true false))
        (h₂ true true true)) (h₂ false true true)) (h₂ false false true))
        (by positivity) (pow_nonneg hσ 3)).trans
    dsimp only [q]
    linarith only [mul_nonneg hb (pow_nonneg (mul_nonneg hσ hr) 3)]

/-- On a fixed prefix V the two flag columns can use different shifts.
Each graph application consumes one of the three available insertions.
The count cut consumes the remaining ones on that same column. -/
theorem stationPulseTable
    (hU : Stone G U) (hF : ∀ w, F (F w) = w)
    (hf : ∀ i u, F (V i u) = V (!i) u)
    (hg : ∀ i u, u ∈ E → Graph G.operator (V i u) (V i (A i u)))
    (ha : ∀ i, StationMomentStep E R W (A i) r)
    (hc : ∀ i, StationMomentStep E R W (C i) r)
    (hd : ∀ i, StationMomentStep E R W (A i - C i) (σ*r^2))
    (he : ∀ i, StationMomentStep E R W (A i - (C i + (s:ℂ) • D i)) (σ^2*r^3))
    (hs : |s| ≤ σ) (hr : 0 ≤ r) (hv : StationMomentControl E R W 3 v b)
    (ht : ∀ i {n u d}, StationMomentControl E R W n u d →
      ‖B (V i u) - U (-s) (F (U s (V i u)))‖ ≤ 2*d*(σ*r)^n) :
    let x := (2:ℂ)⁻¹ • (C false - C true)
    let y := (2:ℂ)⁻¹ • (D false v - D true v) -
      (Complex.I/4) • (C true (C false v) - C false (C true v))
    let z := x (x v)
    StationMomentControl E R W 1 y (b*r^2) →
    StationMomentControl E R W 2 (x v) (b*r) ∧ StationMomentControl E R W 1 z (b*r^2) ∧
    StationPulseVariation F B (V false v) (V false (x v)) (V false y) (V false z)
      σ s (4*(8*b*(σ*r)^3)) := by
  intro x y z hy
  have hσ := (abs_nonneg s).trans hs
  have hb := (norm_nonneg v).trans hv.base.2
  have hx : StationMomentStep E R W x r := stationPulseHalf (hc false) (hc true)
  have h₁ := hx hv
  have hz : StationMomentControl E R W 1 z (b*r^2) := (hx h₁).mono (le_of_eq (by ring))
  have hpair := pulseTable_pair hU hF hf hg ha hc hd he hs hr hv (fun i => ht i hv)
  let q := 8*b*(σ*r)^3
  let L := (-Complex.I) • (B - unitaryOp F)
  have hq : 0 ≤ b*(σ*r)^3 := by positivity
  have hflip (i : Bool) (w : Z.E) (hw : w ∈ E) :
      Graph G.operator (F (V i w)) (V (!i) (A (!i) w)) := by
    rw [hf]; exact hg _ w hw
  have hzero (u : Z.E) (hu : StationMomentControl E R W 1 u (b*r^2)) :
      σ^2 * ‖L (V false u)‖ ≤ 4*q ∧ σ^2 * ‖L (F (V false u))‖ ≤ 4*q := by
    have hcut (i : Bool) : σ^2*‖B (V i u) - U (-s) (F (U s (V i u)))‖ ≤ q := by
      apply (mul_le_mul_of_nonneg_left (ht i hu) (sq_nonneg σ)).trans
      dsimp only [q]
      linarith only [hq]
    have hn (i : Bool) : ‖V i (A i u)‖ ≤ b*r^2*r := by
      rw [(V i).norm_map]
      exact (ha i hu).base.2
    apply zeroPair hU F hF B (hg false u hu.base.1) (hflip false u hu.base.1)
      (hcut false) (by rw [hf]; exact hcut true)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hs (sq_nonneg σ))
      (add_le_add (hn false) (hn true)) (by positivity) (by positivity)).trans
    dsimp only [q]
    linarith only [hq]
  have hdiff (i : Bool) : ‖V i (A i (x v)) - V i (C i (x v))‖ ≤ b*r*(σ*r^2) := by
    rw [← map_sub, (V i).norm_map]
    exact (hd i h₁).base.2
  have htwo (i j : Bool) : ‖V i (A i (A j (x v)))‖ ≤ b*r*r*r := by
    rw [(V i).norm_map]
    exact (ha i (ha j h₁)).base.2
  have hone (i : Bool) :
      σ*‖L (V i (x v)) - (s:ℂ) • (F (V i (C i (x v))) - V (!i) (C (!i) (x v)))‖ ≤ 4*q := by
    apply first hU F B hσ (hg i _ h₁.base.1) (hflip i _ h₁.base.1)
      (hg i _ (ha i h₁).base.1) (hflip i _ (ha i h₁).base.1)
      (hg (!i) _ (ha (!i) h₁).base.1)
    · apply (mul_le_mul_of_nonneg_left (ht i h₁) hσ).trans
      dsimp only [q]
      linarith only [hq]
    · apply (mul_le_mul (mul_le_mul_of_nonneg_left hs hσ)
        (add_le_add (hdiff i) (hdiff (!i))) (by positivity) (by positivity)).trans
      dsimp only [q]
      linarith only [hq]
    · apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs 2) hσ)
        (add_le_add (add_le_add (htwo i i) (htwo (!i) i)) (htwo (!i) (!i)))
        (by positivity) (by positivity)).trans
      dsimp only [q]
      linarith only [hq]
  refine ⟨h₁,hz,hpair.1,hpair.2,?_,?_,(hzero y hy).1,(hzero y hy).2,hzero z hz⟩
  · have eq : (s:ℂ) • (F (V false (C false (x v))) - V true (C true (x v))) =
        (2*(s:ℂ)) • F (V false z) := by
      change _ = (2*(s:ℂ)) • F (V false ((2:ℂ)⁻¹ • (C false (x v) - C true (x v))))
      simp only [hf, Bool.not_false, map_smul, map_sub]
      module
    rw [← eq]
    exact hone false
  · have eq : (s:ℂ) • (F (V true (C true (x v))) - V false (C false (x v))) =
        (-(2*(s:ℂ))) • V false z := by
      change _ = (-(2*(s:ℂ))) • V false ((2:ℂ)⁻¹ • (C false (x v) - C true (x v)))
      simp only [hf, Bool.not_true, map_smul, map_sub]
      module
    rw [← eq, hf]
    exact hone true

end QG.Scalar.Measurements.Stations
