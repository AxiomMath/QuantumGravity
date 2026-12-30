import QG.Scalar.Measurements.Stations.AngularModes.StationAngularOff
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRawRead
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRescale
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularSymbolBound

/-! Degree decay of the real carriers, uniformly over both frequencies
and every harmonic off a prescribed annulus. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Choose the bound for the five windows before fixing any angular
frequency, in particular before choosing the upper aperture for launch. -/
theorem stationAngularFive_symbol {O : Fin 5 → Disk} {p : ℕ}
    (T : ∀ d, StationAngularCutoff (O d) p) :
    ∃ B ≥ (1:ℝ), ∀ {a : ℝ}, 0 < a → ∀ (d : Fin 5) (l u : ℝ),
      |l| ≤ a → |u| ≤ a → ∀ x ∈ tsupport (T d).bump,
        stationAngularSymbol (stationAngularSlope l u) x ≤ B*a^2 := by
  choose C hC hs using fun d =>
    stationAngularSymbolBound (T d).bump_compact (T d).bump_nonzero_first
  have hc (d) := Finset.single_le_sum (f := C)
    (fun e _ => zero_le_one.trans (hC e)) (Finset.mem_univ d)
  exact ⟨∑ d, C d,(hC 0).trans (hc 0),fun {_} ha d l u hl hu x hx =>
    (hs d ha l u hl hu x hx).trans (mul_le_mul_of_nonneg_right (hc d) (sq_nonneg _))⟩

/-- With R = N + ℓ the two normalized frequencies and the normalized
eigenvalue stay in a fixed compact box. Thus the repeated transport
estimate is uniform up to arbitrarily large degrees. -/
theorem StationAngularCutoff.carrier_bound {O : Disk} {p : ℕ} (T : StationAngularCutoff O p)
    {B a v d D : ℝ} (ha : 0 < a) (hv : 0 < v) (hd : 0 < d) (hD : 0 < D)
    (hlo : 2*d^2 < v^2) (hhi : B*a^2 < D^2)
    (hB : ∀ l u : ℝ, |l| ≤ a → |u| ≤ a → ∀ x ∈ tsupport T.bump,
      stationAngularSymbol (stationAngularSlope l u) x ≤ B*a^2) (r : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {N l u : ℝ}, 1 ≤ N → |l/N| ≤ a → |u/N| ≤ a → v ≤ u/N →
      ∀ i : QG.Scalar.Laboratory.SolidHarmonicIndex, (i.1:ℝ) < d*N ∨ D*N < (i.1:ℝ) →
      (N+i.1)^r * |QG.Scalar.Laboratory.solidCoefficient
        (fun x => T.bump x * stationAngularOsc l u 0 x) i| ≤ C := by
  obtain ⟨z,φ,hz,hφ,hg⟩ := stationAngularSmooth T.bump_compact T.bump_nonzero_first
  obtain ⟨δ,hδ,hGap⟩ := stationAngularRescale T.bump_nonzero_first ha hv hd hD hlo hhi hB
  let U := Icc (-a) a ×ˢ Icc (-a) a ×ˢ Icc (0:ℝ) 2
  let f (q : ℝ × ℝ × ℝ) (x : Space3) := q.1*z x + q.2.1*φ x
  let b (q : ℝ × ℝ × ℝ) := q.2.2
  have hU : IsCompact U := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    ((contDiff_fst.comp contDiff_fst).mul (hz.comp contDiff_snd)).add
      (((contDiff_fst.comp contDiff_snd).comp contDiff_fst).mul (hφ.comp contDiff_snd))
  have hb : ContDiff ℝ ∞ b := contDiff_snd.comp contDiff_snd
  have hA : ContDiff ℝ ∞ (Function.uncurry (fun _ : ℝ × ℝ × ℝ => T.bump)) :=
    T.bump_smooth.comp contDiff_snd
  obtain ⟨C,hC,h⟩ := stationAngularOff hU hf hb hδ hA (fun _ => Subset.rfl) r
  refine ⟨C,hC,?_⟩
  intro N l u hN hl hu hLow i hi
  let R := N+i.1
  let q := (l/R,u/R,(i.1:ℝ)*(i.1+1)/R^2)
  obtain ⟨hq,hSymbol⟩ := hGap hN hl hu hLow i.1 hi
  have hR : 1 ≤ R := hN.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hr := zero_lt_one.trans_le hR
  have hEq (x : Space3) (hx : x ∈ tsupport T.bump) :
      f q =ᶠ[𝓝 x] stationAngularSlope (l/R) (u/R) := by
    obtain ⟨hg₁,hg₂⟩ := hg x hx
    filter_upwards [hg₁,hg₂] with y hy₁ hy₂
    simp only [f,q,stationAngularSlope,hy₁,hy₂]
  have hOsc : (fun x => T.bump x * stationAngularOsc l u 0 x) =
      fun x => T.bump x * Real.cos (R * f q x + 0) := by
    funext x
    by_cases hx : x ∈ tsupport T.bump
    · rw [(hEq x hx).eq_of_nhds]
      unfold stationAngularOsc stationAngularSlope
      rw [mul_add,← mul_assoc,← mul_assoc R,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]
  rw [hOsc]
  apply h q hq R hR 0 i rfl
  intro n hn
  rw [stationAngularSymbol_congr (hEq n.val hn)]
  exact hSymbol n hn

end QG.Scalar.Measurements.Stations
