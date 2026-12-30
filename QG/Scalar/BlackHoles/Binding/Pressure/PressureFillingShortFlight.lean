import QG.Scalar.BlackHoles.Binding.Pressure.PressureLatePriceSpatial
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerFilling
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalAttachment
import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSpatial
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Volume V · The centered Fock propagator acts by a common phase on a marker-only column.
For a smooth annular cutoff, the three-dimensional half-wave kernel gives a rapid separated
spatial `L²` bound on each filling leg. The waves in `MovingFilling` and
`MovingMarkerFilling` use sharp energy and momentum windows. Applying this estimate to
those waves requires a smooth family in the same bins and windows, equivariant under spin
and particle permutations, with uniform whole-span interior graph tails and polynomial
normalization costs. The isometry `MovingPhysicalAttachment.attach` takes ordered columns
to Fock space. Its coefficient formula `MovingPhysicalAttachment.attach_ordered` identifies
the section to compare, including the physical exterior restriction in
`PressureLatePriceSpatial.addedLeg_recoil_exterior`. -/

noncomputable section

open Filter MeasureTheory Set Function QG.ScalarModel.BH QG.Canonical.MovingProduct
open QG.ScalarModel hiding axis marked
open scoped Classical ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap
open scoped Topology Interval

namespace QG.Scalar.Binding.PressureFillingShortFlight

open QG.ScalarModel.BH.IdleLaw (restore)
open QG.Canonical.BodyPlacement
open QG.Canonical.ReserveFibre (Occupation occupationMeasure)
open PressureLatePriceSpatial (FillingPropagation propagateFilling propagateFilling_wave)
open private ae_occupation_iff from QG.Scalar.BlackHoles.Binding.MovingFibres.OccupationRead
open private markerArg markerCentre marker_formula from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
open private secondary_bounds Positioned positioned_reads index fillingEnergy from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

variable {b : Radius} {c : Constants}

private theorem wave_bounded (x : Realized c) {f : Four → ℂ} (hf : IsBoundedBorel f)
    (n : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (x.F.charge.bounded f u) k =
      f (freeTotal c.hbar k) • x.F.wave n u k := by
  let S := RowTableSpectrum.sectors x
  let q (i : QG.Boson.WaveIndex) (k : Shell i.1) := freeTotal c.hbar k
  have hq (i : QG.Boson.WaveIndex) : Measurable (q i) :=
    (QG.Boson.ShellObservable.charge c.hbar).measurable i.1
  have hp (V : Set Four) (hV : MeasurableSet V) (v : x.H.E) (i : QG.Boson.WaveIndex) :
      ∀ᵐ k ∂QG.Boson.waveMeasure i, S.coordinate i (x.F.charge.P V v) k =
        if q i k ∈ V then S.coordinate i v k else 0 := by
    filter_upwards [x.F.particles V hV i.1 v, S.coordinate_ae i (x.F.charge.P V v),
      S.coordinate_ae i v] with k h hP hv
    rw [hP, hv]
    by_cases hk : q i k ∈ V
    · rw [ite_eq_left hk]
      exact congrFun (h.trans (ite_eq_left hk)) i.2
    · rw [ite_eq_right hk]
      exact congrFun (h.trans (ite_eq_right hk)) i.2
  refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun _ hk => funext hk
  filter_upwards [QG.Spectral.sectorBounded S.coordinate_sum hq hp hf u ⟨n, i⟩,
    S.coordinate_ae ⟨n, i⟩ (x.F.charge.bounded f u), S.coordinate_ae ⟨n, i⟩ u]
    with k hk hU hu
  exact hU.symm.trans (hk.trans (congrArg (f (freeTotal c.hbar k) * ·) hu))

private theorem restore_zero_support (x : Realized c) (X : Space3) {u : x.H.E}
    {test : ∀ n, Shell n → Spins n → Prop} (hu : Supported x u test) :
    Supported x (restore x 0 X u) test := by
  let f : Four → ℂ := fun y => cis (-⟪X,y.2⟫_ℝ / c.mass)
  have hf : IsBoundedBorel f := by
    refine ⟨?_, 1, ?_⟩
    · apply Continuous.measurable
      unfold f cis
      fun_prop
    · intro y
      change ‖cis (-⟪X, y.2⟫_ℝ / c.mass)‖ ≤ 1
      rw [cis, Complex.norm_exp_I_mul_ofReal]
  have he : restore x 0 X = x.F.charge.bounded f := by
    unfold restore
    congr 1
    funext y
    simp [forward, f]
  rw [he]
  intro n
  filter_upwards [wave_bounded x hf n u, hu n] with k hk hs
  intro σ hσ
  apply hs σ
  intro hz
  exact hσ (by rw [hk, Pi.smul_apply, hz, smul_zero])

/-- Both primary copies and the secondary marker avoid the actual filling band. -/
theorem markerBand_disjoint_filling {p : Body.Calibration b} {a : Cell}
    (ha : MovingFilling.Bands p a) {h : ℝ} (hh : h ∈ markerBand a.scale) :
    h ∉ Body.filling a.scale := by
  have hpow : 0 < 20 * a.scale ^ (3 / 4 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos ha.scale _)
  have hdiv : 1 / (20 * a.scale ^ (3 / 4 : ℝ)) = a.scale ^ (-3 / 4 : ℝ) / 20 := by
    rw [show (-3 / 4 : ℝ) = -(3 / 4) by norm_num, Real.rpow_neg ha.scale.le]
    ring
  have hwidth : 0 ≤ a.scale ^ (-3 / 4 : ℝ) / 20 :=
    div_nonneg (Real.rpow_nonneg ha.scale.le _) (by norm_num)
  have hless : h < a.scale ^ (-2 / 5 : ℝ) := by
    rcases hh with ⟨copy, hcopy⟩ | hsecond
    · have hb : |markerArg a.scale copy h| < 1 := by
        by_contra hn
        exact hcopy (by rw [marker_formula, ite_eq_right hn])
      rw [markerArg, abs_mul, abs_of_pos hpow, ← lt_div_iff₀' hpow, hdiv, abs_lt] at hb
      have hc : markerCentre a.scale copy ≤ markerCentre a.scale true := by
        cases copy
        · simp only [markerCentre, Bool.false_eq_true, ↓reduceIte, add_zero, le_add_iff_nonneg_right]
          exact div_nonneg (Real.rpow_nonneg ha.scale.le _) (by norm_num)
        · exact le_rfl
      exact (by linarith only [hb.2, hc] : h <
        markerCentre a.scale true + a.scale ^ (-3 / 4 : ℝ) / 20).trans ha.primaryFilling
    · have hs := (secondary_bounds (A := a.scale) (h := h)).mp hsecond
      exact hs.2.trans_lt (ha.secondPrimary.trans
        ((sub_le_self _ hwidth).trans_lt ((le_add_of_nonneg_right hwidth).trans_lt
          ha.primaryFilling)))
  intro hm
  exact (not_lt_of_ge hm.1) hless

/-- The scalar from centering the filling energy on a marker-only vector. -/
def markerPhase (p : Body.Calibration b) (a : Cell) (t : ℝ) : ℂ :=
  Complex.exp (↑(t * a.scale * (-MovingFilling.target p a)) * Complex.I)

theorem markerPhase_norm (p : Body.Calibration b) (a : Cell) (t : ℝ) :
    ‖markerPhase p a t‖ = 1 := by
  rw [markerPhase, mul_comm, Complex.norm_exp_I_mul_ofReal]

/-- The centered filling propagator leaves a vacant filling band unchanged
up to the common phase, on the actual Fock carrier. -/
theorem propagate_vacant {x : Realized c} {p : Body.Calibration b} {a : Cell} {u : x.H.E}
    (hu : Vacant x u (Body.filling a.scale)) (t : ℝ) :
    propagateFilling x p a t u = markerPhase p a t • u := by
  let S := RowTableSpectrum.sectors x
  have hφ := propagateFilling_wave x p a u t
  apply S.ext
  intro n
  refine (ae_all_iff.2 fun σ : Spins n => ?_).mono fun _ h => funext h
  have hn := ae_occupation_iff.mp hφ (⟨n,σ⟩ : QG.Boson.WaveIndex)
  filter_upwards [hn, hu n, S.wave_smul n (markerPhase p a t) u] with k hk hV hs
  change x.F.wave n (propagateFilling x p a t u) k σ =
    x.F.wave n (markerPhase p a t • u) k σ
  have hscalar : x.F.wave n (markerPhase p a t • u) k σ =
      markerPhase p a t * x.F.wave n u k σ := congrFun hs σ
  rw [hscalar]
  change x.F.wave n (propagateFilling x p a t u) k σ =
    Complex.exp (↑(t * a.scale * (Body.bandSum c k (Body.filling a.scale) -
      MovingFilling.target p a)) * Complex.I) * x.F.wave n u k σ at hk
  rw [hk]
  by_cases hz : x.F.wave n u k σ = 0
  · rw [hz, mul_zero, mul_zero]
  · have hzero : Body.bandSum c k (Body.filling a.scale) = 0 := by
      simp only [Body.bandSum, ite_eq_right (hV σ hz _), Finset.sum_const_zero]
    rw [hzero, zero_sub, markerPhase]

/-- Exact all-time stability of the translated canonical interior graph
for coherent marker-only columns. An outer collar can be used at no loss
in the graph error or the allowed translation. -/
theorem marker_interiorGraph {x : Realized c} {p : Body.Calibration b} {a : Cell}
    (ha : MovingFilling.Bands p a) {d : ℕ} {axis : Fin d → x.H.E}
    (hmark : ∀ i, Supported x (axis i) (fun _ k _ => ∀ j,
      frequency c (k j) ∈ markerBand a.scale))
    {inner outer shift δ : ℝ} {l : ℕ}
    (hgraph : InteriorGraph x axis inner shift δ l) (hap : inner ≤ outer) (t : ℝ) :
    InteriorGraph x (fun i => propagateFilling x p a t (axis i)) outer shift δ l := by
  have hs (i : Fin d) : propagateFilling x p a t (axis i) = markerPhase p a t • axis i :=
    propagate_vacant (fun n => (hmark i n).mono fun k hk σ hσ j =>
      markerBand_disjoint_filling ha (hk σ hσ j)) t
  intro X hX coeff hcoeff
  let coeff' (i : Fin d) := coeff i * markerPhase p a t
  have hc : (∑ i, ‖coeff' i‖ ^ 2) ≤ 1 := by
    simpa only [coeff', norm_mul, markerPhase_norm, mul_one] using hcoeff
  obtain ⟨z, hz, htail⟩ := hgraph.mono hap X hX coeff' hc
  have he : ∑ i, coeff i • propagateFilling x p a t (axis i) =
      ∑ i, coeff' i • axis i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hs, smul_smul]
  exact ⟨z, by simpa only [he] using hz, htail⟩

/-- The same graph estimate in the order translation then propagation. -/
theorem marker_restore_propagate {x : Realized c} {p : Body.Calibration b} {a : Cell}
    (ha : MovingFilling.Bands p a) {u : x.H.E}
    (hmark : Supported x u (fun _ k _ => ∀ j, frequency c (k j) ∈ markerBand a.scale))
    (X : Space3) (t : ℝ) :
    propagateFilling x p a t (restore x 0 X u) = restore x 0 X (propagateFilling x p a t u) := by
  have hv : Vacant x u (Body.filling a.scale) :=
    fun n => (hmark n).mono fun _ hk σ hσ j => markerBand_disjoint_filling ha (hk σ hσ j)
  rw [propagate_vacant (restore_zero_support x X hv) t, propagate_vacant hv t, map_smul]

section Kernel

open QG.Recognition (wave)
open ReceiptFarSpatial (marked)
open private axis equator meridian_norm polar_integral rotate_axis annular_integrable from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptFarSpatial

/-- In positioned momentum coordinates the centered propagator factors
over the filling slots. Its primary and secondary marker coordinates
carry only the shared centering phase. -/
theorem positioned_phase {p : Body.Calibration b} {a : Cell} (ha : MovingFilling.Bands p a)
    {k : Shell (MovingFilling.size a)} (hk : Positioned c a k) (t : ℝ) :
    Complex.exp (↑(t * a.scale * (Body.bandSum c k (Body.filling a.scale) -
      MovingFilling.target p a)) * Complex.I) = markerPhase p a t *
      ∏ j : Fin (a.scaleIndex ^ 8) × Fin 2,
        wave (t * a.scale * c.length) ‖k (index a (.inl j))‖ := by
  rw [(positioned_reads p c ha hk).1]
  unfold fillingEnergy markerPhase wave
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [frequency, mul_sub, Finset.mul_sum, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_neg, sub_mul, Finset.sum_mul, mul_neg, neg_mul]
  ring_nf
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

open private bandSum_append from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow
open private appendBlocks_preserving from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingBlockSymmetrization

/-- On the ordered chart of the actual Fock wave, spectator slots
outside the filling band do not propagate. The identity holds with
the same normalization used by the ordered attachment. -/
theorem propagateFilling_ordered_wave (x : Realized c) {p : Body.Calibration b} {a : Cell}
    (ha : MovingFilling.Bands p a) (u : x.H.E) (t : ℝ) (n h : ℕ) :
    ∀ᵐ q : Shell n × Shell h × Shell (MovingFilling.size a)
      ∂((volume : Measure (Shell n)).prod ((volume : Measure (Shell h)).prod volume)),
      (∀ j, frequency c (q.1 j) ∉ Body.filling a.scale) →
      (∀ j, frequency c (q.2.1 j) ∉ Body.filling a.scale) →
      Positioned c a q.2.2 →
      ∀ σ : Spins (n + (h + MovingFilling.size a)),
        x.F.wave _ (propagateFilling x p a t u) (Fin.append q.1 (Fin.append q.2.1 q.2.2)) σ =
          (markerPhase p a t * ∏ j : Fin (a.scaleIndex ^ 8) × Fin 2,
            wave (t * a.scale * c.length) ‖q.2.2 (index a (.inl j))‖) *
            x.F.wave _ u (Fin.append q.1 (Fin.append q.2.1 q.2.2)) σ := by
  let l := MovingFilling.size a
  have hp := propagateFilling_wave x p a u t
  have hw : ∀ᵐ k : Shell (n + (h + l)) ∂volume, ∀ σ : Spins (n + (h + l)),
      x.F.wave _ (propagateFilling x p a t u) k σ =
        Complex.exp (↑(t * a.scale * (Body.bandSum c k (Body.filling a.scale) -
          MovingFilling.target p a)) * Complex.I) * x.F.wave _ u k σ :=
    ae_all_iff.mpr fun σ => ae_occupation_iff.mp hp (⟨n + (h + l), σ⟩ : QG.Boson.WaveIndex)
  filter_upwards [(appendBlocks_preserving n h l).quasiMeasurePreserving.ae hw]
    with q hq htravel hhard hpos σ
  have hvac {m : ℕ} (k : Shell m) (hk : ∀ j, frequency c (k j) ∉ Body.filling a.scale) :
      Body.bandSum c k (Body.filling a.scale) = 0 := by
    simp only [Body.bandSum, ite_eq_right (hk _), Finset.sum_const_zero]
  have he := hq σ
  change x.F.wave _ (propagateFilling x p a t u)
      (Fin.append q.1 (Fin.append q.2.1 q.2.2)) σ =
      Complex.exp (↑(t * a.scale *
        (Body.bandSum c (Fin.append q.1 (Fin.append q.2.1 q.2.2)) (Body.filling a.scale) -
          MovingFilling.target p a)) * Complex.I) *
        x.F.wave _ u (Fin.append q.1 (Fin.append q.2.1 q.2.2)) σ at he
  rw [bandSum_append, bandSum_append, hvac q.1 htravel, hvac q.2.1 hhard,
    zero_add, zero_add, positioned_phase ha hpos t] at he
  exact he

private theorem angularExponential {ξ : ℝ} (hξ : ξ ≠ 0) :
    (∫ u in Ioo (-1 : ℝ) 1, wave ξ u) =
      (Complex.I * (ξ : ℂ))⁻¹ * (wave ξ 1 - wave ξ (-1)) := by
  let d : ℂ := Complex.I * (ξ : ℂ)
  have hd : d ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
  let P (r : ℝ) := d⁻¹ * wave ξ r
  have hD (r : ℝ) : HasDerivAt P (wave ξ r) r := by
    have hw : HasDerivAt (wave ξ) (wave ξ r * d) r := by
      have h := ((((hasDerivAt_id r).const_mul ξ).ofReal_comp).const_mul Complex.I).cexp
      unfold wave
      simpa only [d, id_eq, mul_one] using h
    have he := hw.const_mul d⁻¹
    change HasDerivAt P (d⁻¹ * (wave ξ r * d)) r at he
    rwa [← mul_assoc, mul_comm d⁻¹ (wave ξ r), mul_assoc, inv_mul_cancel₀ hd, mul_one] at he
  have hcont : Continuous (wave ξ) := by unfold wave; fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r) (hcont.intervalIntegrable _ _)]
  exact (mul_sub d⁻¹ _ _).symm

private def lineProfile (χ : 𝓢(ℝ, ℂ)) (α β : ℝ)
    (hχ : support χ ⊆ Icc α β) : 𝓢(ℝ, ℂ) := by
  have hs : support (fun r : ℝ => (r : ℂ) * χ r) ⊆ Icc α β := by
    intro r hr
    apply hχ
    intro hz
    exact hr (by simp [hz])
  exact (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs).toSchwartzMap
    (Complex.ofRealCLM.contDiff.mul (χ.smooth ⊤))

private theorem lineProfile_apply (χ : 𝓢(ℝ, ℂ)) (α β : ℝ) (hχ : support χ ⊆ Icc α β)
    (r : ℝ) : lineProfile χ α β hχ r = (r : ℂ) * χ r := rfl

private theorem line_fourier (χ : 𝓢(ℝ, ℂ)) (α β : ℝ) (hχ : support χ ⊆ Icc α β)
    (V : ℝ) :
    (∫ r in Icc α β, wave V r * ((r : ℂ) * χ r)) =
      𝓕 (lineProfile χ α β hχ : ℝ → ℂ) (-V / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let G (r : ℝ) := Complex.exp (↑(-2 * Real.pi * r * (-V / (2 * Real.pi))) * Complex.I) •
    lineProfile χ α β hχ r
  change _ = ∫ r, G r
  have hg : (∫ r, G r) = ∫ r in Icc α β, G r := by
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ _)
    intro r hr
    have hz : χ r = 0 := notMem_support.mp fun hn => hr.2 (hχ hn)
    simp [G, lineProfile_apply, hz]
  rw [hg]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r _
  have hπ : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
  have he : -2 * Real.pi * r * (-V / (2 * Real.pi)) = V * r := by
    field_simp
  change wave V r * ((r : ℂ) * χ r) =
    Complex.exp (↑(-2 * Real.pi * r * (-V / (2 * Real.pi))) * Complex.I) • lineProfile χ α β hχ r
  rw [he, lineProfile_apply, smul_eq_mul, wave, mul_comm Complex.I (↑(V * r))]

private theorem wave_add_phase (s t r : ℝ) : wave s r * wave t r = wave (s + t) r := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem radial_transform (χ : 𝓢(ℝ, ℂ)) {α β : ℝ}
    (hα : 0 < α) (hχ : support χ ⊆ Icc α β) (T : ℝ) {y : Space3} (hy : 0 < ‖y‖) :
    let s := ‖y‖
    let H : ℝ → ℂ := lineProfile χ α β hχ
    𝓕 (marked T (fun k => χ ‖k‖)) y =
      (Complex.I * (s : ℂ))⁻¹ *
        (𝓕 H (-s - T / (2 * Real.pi)) - 𝓕 H (s - T / (2 * Real.pi))) := by
  let s := ‖y‖
  let H := lineProfile χ α β hχ
  let f (k : Space3) := χ ‖k‖
  change 𝓕 (marked T f) y = (Complex.I * (s : ℂ))⁻¹ *
    (𝓕 (H : ℝ → ℂ) (-s - T / (2 * Real.pi)) - 𝓕 (H : ℝ → ℂ) (s - T / (2 * Real.pi)))
  obtain ⟨U, hU⟩ := rotate_axis y
  have hu : marked T f ∘ U = marked T f := by
    ext k
    simp only [Function.comp_apply, marked, U.norm_map, f]
  have hrot : 𝓕 (marked T f) y = 𝓕 (marked T f) (s • axis) := by
    rw [← hU, ← Real.fourier_comp_linearIsometry, hu]
  rw [hrot]
  have hf : Continuous f := χ.continuous.comp continuous_norm
  have hfs (k : Space3) (hk : ‖k‖ ∉ Icc α β) : f k = 0 :=
    notMem_support.mp (fun hz => hk (hχ hz))
  rw [polar_integral hα hf hfs]
  let d : ℂ := (Complex.I * (s : ℂ))⁻¹
  have hr (r : ℝ) (hr : r ∈ Icc α β) :
      (∫ φ in Ioo (-Real.pi) Real.pi, ∫ u in Ioo (-1 : ℝ) 1,
        (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * s) u *
          (wave T r * f (r • ReceiptFarOscillation.meridian axis (equator φ) u)))) =
        d * ((wave (T + 2 * Real.pi * s) r - wave (T - 2 * Real.pi * s) r) *
          ((r : ℂ) * χ r)) := by
    have hr₀ := hα.trans_le hr.1
    let I := Ioo (-1 : ℝ) 1
    have he (φ : ℝ) :
        (∫ u in I, (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * s) u *
          (wave T r * f (r • ReceiptFarOscillation.meridian axis (equator φ) u)))) =
        (r ^ 2 : ℂ) * (wave T r * χ r) * (∫ u in I, wave (-2 * Real.pi * r * s) u) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu'
      have hn : ‖r • ReceiptFarOscillation.meridian axis (equator φ) u‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr₀.le, meridian_norm u φ ⟨hu'.1.le, hu'.2.le⟩, mul_one]
      change (r ^ 2 : ℝ) • (wave (-2 * Real.pi * r * s) u *
        (wave T r * f (r • ReceiptFarOscillation.meridian axis (equator φ) u))) =
        (r ^ 2 : ℂ) * (wave T r * χ r) * wave (-2 * Real.pi * r * s) u
      rw [show f (r • ReceiptFarOscillation.meridian axis (equator φ) u) = χ r from congrArg χ hn]
      simp only [Complex.real_smul, Complex.ofReal_pow]
      ring
    have haz : (volume.restrict (Ioo (-Real.pi) Real.pi)).real univ = Real.pi + Real.pi := by
      rw [measureReal_restrict_apply_univ, measureReal_def, Real.volume_Ioo, sub_neg_eq_add,
        ENNReal.toReal_ofReal (by positivity)]
    rw [setIntegral_congr_fun measurableSet_Ioo (fun φ _ => he φ)]
    rw [integral_const, haz]
    rw [angularExponential (mul_ne_zero
        (mul_ne_zero (show -2 * Real.pi ≠ 0 by nlinarith [Real.pi_pos]) hr₀.ne') hy.ne')]
    have h₁ : wave (-2 * Real.pi * r * s) 1 = wave (-2 * Real.pi * s) r := by
      unfold wave
      congr 2
      push_cast
      ring
    have h₂ : wave (-2 * Real.pi * r * s) (-1) = wave (2 * Real.pi * s) r := by
      unfold wave
      congr 2
      push_cast
      ring
    rw [h₁, h₂, show T - 2 * Real.pi * s = T + (-2 * Real.pi * s) by ring,
      ← wave_add_phase T (2 * Real.pi * s), ← wave_add_phase T (-2 * Real.pi * s)]
    simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, d, mul_sub]
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
    have hs' : (‖y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp only [s]
    field_simp [Complex.I_ne_zero]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hr, integral_const_mul]
  simp_rw [sub_mul]
  rw [integral_sub]
  · rw [line_fourier χ α β hχ, line_fourier χ α β hχ]
    change d * (𝓕 (H : ℝ → ℂ) (-(T + 2 * Real.pi * s) / (2 * Real.pi)) -
      𝓕 (H : ℝ → ℂ) (-(T - 2 * Real.pi * s) / (2 * Real.pi))) = _
    have hπ : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
    have h₁ : -(T + 2 * Real.pi * s) / (2 * Real.pi) = -s - T / (2 * Real.pi) := by
      field_simp
      ring
    have h₂ : -(T - 2 * Real.pi * s) / (2 * Real.pi) = s - T / (2 * Real.pi) := by
      field_simp
      ring
    rw [h₁, h₂]
  · exact (by unfold wave; fun_prop : Continuous (fun r =>
      wave (T + 2 * Real.pi * s) r * ((r : ℂ) * χ r))).integrableOn_Icc
  · exact (by unfold wave; fun_prop : Continuous (fun r =>
      wave (T - 2 * Real.pi * s) r * ((r : ℂ) * χ r))).integrableOn_Icc

/-- The three-dimensional annular half-wave kernel, with the ordinary
`2π`-Fourier convention and time measured in its spatial coordinates. -/
def annularKernel (χ : 𝓢(ℝ, ℂ)) (K t : ℝ) (x : Space3) : ℂ :=
  (K ^ 3 : ℝ) • 𝓕 (marked (2 * Real.pi * K * t) (fun k => χ ‖k‖)) (K • x)

/-- The shifted one-dimensional transforms give arbitrary-power decay in
the frequency scale, uniformly for all displacements outside the collar
and all times at most half the collar width. -/
theorem annularKernel_offRay (χ : 𝓢(ℝ, ℂ)) {α β ρ : ℝ}
    (hα : 0 < α) (hχ : support χ ⊆ Icc α β) (hρ : 0 < ρ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K t : ℝ) (x : Space3), 1 ≤ K → |t| ≤ ρ / 2 → ρ ≤ ‖x‖ →
      ‖annularKernel χ K t x‖ ≤ C * (K ^ N)⁻¹ * ((1 + ‖x‖) ^ 4)⁻¹ := by
  let H : 𝓢(ℝ, ℂ) := 𝓕 (lineProfile χ α β hχ)
  obtain ⟨A, hA, hdecay⟩ := H.decay (N + 3) 0
  let L : ℝ := 1 + ρ⁻¹
  let D : ℝ := A * 2 ^ (N + 3)
  let R : ℝ := max 1 ρ⁻¹
  have hL : 0 < L := by dsimp [L]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨2 * D * R ^ N * L ^ 4, by positivity, ?_⟩
  intro K t x hK ht hx
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hx₀ : 0 < ‖x‖ := hρ.trans_le hx
  let s : ℝ := K * ‖x‖
  have hs : 0 < s := mul_pos hK₀ hx₀
  have hsx : ‖K • x‖ = s := by rw [norm_smul, Real.norm_of_nonneg hK₀.le]
  have ht' : |K * t| ≤ s / 2 := by
    rw [abs_mul, abs_of_pos hK₀]
    calc
      K * |t| ≤ K * (‖x‖ / 2) := mul_le_mul_of_nonneg_left
        (ht.trans (div_le_div_of_nonneg_right hx (by norm_num))) hK₀.le
      _ = s / 2 := by dsimp [s]; ring
  have hshift₁ : s / 2 ≤ |(-s - K * t)| := by
    have h := neg_le_of_abs_le ht'
    have h' := neg_le_abs (-s - K * t)
    linarith
  have hshift₂ : s / 2 ≤ |s - K * t| := by
    have h := le_of_abs_le ht'
    have h' := le_abs_self (s - K * t)
    linarith
  have hb (y : ℝ) (hy : s / 2 ≤ |y|) : s ^ (N + 3) * ‖H y‖ ≤ D := by
    have hpow := pow_le_pow_left₀ (show 0 ≤ s / 2 by positivity) hy (N + 3)
    have hd := (mul_le_mul_of_nonneg_right hpow (norm_nonneg (H y))).trans
      (by simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_zero] using hdecay y)
    have hmul := mul_le_mul_of_nonneg_right hd (show 0 ≤ (2 : ℝ) ^ (N + 3) by positivity)
    rw [div_pow] at hmul
    have he : (2 : ℝ) ^ (N + 3) ≠ 0 := by positivity
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ he] at hmul
  have htime : 2 * Real.pi * K * t / (2 * Real.pi) = K * t := by
    have hπ := Real.pi_ne_zero
    field_simp
  have he : ‖annularKernel χ K t x‖ =
      K ^ 3 * (s⁻¹ * ‖H (-s - K * t) - H (s - K * t)‖) := by
    rw [annularKernel, radial_transform χ hα hχ _ (hsx ▸ hs)]
    simp only [hsx, htime, norm_smul, norm_mul, norm_inv, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (pow_nonneg hK₀.le _)]
    rfl
  have hb' : s ^ (N + 3) * ‖H (-s - K * t) - H (s - K * t)‖ ≤ 2 * D := by
    calc
      _ ≤ s ^ (N + 3) * (‖H (-s - K * t)‖ + ‖H (s - K * t)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ _ := by rw [mul_add, two_mul]; exact add_le_add (hb _ hshift₁) (hb _ hshift₂)
  have hfirst : ‖annularKernel χ K t x‖ ≤ (2 * D) / (K ^ N * ‖x‖ ^ (N + 4)) := by
    rw [he, le_div_iff₀ (by positivity)]
    have he' : (K ^ 3 * (s⁻¹ * ‖H (-s - K * t) - H (s - K * t)‖)) *
        (K ^ N * ‖x‖ ^ (N + 4)) * K =
          s ^ (N + 3) * ‖H (-s - K * t) - H (s - K * t)‖ := by
      let W := ‖H (-s - K * t) - H (s - K * t)‖
      change K ^ 3 * (s⁻¹ * W) * (K ^ N * ‖x‖ ^ (N + 4)) * K = s ^ (N + 3) * W
      have hp : K ^ 3 * (K ^ N * ‖x‖ ^ (N + 4)) = s ^ (N + 3) * ‖x‖ := by
        dsimp [s]
        rw [mul_pow, pow_add _ N 4, pow_add _ N 3, pow_succ ‖x‖ 3]
        ring
      calc
        _ = (K ^ 3 * (K ^ N * ‖x‖ ^ (N + 4))) * (K * s⁻¹) * W := by ring
        _ = s ^ (N + 3) * (s * s⁻¹) * W := by rw [hp]; dsimp [s]; ring
        _ = _ := by rw [mul_inv_cancel₀ hs.ne', mul_one]
    have hh := le_mul_of_one_le_right (show 0 ≤
      (K ^ 3 * (s⁻¹ * ‖H (-s - K * t) - H (s - K * t)‖)) * (K ^ N * ‖x‖ ^ (N + 4))
      by positivity) hK
    rw [he'] at hh
    exact hh.trans hb'
  have hR' : 1 ≤ R * ‖x‖ := by
    calc
      1 = ρ⁻¹ * ρ := (inv_mul_cancel₀ hρ.ne').symm
      _ ≤ R * ‖x‖ := mul_le_mul (le_max_right _ _) hx hρ.le hR.le
  have hL' : 1 + ‖x‖ ≤ L * ‖x‖ := by
    have hh := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hρ.le)
    rw [inv_mul_cancel₀ hρ.ne'] at hh
    dsimp [L]
    linarith only [hh]
  refine hfirst.trans ?_
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have h₁ := pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) by norm_num) hR' N
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 1 + ‖x‖ by positivity) hL' 4
  rw [one_pow, mul_pow] at h₁
  rw [mul_pow] at h₂
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2 * D * K ^ N by positivity)
  rw [pow_add]
  convert h₄ using 1 <;> ring

private theorem annularKernel_continuous (χ : 𝓢(ℝ, ℂ)) {α β : ℝ}
    (hχ : support χ ⊆ Icc α β) (K t : ℝ) : Continuous (annularKernel χ K t) := by
  have hi := annular_integrable (f := fun k => χ ‖k‖) (χ.continuous.comp continuous_norm)
    (fun k hk => notMem_support.mp (fun hn => hk (hχ hn))) (2 * Real.pi * K * t)
  have hc : Continuous (𝓕 (marked (2 * Real.pi * K * t) (fun k => χ ‖k‖))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  exact (hc.comp (continuous_const (y := K) |>.smul continuous_id)).const_smul (K ^ 3 : ℝ)

/-- Rapid decay in Lebesgue `L¹` on the three-dimensional exterior.
The integrability conclusion is explicit since a Bochner integral alone
can also be zero for a nonintegrable integrand. -/
theorem annularKernel_exteriorL1 (χ : 𝓢(ℝ, ℂ)) {α β ρ : ℝ}
    (hα : 0 < α) (hχ : support χ ⊆ Icc α β) (hρ : 0 < ρ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K t : ℝ), 1 ≤ K → |t| ≤ ρ / 2 →
      IntegrableOn (annularKernel χ K t) {x : Space3 | ρ ≤ ‖x‖} ∧
        (∫ x in {x : Space3 | ρ ≤ ‖x‖}, ‖annularKernel χ K t x‖) ≤ C * (K ^ N)⁻¹ := by
  obtain ⟨A, hA, hb⟩ := annularKernel_offRay χ hα hχ hρ N
  let g (x : Space3) : ℝ := ((1 + ‖x‖) ^ 4)⁻¹
  have hg (x : Space3) : 0 < g x := by dsimp [g]; positivity
  have hdim : Module.finrank ℝ Space3 = 3 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hi : Integrable g := by
    have h := integrable_one_add_norm (E := Space3) (μ := (volume : Measure Space3)) (r := 4) (by norm_num [hdim])
    convert h using 1
    ext x
    rw [Real.rpow_neg (by positivity)]
    change ((1 + ‖x‖) ^ (4 : ℕ))⁻¹ = ((1 + ‖x‖) ^ (4 : ℝ))⁻¹
    exact congrArg Inv.inv (Real.rpow_natCast (1 + ‖x‖) 4).symm
  refine ⟨A * max 1 (∫ x, g x), mul_pos hA (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro K t hK ht
  let S : Set Space3 := {x | ρ ≤ ‖x‖}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hU : IntegrableOn (annularKernel χ K t) S := by
    refine ((hi.const_mul (A * (K ^ N)⁻¹)).integrableOn).mono'
      (annularKernel_continuous χ hχ K t).aestronglyMeasurable ?_
    exact (ae_restrict_iff' hS).2 (ae_of_all _ fun x hx => hb K t x hK ht hx)
  refine ⟨hU, ?_⟩
  calc
    _ ≤ ∫ x in S, (A * (K ^ N)⁻¹) * g x :=
      setIntegral_mono_on hU.norm (hi.const_mul _).integrableOn hS
        (fun x hx => hb K t x hK ht hx)
    _ = (A * (K ^ N)⁻¹) * ∫ x in S, g x := integral_const_mul _ _
    _ ≤ (A * (K ^ N)⁻¹) * max 1 (∫ x, g x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (setIntegral_le_integral hi (ae_of_all _ fun x => (hg x).le)).trans (le_max_right _ _)
    _ = _ := by ring

private theorem annularKernel_integrable (χ : 𝓢(ℝ, ℂ)) {α β K : ℝ}
    (hα : 0 < α) (hχ : support χ ⊆ Icc α β) (hK : 1 ≤ K) (t : ℝ) :
    Integrable (annularKernel χ K t) := by
  let ρ : ℝ := 2 * |t| + 1
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have ht : |t| ≤ ρ / 2 := by dsimp [ρ]; linarith
  obtain ⟨_, _, hb⟩ := annularKernel_exteriorL1 χ hα hχ hρ 0
  let S : Set Space3 := {z | ρ ≤ ‖z‖}
  have hclosed : IntegrableOn (annularKernel χ K t) (Metric.closedBall 0 ρ) :=
    (annularKernel_continuous χ hχ K t).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hsub : Sᶜ ⊆ Metric.closedBall (0 : Space3) ρ := by
    intro z hz
    change ¬ ρ ≤ ‖z‖ at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (lt_of_not_ge hz).le
  apply integrableOn_univ.mp
  rw [← union_compl_self S]
  exact (hb K t hK ht).1.union (hclosed.mono_set hsub)

private theorem finrank_space3 : Module.finrank ℝ Space3 = 3 := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

/-- The dilated kernel is the Fourier transform of the actual annular
symbol, expressed in unscaled momenta. -/
theorem annularKernel_eq_fourier (χ : 𝓢(ℝ, ℂ)) {K : ℝ} (hK : 0 < K)
    (t : ℝ) (x : Space3) :
    annularKernel χ K t x = 𝓕 (marked (2 * Real.pi * t) (fun k => χ (‖k‖ / K))) x := by
  let F (k : Space3) := Complex.exp (↑(-2 * Real.pi * ⟪k, K • x⟫_ℝ) * Complex.I) •
    marked (2 * Real.pi * K * t) (fun q => χ ‖q‖) k
  rw [annularKernel, Real.fourier_eq', Real.fourier_eq']
  change (K ^ 3 : ℝ) • (∫ k, F k) = _
  have hd : (∫ k, F (K⁻¹ • k)) = (K ^ 3 : ℝ) • (∫ k, F k) := by
    simpa only [finrank_space3] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space3) F hK.le
  rw [← hd]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  have hinner : ⟪K⁻¹ • k, K • x⟫_ℝ = ⟪k, x⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
  have hnorm : ‖K⁻¹ • k‖ = ‖k‖ / K := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le), div_eq_mul_inv, mul_comm]
  simp only [F, hinner, marked, hnorm]
  have hphase : 2 * Real.pi * K * t * (‖k‖ / K) = 2 * Real.pi * t * ‖k‖ := by
    field_simp
  simp only [wave, hphase]

/-- Fourier inversion recovers the annular frequency multiplier
pointwise, including the sign used by the positive spatial translates. -/
theorem annularKernel_inverse (χ : 𝓢(ℝ, ℂ)) {α β K : ℝ}
    (hα : 0 < α) (hχ : support χ ⊆ Icc α β) (hK : 1 ≤ K) (t : ℝ) :
    𝓕⁻ (annularKernel χ K t) = marked (2 * Real.pi * t) (fun k => χ (‖k‖ / K)) := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let f (k : Space3) : ℂ := χ (‖k‖ / K)
  have hf : Continuous f := χ.continuous.comp (continuous_norm.div_const K)
  have hfs (k : Space3) (hk : ‖k‖ ∉ Icc (α * K) (β * K)) : f k = 0 := by
    apply notMem_support.mp
    intro hm
    have hs := hχ hm
    exact hk ⟨(le_div_iff₀ hK₀).mp hs.1, (div_le_iff₀ hK₀).mp hs.2⟩
  have hF : Continuous (marked (2 * Real.pi * t) f) := by
    unfold marked wave
    fun_prop
  have he : annularKernel χ K t = 𝓕 (marked (2 * Real.pi * t) f) :=
    funext (annularKernel_eq_fourier χ hK₀ t)
  have hi := annularKernel_integrable χ hα hχ hK t
  rw [he] at hi ⊢
  exact hF.fourierInv_fourier_eq (annular_integrable hf hfs _) hi

/-- Radian position and time use the same factor `1/(2π)`. -/
theorem annularKernel_angular (χ : 𝓢(ℝ, ℂ)) {K : ℝ} (hK : 0 < K)
    (t : ℝ) (x : Space3) :
    annularKernel χ K (t / (2 * Real.pi)) ((2 * Real.pi)⁻¹ • x) =
      ∫ k : Space3, Complex.exp (↑(-⟪k, x⟫_ℝ) * Complex.I) •
        (wave t ‖k‖ * χ (‖k‖ / K)) := by
  rw [annularKernel_eq_fourier χ hK, Real.fourier_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro k
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have ht : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
  have hx : -2 * Real.pi * ⟪k, (2 * Real.pi)⁻¹ • x⟫_ℝ = -⟪k, x⟫_ℝ := by
    rw [real_inner_smul_right]
    field_simp
  dsimp only
  rw [hx, ht, marked]

section SpatialL2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

private local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev Spatial (V : Type*) [NormedAddCommGroup V] :=
  Lp V 2 (volume : Measure Space3)

private def translate (z : Space3) (u : Spatial V) : Spatial V :=
  Lp.compMeasurePreserving (fun x => x + z) (measurePreserving_add_right volume z) u

omit [NormedSpace ℂ V] [CompleteSpace V] in
private theorem continuous_translate (u : Spatial V) : Continuous (fun z => translate z u) := by
  let g (z : Space3) : C(Space3, Space3) := ⟨(· + z), continuous_id.add continuous_const⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry (f := g) (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg
    (fun z => measurePreserving_add_right volume z) (by norm_num)

omit [CompleteSpace V] in
private theorem restrict_translate_zero {I O : Set Space3} (hO : MeasurableSet O) {ρ : ℝ}
    (hsep : ∀ x ∈ O, ∀ y ∈ I, ρ ≤ ‖y - x‖) {u : Spatial V}
    (hu : ∀ᵐ x ∂volume, x ∉ I → u x = 0) {z : Space3} (hz : ‖z‖ < ρ) :
    LpToLpRestrictCLM Space3 V ℂ volume 2 O (translate z u) = 0 := by
  let hm := measurePreserving_add_right (volume : Measure Space3) z
  apply Lp.ext
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ O (translate z u),
    ae_restrict_of_ae (Lp.coeFn_compMeasurePreserving u hm),
    ae_restrict_of_ae (hm.quasiMeasurePreserving.ae hu), ae_restrict_mem hO,
    Lp.coeFn_zero V 2 (volume.restrict O)] with x hP hT hu' hx h0
  rw [hP, h0]
  change translate z u x = u (x + z) at hT
  rw [hT]
  apply hu'
  intro hy
  have h := hsep x hx (x + z) hy
  rw [add_sub_cancel_left] at h
  exact not_le_of_gt hz h

/-- The annular flight on physical Lebesgue `L²`, represented as a
Bochner integral of spatial translations. -/
def annularFlight (χ : 𝓢(ℝ, ℂ)) (K t : ℝ) (u : Spatial V) : Spatial V :=
  ∫ z, annularKernel χ K t z • translate z u

/-- A separated interior-to-exterior convolution bound on Lebesgue
spatial `L²`, including Hilbert-valued spectator variables.
Translation by (z) acts by (u(x+z)), so the kernel uses the forward
Fourier convention. -/
theorem annularKernel_separatedL2 (χ : 𝓢(ℝ, ℂ)) {α β ρ : ℝ}
    (hα : 0 < α) (hχ : support χ ⊆ Icc α β) (hρ : 0 < ρ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K t : ℝ), 1 ≤ K → |t| ≤ ρ / 2 →
      ∀ (I O : Set Space3) (_hO : MeasurableSet O),
        (∀ x ∈ O, ∀ y ∈ I, ρ ≤ ‖y - x‖) → ∀ u : Spatial V,
          (∀ᵐ x ∂volume, x ∉ I → u x = 0) →
          ‖LpToLpRestrictCLM Space3 V ℂ volume 2 O (annularFlight χ K t u)‖ ≤
            C * (K ^ N)⁻¹ * ‖u‖ := by
  obtain ⟨C, hC, hb⟩ := annularKernel_exteriorL1 χ hα hχ hρ N
  refine ⟨C, hC, ?_⟩
  intro K t hK ht I O hO hsep u hu
  obtain ⟨hi, hb⟩ := hb K t hK ht
  let S : Set Space3 := {z | ρ ≤ ‖z‖}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  have hf := annularKernel_integrable χ hα hχ hK t
  have hnorm (z : Space3) : ‖translate z u‖ = ‖u‖ :=
    (Lp.compMeasurePreservingₗᵢ ℂ (· + z) (measurePreserving_add_right volume z)).norm_map u
  have hg : Integrable (fun z => annularKernel χ K t z • translate z u) := by
    apply (hf.norm.mul_const ‖u‖).mono'
      (hf.aestronglyMeasurable.smul (continuous_translate u).aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      change ‖annularKernel χ K t z • translate z u‖ ≤ _
      rw [norm_smul, hnorm]
  let P := LpToLpRestrictCLM Space3 V ℂ volume 2 O
  have hc : Integrable (fun z => P (annularKernel χ K t z • translate z u)) :=
    P.integrable_comp hg
  change ‖P (∫ z, annularKernel χ K t z • translate z u)‖ ≤ _
  rw [← P.integral_comp_comm hg, ← setIntegral_univ]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ S)
    (fun z hz => by
      rw [map_smul, show P (translate z u) = 0 from
        restrict_translate_zero hO hsep hu (lt_of_not_ge hz.2), smul_zero])]
  calc
    _ ≤ ∫ z in S, ‖P (annularKernel χ K t z • translate z u)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z in S, ‖annularKernel χ K t z‖ * ‖u‖ := by
      refine integral_mono hc.norm.integrableOn (hi.norm.mul_const _) (fun z => ?_)
      exact (norm_Lp_toLp_restrict_le O _).trans_eq (by rw [norm_smul, hnorm])
    _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end SpatialL2

/-- When each lifted leg and each localized leg is a contraction on the
same ordered sector, replacing every leg costs at most the occupation
number times the per-leg error. Composition is ordered and the estimate
does not require the leg operators to commute. -/
theorem ordered_flight_telescope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (legs : List ((E →L[ℂ] E) × (E →L[ℂ] E))) {ε : ℝ}
    (h : ∀ leg ∈ legs, ‖leg.1‖ ≤ 1 ∧ ‖leg.2‖ ≤ 1 ∧ ‖leg.1 - leg.2‖ ≤ ε) :
    ‖(legs.map Prod.fst).prod - (legs.map Prod.snd).prod‖ ≤ legs.length * ε := by
  have hprod : ∀ (L : List (E →L[ℂ] E)), (∀ A ∈ L, ‖A‖ ≤ 1) → ‖L.prod‖ ≤ 1 := by
    intro L
    induction L with
    | nil =>
        intro _
        exact ContinuousLinearMap.norm_id_le
    | cons A L ih =>
        intro hh
        rw [List.prod_cons]
        have hA := hh A (List.mem_cons_self ..)
        have hL := ih (fun B hB => hh B (List.mem_cons_of_mem _ hB))
        calc
          _ ≤ ‖A‖ * ‖L.prod‖ := norm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hA hL (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
  induction legs with
  | nil => simp
  | cons a tail ih =>
      obtain ⟨hA, _, hab⟩ := h a (List.mem_cons_self ..)
      have hh (leg) (hm : leg ∈ tail) := h leg (List.mem_cons_of_mem _ hm)
      let U := (tail.map Prod.fst).prod
      let W := (tail.map Prod.snd).prod
      have hW : ‖W‖ ≤ 1 := hprod _ (fun B hB => by
        obtain ⟨leg, hleg, rfl⟩ := List.mem_map.mp hB
        exact (hh leg hleg).2.1)
      have he : a.1 * U - a.2 * W = a.1 * (U - W) + (a.1 - a.2) * W := by
        rw [mul_sub, sub_mul, sub_add_sub_cancel]
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      change ‖a.1 * U - a.2 * W‖ ≤ _
      rw [he, add_mul, one_mul]
      calc
        _ ≤ ‖a.1‖ * ‖U - W‖ + ‖a.1 - a.2‖ * ‖W‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ _ := by
          apply add_le_add
          · have hh' := mul_le_mul_of_nonneg_right hA (norm_nonneg (U - W))
            rw [one_mul] at hh'
            exact hh'.trans (ih hh)
          · have hh' := mul_le_mul_of_nonneg_left hW (norm_nonneg (a.1 - a.2))
            rw [mul_one] at hh'
            exact hh'.trans hab

/-- Polynomial occupation preserves rapid decay when the per-leg
estimate is used at order `N + d` for an occupation cost of degree `d`. -/
theorem ordered_flight_polynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (legs : List ((E →L[ℂ] E) × (E →L[ℂ] E))) {K A C : ℝ} (hK : 0 < K)
    (d N : ℕ) (hcount : (legs.length : ℝ) ≤ A * K ^ d) (hC : 0 ≤ C)
    (h : ∀ leg ∈ legs, ‖leg.1‖ ≤ 1 ∧ ‖leg.2‖ ≤ 1 ∧
      ‖leg.1 - leg.2‖ ≤ C * (K ^ (N + d))⁻¹) :
    ‖(legs.map Prod.fst).prod - (legs.map Prod.snd).prod‖ ≤ A * C * (K ^ N)⁻¹ := by
  apply (ordered_flight_telescope legs h).trans
  calc
    _ ≤ (A * K ^ d) * (C * (K ^ (N + d))⁻¹) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = A * C * ((K ^ d) * (K ^ d)⁻¹) * (K ^ N)⁻¹ := by
      rw [pow_add, mul_inv]
      ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hK.ne'), mul_one]

end Kernel

end QG.Scalar.Binding.PressureFillingShortFlight
