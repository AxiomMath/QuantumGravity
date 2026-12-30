import QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedTableSpectrum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.SpectralSeparation
import QG.Recognition.Generators
import QG.ScalarModel.Realization
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Narrow price transfer from a rapid generator comparison on the fixed
part of a bounded price band. The two tails use a gap on the actual resolutions. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open QG.ScalarModel QG.Recognition QG.Spectral
open scoped Topology

namespace QG.Scalar.Binding

variable {H K : Hilbert} {c : Constants}

private def priceScaleSpectrum (A : Spectrum H) (k : ℝ) : Spectrum H :=
  (marginal A (q := fun e => k * e) (measurable_const.mul measurable_id)).spectral

private theorem priceScaleSpectrum_graph (A : Spectrum H) {k : ℝ} (hk : k ≠ 0)
    (v w : H.E) :
    Graph (priceScaleSpectrum A k).operator v ((k : ℂ) • w) ↔ Graph A.operator v w :=
  (marginalGraph A (measurable_const.mul measurable_id) freqMeas v _).trans
    (scaledGraph A hk v w)

private theorem priceMass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

/-- The true generator in mass units, on the true spectral coordinates. -/
def normalizedTrueEnergy (x : Realized c) : Spectrum x.H :=
  priceScaleSpectrum x.D.energy c.mass⁻¹

/-- The normalized graph has exactly the original domain and rescales its output. -/
theorem normalizedTrueEnergy_graph (x : Realized c) (v y : x.H.E) :
    Graph (normalizedTrueEnergy x).operator v ((c.mass⁻¹ : ℝ) • y) ↔
      Graph x.D.energy.operator v y := by
  rw [← Complex.coe_smul]
  exact priceScaleSpectrum_graph _ (inv_ne_zero (priceMass_pos c).ne') _ _

/-- A closed interval in normalized coordinates gives the actual physical energy cut. -/
theorem normalizedTrueEnergy_Icc (x : Realized c) (s t : ℝ) :
    (normalizedTrueEnergy x).P (Icc s t) = x.D.energy.P (Icc (c.mass * s) (c.mass * t)) := by
  change x.D.energy.P ((fun e : ℝ => c.mass⁻¹ * e) ⁻¹' Icc s t) = _
  congr 1
  ext e
  change (s ≤ c.mass⁻¹ * e ∧ c.mass⁻¹ * e ≤ t) ↔ (c.mass * s ≤ e ∧ e ≤ c.mass * t)
  rw [← div_eq_inv_mul]
  simp only [le_div_iff₀ (priceMass_pos c), div_le_iff₀ (priceMass_pos c), mul_comm c.mass]

/-- The physical comparison on each fixed price band, including membership
in the true generator's full domain. The error constants are uniform in the
band parameter and in its fixed input vector. -/
def RapidFixedPriceGraph (x : Realized c) (fixed : Op x.H) (compressed : Spectrum x.H) : Prop :=
  ∀ N > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ m : ℝ in atTop, ∀ v w : x.H.E,
    fixed v = v → compressed.P (Icc (m/2) (2*m)) v = v → Graph compressed.operator v w →
    ∃ y, Graph (normalizedTrueEnergy x).operator (x.J v) y ∧
      ‖y - x.J w‖ ≤ C * m^(-N) * ‖v‖

/-- The comparison premise expressed directly with the physical true graph
at `x.J v` and the true output divided by the mass scale. -/
theorem rapidFixedPriceGraph_iff_physical (x : Realized c) (fixed : Op x.H)
    (compressed : Spectrum x.H) :
    RapidFixedPriceGraph x fixed compressed ↔
      ∀ N > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ m : ℝ in atTop, ∀ v w : x.H.E,
        fixed v = v → compressed.P (Icc (m/2) (2*m)) v = v → Graph compressed.operator v w →
        ∃ y, Graph x.D.energy.operator (x.J v) y ∧
          ‖(c.mass⁻¹ : ℝ) • y - x.J w‖ ≤ C * m^(-N) * ‖v‖ := by
  constructor
  · intro rapid N hN
    obtain ⟨C, hC, h⟩ := rapid N hN
    refine ⟨C, hC, h.mono fun m hm v w hv hp hw => ?_⟩
    obtain ⟨z, hz, hn⟩ := hm v w hv hp hw
    have he : (c.mass⁻¹ : ℝ) • (c.mass • z) = z := inv_smul_smul₀ (priceMass_pos c).ne' z
    refine ⟨c.mass • z, (normalizedTrueEnergy_graph x _ _).mp ?_, ?_⟩
    · simpa only [he] using hz
    · simpa only [he] using hn
  · intro rapid N hN
    obtain ⟨C, hC, h⟩ := rapid N hN
    refine ⟨C, hC, h.mono fun m hm v w hv hp hw => ?_⟩
    obtain ⟨y, hy, hn⟩ := hm v w hv hp hw
    exact ⟨(c.mass⁻¹ : ℝ) • y, (normalizedTrueEnergy_graph x _ _).mpr hy, hn⟩

private theorem spectral_separation_lower (A : Spectrum K) (B : Spectrum H) (U D : Between H K)
    (defect : ∀ v w, Graph B.operator v w → Graph A.operator (U v) (U w + D v))
    {a b : ℝ} (hab : a < b) :
    ‖(A.P (Iic a)).comp (U.comp (B.P (Ici b)))‖ ≤ ‖D‖ / (b - a) := by
  let A' := priceScaleSpectrum A (-1)
  let B' := priceScaleSpectrum B (-1)
  have hneg {L : Hilbert} (S : Spectrum L) (v w : L.E) :
      Graph (priceScaleSpectrum S (-1)).operator v (-w) ↔ Graph S.operator v w := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
      priceScaleSpectrum_graph S (by norm_num : (-1 : ℝ) ≠ 0) v w
  have hdef : ∀ v w, Graph B'.operator v w → Graph A'.operator (U v) (U w + (-D) v) := by
    intro v w hw
    have hv : Graph B.operator v (-w) := (hneg B v (-w)).mp (by simpa only [neg_neg] using hw)
    have h := (hneg A (U v) (U (-w) + D v)).mpr (defect v (-w) hv)
    simpa only [map_neg, neg_apply, neg_add_rev, neg_neg, add_comm] using h
  have hlow : A'.P (Ici (-a)) = A.P (Iic a) := by
    change A.P ((fun e : ℝ => (-1) * e) ⁻¹' Ici (-a)) = _
    congr 1
    ext e
    simp
  have hhigh : B'.P (Iic (-b)) = B.P (Ici b) := by
    change B.P ((fun e : ℝ => (-1) * e) ⁻¹' Iic (-b)) = _
    congr 1
    ext e
    simp
  simpa only [hlow, hhigh, norm_neg, neg_sub_neg] using
    spectral_separation A' B' U (-D) hdef (neg_lt_neg hab)

private theorem projection_fixes_of_subset (A : Spectrum H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T) {v : H.E}
    (hv : A.P S v = v) : A.P T v = v := by
  have he := A.inter T S hT hS
  rw [inter_eq_right.mpr hST] at he
  calc
    A.P T v = A.P T (A.P S v) := congrArg (A.P T) hv.symm
    _ = A.P S v := (congrArg (fun T : Op H => T v) he).symm
    _ = v := hv

private theorem projection_norm_le_of_subset (A : Spectrum H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T) (v : H.E) :
    ‖A.P S v‖ ≤ ‖A.P T v‖ := by
  have he := A.inter S T hS hT
  rw [inter_eq_left.mpr hST] at he
  rw [congrArg (fun P : Op H => P v) he]
  exact (fromSpectral A).toEvents.contract hS (A.P T v)

private theorem priceBounded_add (A : Spectrum H) {f g : ℝ → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v : H.E) :
    A.bounded (f + g) v = A.bounded f v + A.bounded g v :=
  graphUnique (graphBounded A (bbAdd hf hg) v)
    (graphAdd hf.1 hg.1 (graphBounded A hf v) (graphBounded A hg v))

private theorem closedCut_sub (A : Spectrum H) {s t : ℝ} (hst : s ≤ t) (v : H.E) :
    v - A.P (Icc s t) v = A.P (Iio s) v + A.P (Ioi t) v := by
  have he : (1 : ℝ → ℂ) = ind (Icc s t) + (ind (Iio s) + ind (Ioi t)) := by
    funext e
    by_cases hleft : e < s
    · simp [ind, hleft, not_le.mpr hleft, not_lt.mpr (hleft.le.trans hst)]
    · by_cases hright : t < e
      · simp [ind, hleft, hright, not_le.mpr hright]
      · simp [ind, hleft, hright, le_of_not_gt hleft, le_of_not_gt hright]
  have hf := congrArg (fun f : ℝ → ℂ => A.bounded f v) he
  rw [boundedOne A v, priceBounded_add A (indBB measurableSet_Icc)
    (bbAdd (indBB measurableSet_Iio) (indBB measurableSet_Ioi)),
    priceBounded_add A (indBB measurableSet_Iio) (indBB measurableSet_Ioi),
    boundedInd A measurableSet_Icc, boundedInd A measurableSet_Iio, boundedInd A measurableSet_Ioi] at hf
  calc
    _ = (A.P (Icc s t) v + (A.P (Iio s) v + A.P (Ioi t) v)) - A.P (Icc s t) v :=
      congrArg (fun w => w - A.P (Icc s t) v) hf
    _ = _ := by abel

/-- A bounded intertwining defect transfers a closed spectral window into the
widened window, with a norm loss bounded by twice the defect divided by the gap. -/
theorem narrowWindow_of_graphDefect (A : Spectrum K) (B : Spectrum H) (U D : Between H K)
    (defect : ∀ v w, Graph B.operator v w → Graph A.operator (U v) (U w + D v))
    {s t a : ℝ} (hst : s ≤ t) (ha : 0 < a) {v : H.E} (hv : B.P (Icc s t) v = v) :
    ‖U v - A.P (Icc (s-a) (t+a)) (U v)‖ ≤ (2 * ‖D‖ / a) * ‖v‖ := by
  have hlowFix := projection_fixes_of_subset B measurableSet_Icc measurableSet_Ici
    (show Icc s t ⊆ Ici s from fun _ he => he.1) hv
  have hhighFix := projection_fixes_of_subset B measurableSet_Icc measurableSet_Iic
    (show Icc s t ⊆ Iic t from fun _ he => he.2) hv
  have hlow := spectral_separation_lower A B U D defect (show s-a < s by linarith)
  have hhigh := spectral_separation A B U D defect (show t < t+a by linarith)
  rw [show s - (s-a) = a by ring] at hlow
  rw [show t+a-t = a by ring] at hhigh
  have hlow' : ‖A.P (Iic (s-a)) (U v)‖ ≤ (‖D‖ / a) * ‖v‖ := by
    simpa only [comp_apply, hlowFix] using
      (((A.P (Iic (s-a))).comp (U.comp (B.P (Ici s)))).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hlow (norm_nonneg v))
  have hhigh' : ‖A.P (Ici (t+a)) (U v)‖ ≤ (‖D‖ / a) * ‖v‖ := by
    simpa only [comp_apply, hhighFix] using
      (((A.P (Ici (t+a))).comp (U.comp (B.P (Iic t)))).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hhigh (norm_nonneg v))
  rw [closedCut_sub A (show s-a ≤ t+a by linarith)]
  refine (norm_add_le _ _).trans ?_
  calc
    _ ≤ (‖D‖ / a) * ‖v‖ + (‖D‖ / a) * ‖v‖ := add_le_add
      ((projection_norm_le_of_subset A measurableSet_Iio measurableSet_Iic
        (show Iio (s-a) ⊆ Iic (s-a) from fun e he => show e ≤ s-a from
          le_of_lt (show e < s-a from he)) _).trans hlow')
      ((projection_norm_le_of_subset A measurableSet_Ioi measurableSet_Ici
        (show Ioi (t+a) ⊆ Ici (t+a) from fun e he => show t+a ≤ e from
          le_of_lt (show t+a < e from he)) _).trans hhigh')
    _ = _ := by ring

private theorem windowGraph_exists (B : Spectrum H) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u)
    (v : H.E) : ∃ w, Graph B.operator (B.P (Icc l u) v) w := by
  let S := Icc l u
  have hS : MeasurableSet S := measurableSet_Icc
  have hbb : IsBoundedBorel (freq * ind S) := by
    refine ⟨freqMeas.mul (indBB hS).1, u, fun e => ?_⟩
    by_cases he : e ∈ S
    · simpa [freq, ind, he, Real.norm_of_nonneg (hl.trans he.1)] using he.2
    · simpa [ind, he] using hl.trans hlu
  refine ⟨B.bounded (freq * ind S) v, ?_⟩
  change Graph (B.mult freq) (B.P S v) _
  simpa only [boundedInd B hS] using multOnBounded B freqMeas (indBB hS) hbb v

private theorem fixedBandDefect (x : Realized c) (R : Op x.H) (B : Spectrum x.H)
    (hR : IsStarProjection R) (commutes : ∀ S, MeasurableSet S → Commute R (B.P S))
    {m δ : ℝ} (hm : 1 ≤ m) (hδ : 0 ≤ δ)
    (compare : ∀ v w : x.H.E, R v = v → B.P (Icc (m/2) (2*m)) v = v →
      Graph B.operator v w → ∃ y, Graph (normalizedTrueEnergy x).operator (x.J v) y ∧
        ‖y - x.J w‖ ≤ δ * ‖v‖) :
    let L := R * B.P (Icc (m/2) (2*m))
    let U := unitaryOp x.J * L
    ∃ D : Op x.H, ‖D‖ ≤ δ ∧ ∀ v w, Graph B.operator v w →
      Graph (normalizedTrueEnergy x).operator (U v) (U w + D v) := by
  let S := Icc (m/2) (2*m)
  let L := R * B.P S
  let U := unitaryOp x.J * L
  let A := normalizedTrueEnergy x
  have hS : MeasurableSet S := measurableSet_Icc
  have reduces {v w : x.H.E} (h : Graph B.operator v w) :
      Graph B.operator (R v) (R w) :=
    FixedTableSpectrum.graph_project B R hR.isIdempotentElem commutes h
  have hdomB (v : x.H.E) : L v ∈ B.operator.domain := by
    obtain ⟨w, hw⟩ := windowGraph_exists B (show 0 ≤ m/2 by linarith)
      (show m/2 ≤ 2*m by linarith) v
    exact (reduces hw).choose
  have hfixed (v : x.H.E) : R (L v) = L v := by
    change ((R * R) * B.P S) v = _
    rw [hR.isIdempotentElem]
  have hprice (v : x.H.E) : B.P S (L v) = L v := by
    change (B.P S * R * B.P S) v = _
    rw [← (commutes S hS).eq, mul_assoc, ← B.inter _ _ hS hS, inter_self]
  let F : x.H.E →ₗ[ℂ] x.H.E := B.operator.toFun.comp (L.toLinearMap.codRestrict _ hdomB)
  have hF (v : x.H.E) : Graph B.operator (L v) (F v) := ⟨hdomB v, rfl⟩
  have hdomA (v : x.H.E) : U v ∈ A.operator.domain :=
    (compare (L v) (F v) (hfixed v) (hprice v) (hF v)).choose_spec.1.choose
  let G : x.H.E →ₗ[ℂ] x.H.E := A.operator.toFun.comp (U.toLinearMap.codRestrict _ hdomA)
  have hG (v : x.H.E) : Graph A.operator (U v) (G v) := ⟨hdomA v, rfl⟩
  let difference := G - (unitaryOp x.J).toLinearMap.comp F
  have hnorm (v : x.H.E) : ‖difference v‖ ≤ δ * ‖v‖ := by
    obtain ⟨y, hy, hn⟩ := compare (L v) (F v) (hfixed v) (hprice v) (hF v)
    have he : G v = y := graphUnique (hG v) hy
    change ‖G v - x.J (F v)‖ ≤ δ * ‖v‖
    rw [he]
    refine hn.trans (mul_le_mul_of_nonneg_left ?_ hδ)
    calc
      ‖L v‖ ≤ ‖B.P S v‖ := (R.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hR.norm_le (norm_nonneg _)).trans_eq (one_mul _))
      _ ≤ ‖v‖ := (fromSpectral B).toEvents.contract hS v
  let D := difference.mkContinuous δ hnorm
  change ∃ D : Op x.H, ‖D‖ ≤ δ ∧ ∀ v w, Graph B.operator v w →
    Graph A.operator (U v) (U w + D v)
  refine ⟨D, opNorm_le_bound D hδ hnorm, fun v w hw => ?_⟩
  have hLGraph : Graph B.operator (L v) (L w) := reduces (projectionGraph hS freqMeas hw)
  have he := graphUnique (hF v) hLGraph
  change Graph A.operator (U v) (x.J (L w) + (G v - x.J (F v)))
  rw [he, show x.J (L w) + (G v - x.J (L w)) = G v by abel]
  exact hG v

/-- The narrow-price clause of `Body.Assignment`, with the actual widened
true cutoff. Only the rapid graph estimate is needed on the chosen fixed band. -/
theorem narrowPriceTransfer (x : Realized c) (fixed : Op x.H) (compressed : Spectrum x.H)
    (hfixed : IsStarProjection fixed)
    (commutes : ∀ S, MeasurableSet S → Commute fixed (compressed.P S))
    (rapid : RapidFixedPriceGraph x fixed compressed) :
    ∀ q > (0:ℝ), ∀ᶠ m in atTop,
    ∀ s ∈ Icc (m/2) (2*m), ∀ t ∈ Icc (m/2) (2*m), s ≤ t → ∀ v,
      fixed v = v → compressed.P (Icc s t) v = v →
      let u := x.J v
      let a := m^(-q)
      ‖u - x.D.energy.P (Icc (c.mass*(s-a)) (c.mass*(t+a))) u‖ ≤ a * ‖v‖ := by
  intro q hq
  obtain ⟨C, hC, hcompare⟩ := rapid (2*q + 1) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2*C), hcompare]
    with m hm hmC hcompare
  intro s hs t ht hst v hv hband
  let a := m^(-q)
  let δ := C * m^(-(2*q+1))
  let L := fixed * compressed.P (Icc (m/2) (2*m))
  let U := unitaryOp x.J * L
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have ha : 0 < a := Real.rpow_pos_of_pos hm0 _
  have hδ : 0 ≤ δ := mul_nonneg hC.le (Real.rpow_nonneg hm0.le _)
  obtain ⟨D, hD, hdef⟩ := fixedBandDefect x fixed compressed hfixed commutes hm hδ hcompare
  have hbound : 2 * ‖D‖ / a ≤ a := by
    apply (div_le_iff₀ ha).mpr
    have he : m^(-(2*q+1)) = a^2/m := by
      rw [show -(2*q+1) = (-q)+(-q)-1 by ring, Real.rpow_sub hm0, Real.rpow_add hm0,
        Real.rpow_one, pow_two]
    calc
      2 * ‖D‖ ≤ 2 * δ := mul_le_mul_of_nonneg_left hD (by norm_num)
      _ = (2*C) * (a^2/m) := by dsimp [δ]; rw [he]; ring
      _ ≤ m * (a^2/m) := mul_le_mul_of_nonneg_right hmC (by positivity)
      _ = a * a := by field_simp
  have hL : L v = v := by
    change fixed (compressed.P (Icc (m/2) (2*m)) v) = v
    rw [projection_fixes_of_subset compressed measurableSet_Icc measurableSet_Icc
      (show Icc s t ⊆ Icc (m/2) (2*m) from fun _ hz => ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩) hband, hv]
  have hU : U v = x.J v := by change x.J (L v) = _; rw [hL]
  have htransfer := narrowWindow_of_graphDefect (normalizedTrueEnergy x) compressed U D hdef hst ha hband
  rw [hU, normalizedTrueEnergy_Icc] at htransfer
  exact htransfer.trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg v))

end QG.Scalar.Binding
