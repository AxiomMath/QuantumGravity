import QG.Scalar.Measurements.Stations.Ward.StationWardAdvanced
import QG.Scalar.Measurements.Stations.Ward.StationWardPolarFlux
import QG.Scalar.Measurements.Stations.Ward.StationWardPolar
import QG.Scalar.Measurements.Stations.Rays.StationPolarPairing
import QG.Scalar.Measurements.Stations.Ward.StationWardMoveList

/-! The signed flux of a coupled column on the marked Ward cone. -/

noncomputable section

open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

open private stationWardMove_integralSum from QG.Scalar.Measurements.Stations.Ward.StationWardMoveList

theorem StationWardAdvanced.columnFlux {u v : QuotientPoint → ℝ}
    {C : StationRankCone D B θ u v H} {h T : ℝ} {f : ModeIndex → QuotientPoint → ℝ}
    (Y : StationWardAdvanced C h f) (ht : 0 < T) (htb : T < b) (hh : h < b)
    (m : StationPolarIndex) {Z : QuotientPoint → Duo} {g : ModeIndex → QuotientPoint → ℝ}
    (hz : ∀ q : QuotientPoint, 0 ≤ q.1 → q.1+q.2 ≤ b → 0 < q.2 →
      ContDiffAt ℝ 2 Z q ∧
      stationPolarOperator (stationPolarConnection C.P (D.bondi θ b) m.eigen)
        (stationPolarPotential C.P (D.bondi θ b) m.eigen) Z q =
          fun i => g (seedMasterHighPair m.1.property m.2 i) q)
    (az : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 1 Z (t,0) ∧ Z (t,0) = 0)
    (hf : ∀ j, ContDiff ℝ 1 (f j)) (hg : ∀ j, ContDiff ℝ 1 (g j))
    (hs : ∀ j, ∀ p ∈ tsupport (f j) ∪ tsupport (g j),
      0 < p.1 ∧ p.1 < T ∧ 0 < p.2 ∧ p.1+p.2 < b) :
    let j := seedMasterHighPair m.1.property m.2
    stationPolarAdvancedForm b (stationPolarConnection C.P (D.bondi θ b) m.eigen)
      (Y.polar m) Z =
      ∑ i, ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b,
        Y.polar m (t,r) i * g (j i) (t,r) - Z (t,r) i * f (j i) (t,r) := by
  intro j
  let A := stationPolarConnection C.P (D.bondi θ b) m.eigen
  let V := stationPolarPotential C.P (D.bondi θ b) m.eigen
  let fCol (q : QuotientPoint) : Duo := fun i => f (j i) q
  let gCol (q : QuotientPoint) : Duo := fun i => g (j i) q
  obtain ⟨hY, ay, future⟩ := Y.coupled m
  obtain ⟨M, _, hBound⟩ := C.chart.polarBounds hχ C.hz
  have hm : 2 < m.eigen := (by norm_num : (2:ℝ) < 6).trans_le m.six
  have hConn (q : QuotientPoint) (ht₀ : 0 ≤ q.1) (hq : q.1+q.2 ≤ b) (hr : 0 < q.2) :
      ContDiffAt ℝ 1 A q ∧ ‖A q‖ ≤ M/m.eigen ∧ (A q)ᵀ = -A q ∧
        V q - (V q)ᵀ = (2:ℝ) • fderiv ℝ A q (-1,1) := by
    obtain ⟨_, hSkew, hSym⟩ := C.chart.polarSymmetry hχ C.hz hm ht₀ hq hr
    exact ⟨C.chart.polarConnectionRegular hχ C.hz hm ht₀ hq hr,
      (hBound m.eigen m.six q ht₀ hq hr).1, hSkew, hSym⟩
  have hColumnOff {F : ModeIndex → QuotientPoint → ℝ} {q : QuotientPoint}
      (hq : ∀ i, q ∉ tsupport (F (j i))) : q ∉ tsupport (fun p i => F (j i) p) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have hZero (i : Fin 2) : ∀ᶠ p in 𝓝 q, F (j i) p = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (hq i)
    filter_upwards [eventually_all.mpr hZero] with p hp
    exact funext hp
  have hSupport (q : QuotientPoint) (hq : q ∈ tsupport fCol ∪ tsupport gCol) :
      0 < q.1 ∧ q.1 < T ∧ 0 < q.2 ∧ q.1+q.2 < b := by
    by_contra hNot
    have hOff (i : Fin 2) : q ∉ tsupport (f (j i)) ∪ tsupport (g (j i)) :=
      fun hi => hNot (hs (j i) q hi)
    exact hq.elim (hColumnOff fun i hi => hOff i (Or.inl hi))
      (hColumnOff fun i hi => hOff i (Or.inr hi))
  have hFlux := stationWardPolarFlux (A := A) (V := V) (Y := Y.polar m) (Z := Z)
    (f := fCol) (g := gCol) ht htb hh hConn hY hz ay az future
    (contDiff_pi.mpr fun i => hf (j i)) (contDiff_pi.mpr fun i => hg (j i)) hSupport
  let density (i : Fin 2) (q : QuotientPoint) :=
    Y.polar m q i * g (j i) q - Z q i * f (j i) q
  have hDensity (i : Fin 2) : Continuous (density i) := by
    refine (show ContDiff ℝ 1 (density i) from ?_).continuous
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ tsupport (f (j i)) ∪ tsupport (g (j i))
    · obtain ⟨ht₀, _, hr, hbq⟩ := hs (j i) q hq
      have hYi := ((contDiffAt_pi.mp (hY q ht₀.le hbq.le hr).1) i).of_le
        (show (1 : ℕ∞ω) ≤ 2 by norm_num)
      have hZi := ((contDiffAt_pi.mp (hz q ht₀.le hbq.le hr).1) i).of_le
        (show (1 : ℕ∞ω) ≤ 2 by norm_num)
      exact (hYi.mul (hg (j i)).contDiffAt).sub (hZi.mul (hf (j i)).contDiffAt)
    · have hNear : (tsupport (f (j i)) ∪ tsupport (g (j i)))ᶜ ∈ 𝓝 q :=
        ((isClosed_tsupport (f (j i))).union (isClosed_tsupport (g (j i)))).isOpen_compl.mem_nhds hq
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hNear] with r hr
      have hfOff : r ∉ tsupport (f (j i)) := fun h => hr (Or.inl h)
      have hgOff : r ∉ tsupport (g (j i)) := fun h => hr (Or.inr h)
      simp only [density, image_eq_zero_of_notMem_tsupport hfOff,
        image_eq_zero_of_notMem_tsupport hgOff, mul_zero, sub_self]
  have hSum (q : QuotientPoint) :
      Y.polar m q ⬝ᵥ gCol q - Z q ⬝ᵥ fCol q = ∑ i, density i q := by
    simp only [dotProduct, density, Finset.sum_sub_distrib, fCol, gCol]
  calc
    _ = ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b, Y.polar m (t,r) ⬝ᵥ gCol (t,r) - Z (t,r) ⬝ᵥ fCol (t,r) :=
      hFlux
    _ = ∫ t in (0:ℝ)..T, ∫ r in (0:ℝ)..b, ∑ i, density i (t,r) := by simp only [hSum]
    _ = _ := stationWardMove_integralSum ht (ht.trans htb) fun i => (hDensity i).continuousOn

end QG.Scalar.Measurements.Stations
