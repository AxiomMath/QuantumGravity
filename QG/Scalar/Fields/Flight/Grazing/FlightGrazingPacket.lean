import QG.Scalar.Fields.Flight.Grazing.FlightGrazingGraph
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingTolerance
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingDifference
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPacketRow

/-! The literal chronological packet on the full signed flight. Only
order-zero symbol accuracy is used on the approximate flight. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096

private theorem grazing_triangle {u v w : Amp} (hu : Amplitude u)
    (hv : Amplitude v) (hw : Amplitude w) :
    normAmp (u-w) ≤ normAmp (v-u) + normAmp (v-w) := by
  rw [← ampLp_norm (amplitude_sub hu hw),← ampLp_norm (amplitude_sub hv hu),
    ← ampLp_norm (amplitude_sub hv hw),ampLp_sub hu hw,ampLp_sub hv hu,ampLp_sub hv hw,
    norm_sub_rev (ampLp v) (ampLp u)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private theorem grazing_small {x M : ℝ} (hM : 2 ≤ M) (hx : x^2 - 1 ≤ 1) :
    x ≤ M := by nlinarith

private theorem grazing_bound {u : Amp} : 0 ≤ normAmp u := Real.sqrt_nonneg _

private theorem grazing_close {z w u : Amp} (hz : X 2 z) (hw : X 2 w)
    (hu : Amplitude u) {a b : ℝ} (h₁ : normAmp (w-z) ≤ a) (h₂ : normAmp (w-u) ≤ b) :
    normAmp (z-u) ≤ a+b :=
  (grazing_triangle (amplitude_norm_of_X hz).1 (amplitude_norm_of_X hw).1 hu).trans
    (add_le_add h₁ h₂)

set_option maxHeartbeats 210000 in
private theorem grazing_velocity {c : Constants} {κ η e K M : ℝ} (hκ : 0 < κ)
    (hη : 0 < η) {g z w : Amp} (hz : X 2 z) (hw : X 2 w)
    (hg : Amplitude g) (hg₀ : Amplitude (toAmp c g)) (hg₁ : Amplitude (toEnergy c g))
    (hGrad : normAmp (w - z) ≤ K*(e*Real.sqrt κ))
    (hG : normAmp (w - (Complex.I * ↑(κ*c.hbar)) • toAmp c g) ≤ e*Real.sqrt κ)
    (hV : normAmp (vectorField z) ≤ K*(M*(Real.sqrt κ)^3))
    (hU : normAmp (toEnergy c g) ≤ (2*M)^2 * (M*Real.sqrt κ))
    (hCost : ∀ {x y b : ℝ}, 0 ≤ x → x ≤ K*(e*Real.sqrt κ)+e*Real.sqrt κ →
      y ≤ K*(M*(Real.sqrt κ)^3) → b ≤ (2*M)^2*(M*Real.sqrt κ) →
      (κ*c.hbar)⁻¹ * x * (κ⁻¹ * y + b) ≤ η^2) :
    normAmp (((κ⁻¹ : ℝ) : ℂ) • toAmp c (vectorField z) - g) ≤ η := by
  have hwg : Amplitude ((Complex.I * ↑(κ*c.hbar)) • toAmp c g) := amplitude_smul _ hg₀
  have hDiff := grazing_close (a := K*(e*Real.sqrt κ)) (b := e*Real.sqrt κ) hz hw hwg hGrad hG
  have hSquare := (flight_grazing_interpolation c hκ hz hg hg₀ hg₁).2
  have hTotal := hCost (x := normAmp (z - (Complex.I * ↑(κ*c.hbar)) • toAmp c g))
    (y := normAmp (vectorField z)) (b := normAmp (toEnergy c g)) grazing_bound hDiff hV hU
  exact le_of_sq_le_sq (hSquare.trans hTotal) hη.le

set_option maxHeartbeats 360000 in
private theorem grazing_date {c : Constants} {K M : ℝ} (hK : 0 ≤ K) (hM : 2 ≤ M) :
    ∃ R ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ e > (0:ℝ),
    ∀ (F : EinsteinFlow c) (y a Z v : Amp) {κ lam q ν : ℝ},
    0 < κ → 0 < lam → Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M →
    |q| ≤ M → |ν| ≤ M →
    let l := Real.sqrt κ
    let G := gradientRate F y a
    Amplitude (toAmp c Z) → Amplitude (toAmp c v) →
    normAmp (toAmp c v - toAmp c Z) ≤ K * e →
    normAmp (G v - G Z) ≤ K*(e*l) →
    normAmp (vectorField (G Z)) ≤ K*(M*l^3) →
    ∀ {u : Amp}, Amplitude u → Amplitude (toAmp c u) → Amplitude (toEnergy c u) →
    normAmp (toEnergy c u) ≤ M*l → |(normAmp u)^2-1| ≤ e →
    |(pairAmp u (realMate u)).re| ≤ e →
    normAmp (toAmp c v - ordinaryPacket lam u) ≤ e →
    normAmp (G v - flightGrazingFrozen c κ lam q ν u) ≤ e*l →
    PilotGrazingPacket F y a Z κ q R η := by
  have hM₁ : 1 ≤ M := by linarith
  have hM₀ := zero_le_one.trans hM₁
  let R := (2*M)^2*M
  have hTwo : 1 ≤ 2*M := by linarith
  have hR₁ : 2*M*M ≤ R := mul_le_mul_of_nonneg_right (le_self_pow₀ hTwo (by decide)) hM₀
  have hR : M ≤ R := (le_mul_of_one_le_left hM₀ hTwo).trans hR₁
  refine ⟨R,hM₁.trans hR,?_⟩
  intro η hη
  obtain ⟨e,he,hLow,hHigh⟩ := flight_grazing_tolerance c hK hM₀ hη
  refine ⟨e,he.1,?_⟩
  intro F y a Z v κ lam q ν hκ hlam hl hi hq hν
  dsimp only
  intro hZ hv hErr hGrad hV
    u hu hu₀ hu₁ hU hUnit hMate hP hG
  obtain ⟨hp,hp',hgu,hgu',hg₀,_,hg₁,hg₁'⟩ := flight_grazing_weight c hu hu₀ hu₁ hl hi hq hν
  have hSmall := he.2.trans (min_le_left ..)
  have hUnit' : normAmp u ≤ M := by
    have h₂ := (abs_le.mp (hUnit.trans (he.2.trans (min_le_right ..)))).2
    exact grazing_small hM h₂
  have hG₂ : X 2 (gradientRate F y a Z) := F.gradient.jet_X y ![a,Z]
  have hGv : X 2 (gradientRate F y a v) := F.gradient.jet_X y ![a,v]
  refine ⟨hZ,amplitude_velocity c hG₂,lam,hlam,ν,u,hu,hq.trans hR,hν.trans hR,
    (hp'.trans (mul_le_mul_of_nonneg_left hUnit' (by positivity))).trans hR₁,
    hgu'.trans (mul_le_mul_of_nonneg_left hUnit' (sq_nonneg _)),?_,?_,
    hUnit.trans hSmall,hMate.trans hSmall⟩
  · exact (grazing_triangle hZ hv hp).trans ((add_le_add hErr hP).trans hLow)
  rw [flightGrazingFrozen] at hG
  exact grazing_velocity hκ hη hG₂ hGv hgu hg₀ hg₁ hGrad hG hV
    (hg₁'.trans (mul_le_mul_of_nonneg_left hU (sq_nonneg _))) (hHigh hκ)

/-- For any required row tolerance choose a single error allowance, before
the date and the frequency. The three small errors are the forcing in the
two norms, the ordinary packet comparison and the frozen physical Hessian
derivative on the approximate orbit. -/
theorem flight_grazing_packet {c : Constants} (F : EinsteinFlow c) :
    ∃ r > (0:ℝ), ∀ {d A δ T M : ℝ}, ∀ (_W : F.TangentWindow d A),
    δ ∈ Ioc 0 d → δ < r → 0 < T → 4*T < F.time/δ → 2 ≤ M →
    ∃ R ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ e > (0:ℝ),
    ∀ {z f : Amp}, SmoothEnergy z → xNorm 6 z ≤ δ →
    (∀ s, |s| ≤ T → xNorm 6 (F.flow z s) ≤ δ) → AmpCore c f →
    ∀ {v b : ℝ → Amp}, (∀ s, |s| < T → AmpCore c (v s)) →
    (∀ s, |s| < T → AmpCore c (b s)) →
    (∀ m, ContinuousOn (coordinates m ∘ b) (Ioo (-T) T)) →
    (∀ s, |s| < T → ∀ m, HasDerivAt (coordinates m ∘ v)
      (coordinates m (vectorField (F.gradient.linearization (F.flow z s) (v s))) +
        coordinates m (b s)) s) →
    ∀ {t : ℝ}, |t| < T/2 → ∀ {a : Amp}, SmoothEnergy a → xNorm 3 a ≤ M →
    ∀ {κ lam q ν : ℝ}, 0 < κ → 0 < lam → Real.sqrt lam ≤ M → (Real.sqrt lam)⁻¹ ≤ M →
      |q| ≤ M → |ν| ≤ M →
    let l := Real.sqrt κ
    xNorm 1 f ≤ M*l^3 →
    normAmp (toAmp c (v 0 - f)) ≤ e → normAmp (v 0 - f) ≤ e*l →
    (∀ s ∈ uIcc 0 t, normAmp (toAmp c (b s)) ≤ e ∧ normAmp (b s) ≤ e*l) →
    ∀ {u : Amp}, Amplitude u → Amplitude (toAmp c u) → Amplitude (toEnergy c u) →
    normAmp (toEnergy c u) ≤ M*l → |(normAmp u)^2-1| ≤ e →
    |(pairAmp u (realMate u)).re| ≤ e →
    normAmp (toAmp c (v t) - ordinaryPacket lam u) ≤ e →
    normAmp (gradientRate F (F.flow z t) a (v t) - flightGrazingFrozen c κ lam q ν u) ≤ e*l →
      PilotGrazingPacket F (F.flow z t) a (energyFlight F z 0 t f) κ q R η := by
  obtain ⟨r,hr,hGraph⟩ := flight_grazing_graph F
  refine ⟨r,hr,?_⟩
  intro d A δ T M W hδ hδr hT hTime hM
  obtain ⟨K,hK,h⟩ := hGraph W hδ hδr hT hTime (by linarith : 0 ≤ M)
  obtain ⟨R,hR,hRow⟩ := grazing_date (c := c) hK hM
  refine ⟨R,hR,?_⟩
  intro η hη
  obtain ⟨e,he,hDate⟩ := hRow η hη
  refine ⟨e,he,?_⟩
  intro z f hz hb hg hf v b hv hB hc hd t ht a ha ha₃ κ lam q ν hκ hlam hl hi hq hν
    l hX hi₀ hi₁ hForce
  have ht' := ht.trans_le (half_le_self hT.le)
  obtain ⟨hZ,hErr,_,hGrad,hV⟩ := h hz hb hg hf hv hB hc hd ht ha ha₃ hi₀ hi₁ hForce
  intro u
  exact hDate F (F.flow z t) a (energyFlight F z 0 t f) (v t) hκ hlam hl hi hq hν
    hZ.2 (hv t ht').2 hErr hGrad (hV.trans (mul_le_mul_of_nonneg_left hX hK)) (u := u)

end QG.Scalar.Fields
