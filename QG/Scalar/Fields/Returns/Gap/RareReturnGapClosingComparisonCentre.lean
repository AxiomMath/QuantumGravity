import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledOrbit
import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

/-! Signed centre displacement estimates on the high energy graphs of the transported state. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private closing_weighted_amplitude from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private single_coherent_pair from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} {h : ℝ}

private theorem closing_annular_label {f : Amp} (hf : Amplitude f) {r R : ℝ}
    (hr : 0 < r) (hR : 0 ≤ R)
    (hSupport : ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → f k = 0) (j : ℕ) :
    Amplitude (weightAmp (labelWeight j) f) ∧
      normAmp (weightAmp (labelWeight j) f) ≤ ((1+R)^j * (1+r^(-3/4 : ℝ))) * normAmp f := by
  apply closing_weighted_amplitude hf (LabelBounds.measurable_labelWeight j) (by positivity)
  filter_upwards [hSupport] with k hk hf'
  have hBand : r ≤ ‖k‖ ∧ ‖k‖ ≤ R := by by_contra hn; exact hf' (hk hn)
  rw [abs_of_nonneg (by dsimp [labelWeight]; positivity)]
  dsimp only [labelWeight]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hBand.2 1) j)
    (add_le_add_right (Real.rpow_le_rpow_of_nonpos hr hBand.1 (by norm_num)) 1)
    (by positivity) (by positivity)

private theorem closing_ordinary_column (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight (m+1)) g) →
      ∀ {G : Spectrum H}, Stone G (fun a => S.displacement (a • g)) →
        ∀ {v z : H.E}, Graph ((S.fock h).energy.power (m+1 : ℕ)) v z →
          ∃ y, Graph G.operator v y ∧
            (S.fock h).energy.graphBound m y (C * normAmp (weightAmp (labelWeight (m+1)) g) * ‖z‖) := by
  obtain ⟨C, hC, hLinear⟩ := ordinary_linear_energy_graph S hh m
  refine ⟨C, hC, ?_⟩
  intro g hg hw G hG v z hz
  let E := (S.fock h).energy
  have hE : E.nonnegative := (S.energyScale hh).nonnegative
  obtain ⟨T, U, _, _, hUN, _, hT, hU, _⟩ := hLinear hg hw hG
  have hv : v = Removal.graphInverse E 1 (Removal.graphInverse E m z) := by
    rw [← Removal.graphInverse_add hE, add_comm 1 m]
    exact (Removal.graphInverse_iff hE (m+1) _ _).mp hz
  have hy : Graph G.operator v (T (Removal.graphInverse E m z)) := by rw [hv]; exact hT _
  refine ⟨_, hy, U z, ?_, (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right hUN (norm_nonneg _))⟩
  exact (Removal.graphInverse_iff hE m _ _).mpr (hU z)

private theorem closing_annular_lineFlow (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → 0 ≤ R → ∀ {g : Amp}, Amplitude g →
      (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
      let W := (1+R)^m * (1+r^(-3/4 : ℝ))
      RareReturnOrderedPowerFlow (S.fock h).energy (fun β => S.displacement (β • g)) m
        ((3 + C*(h*R*W*normAmp g) + h*R*(normAmp g)^2)^m) := by
  obtain ⟨C, hC, hDispl⟩ := rareReturn_closing_annular_displacement_power S hh m
  refine ⟨C, hC, ?_⟩
  intro r R hr hR g hg hBand W β hβ v z hz
  have hβ₀ : |β| ≤ 1 := abs_le.mpr hβ
  have hf := line_valid hg β
  have hSupport : ∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → (β • g) k = 0 := by
    filter_upwards [hBand] with k hk hk'
    simp [hk hk']
  have hN : normAmp (β • g) ≤ normAmp g := by
    change Amplitude ((β : ℂ) • g) at hf
    change normAmp ((β : ℂ) • g) ≤ normAmp g
    rw [← ampLp_norm hf, ampLp_smul _ hg, norm_smul, Complex.norm_real, Real.norm_eq_abs, ampLp_norm hg]
    exact mul_le_of_le_one_left (by dsimp [normAmp]; positivity) hβ₀
  obtain ⟨y, hy, hyN⟩ := hDispl hr hR hf hSupport hz
  refine ⟨y, hy, hyN.trans ?_⟩
  gcongr
  all_goals try dsimp [normAmp]
  all_goals positivity

/-- First and second signed displacement remainders in the same maximal
comoving graph. For a vacuum input the first column has the ordinary
linear coherent symbol, hence can be compared with the physical centre.
For a pair input the first remainder bounds the change in that pair. -/
theorem rareReturn_closing_annular_centre_taylor (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C D₁ D₂ : ℝ, 0 < C ∧ 0 < D₁ ∧ 0 < D₂ ∧
      ∀ {r R : ℝ}, 0 < r → 0 ≤ R → ∀ {g : Amp}, Amplitude g →
        (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
        let W (j : ℕ) := (1+R)^j * (1+r^(-3/4 : ℝ))
        let P := (3 + C*(h*R*W m*normAmp g) + h*R*(normAmp g)^2)^m
        let K₁ := D₁ * W (2*m+2) * normAmp g
        let K₂ := D₂ * W (2*m+1) * normAmp g
        ∀ {v z : H.E}, Graph ((S.fock h).energy.power (2*m+2 : ℕ)) v z →
          ∃ y, (HasDerivAt (fun a : ℝ => S.displacement (a • g) v) (Complex.I • y) 0) ∧
            (v = S.vac → ∀ {f : Amp}, Amplitude f → ⟪S.expVec f, y⟫_ℂ = -Complex.I * pairAmp f g) ∧
            ∀ a : ℝ, |a| ≤ 1 →
              (S.fock h).energy.graphBound m (S.displacement (a • g) v - v)
                (|a| * (P * (K₁ * ‖z‖))) ∧
              (S.fock h).energy.graphBound m (S.displacement (a • g) v - v -
                ((a : ℂ) * Complex.I) • y) ((P * (K₂ * (K₁ * ‖z‖))) * a^2 / 2) := by
  obtain ⟨C, hC, hFlow⟩ := closing_annular_lineFlow S hh m
  obtain ⟨C', _, hFlow₂⟩ := closing_annular_lineFlow S hh (2*m)
  obtain ⟨D₁, hD₁, hColumn₁⟩ := closing_ordinary_column S hh (2*m+1)
  obtain ⟨D₂, hD₂, hColumn₂⟩ := closing_ordinary_column S hh (2*m)
  refine ⟨C, D₁, D₂, hC, hD₁, hD₂, ?_⟩
  intro r R hr hR g hg hBand W P K₁ K₂ v z hz
  let E := (S.fock h).energy
  have hE : E.nonnegative := (S.energyScale hh).nonnegative
  obtain ⟨G, hG⟩ := ordinaryStone_exists S hg
  obtain ⟨hg₁, hn₁⟩ := closing_annular_label hg hr hR hBand (2*m+2)
  obtain ⟨hg₂, hn₂⟩ := closing_annular_label hg hr hR hBand (2*m+1)
  obtain ⟨y, hy, w, hw, hW⟩ := hColumn₁ hg hg₁ hG hz
  obtain ⟨y₂, hy₂, u, hu, hU⟩ := hColumn₂ hg hg₂ hG hw
  have hD₁N : D₁ * normAmp (weightAmp (labelWeight (2*m+1+1)) g) ≤ K₁ := by
    dsimp only [K₁]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn₁ hD₁.le
  have hD₂N : D₂ * normAmp (weightAmp (labelWeight (2*m+1)) g) ≤ K₂ := by
    dsimp only [K₂]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn₂ hD₂.le
  have hW₁ : ‖w‖ ≤ K₁ * ‖z‖ := hW.trans (mul_le_mul_of_nonneg_right hD₁N (norm_nonneg _))
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂, W, normAmp]; positivity
  have hU₁ : ‖u‖ ≤ K₂ * (K₁ * ‖z‖) := hU.trans
    ((mul_le_mul_of_nonneg_right hD₂N (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hW₁ hK₂))
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hle : (m : ℝ) ≤ 2*(m : ℝ) := by linarith
  have hw' : Graph (E.power (2*(m : ℝ)+1)) y w := by push_cast at hw; exact hw
  obtain ⟨w₂, hw₂, hwN₂⟩ := powerMono hE (le_add_of_nonneg_right zero_le_one) hw'
  have hu₂ : Graph (E.power (2*(m : ℝ))) y₂ u := by push_cast at hu; exact hu
  obtain ⟨w₁, hw₁, hwN⟩ := powerMono hE hle hw₂
  obtain ⟨u₁, hu₁, huN⟩ := powerMono hE hle hu₂
  have hf := hFlow hr hR hg hBand
  have hf₂ := hFlow₂ hr hR hg hBand
  have hf₂' : RareReturnOrderedPowerFlow E (fun β => S.displacement (β • g)) (2*(m : ℝ))
      ((3 + C'*(h*R*W (2*m)*normAmp g) + h*R*(normAmp g)^2)^(2*m)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hf₂
  refine ⟨y, ?_, ?_, ?_⟩
  · simpa [S.displacement_zero] using (stoneAlong hG hy 0).2
  · intro hv f hf
    subst v
    obtain ⟨a, ha, hSymbol⟩ := ordinary_vacuum_graph S hg hG
    rw [graphUnique hy ha]
    exact hSymbol hf
  · intro a ha
    obtain ⟨l, hl, hlN⟩ := rareReturn_ordered_stone_move hE hG hm ha hf hf₂' hy hw₁ hw₂
    obtain ⟨l₂, hl₂, hl₂N⟩ := rareReturn_ordered_stone_taylor hE hG hm ha hf hf₂' hy hy₂ hu₁ hu₂
    have hP : 0 ≤ P := by dsimp [P, W, normAmp]; positivity
    exact ⟨⟨l, hl, hlN.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hwN.trans (hwN₂.trans hW₁)) hP) (abs_nonneg _))⟩,
      ⟨l₂, hl₂, hl₂N.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (huN.trans hU₁) hP) (sq_nonneg a)) (by norm_num))⟩⟩

/-- Apply the signed centre Taylor bounds to the exact restored
laboratory displacement on a transported column. The first remainder
has one factor of the count scale, and the centred vacuum remainder has
two. The leading vacuum column is specified by its coherent symbol. -/
theorem rareReturn_closing_restored_centre_taylor (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C D₁ D₂ : ℝ, 0 < C ∧ 0 < D₁ ∧ 0 < D₂ ∧
      ∀ {L : ℝ}, 0 < L → ∀ {X : Amp}, Amplitude X →
        ∀ {r R : ℝ}, 0 < r → 0 ≤ R →
        let g := L⁻¹ • dilate L⁻¹ X
        let W (j : ℕ) := (1+R)^j * (1+r^(-3/4 : ℝ))
        let P := (3 + C*(h*R*W m*normAmp g) + h*R*(normAmp g)^2)^m
        let K₁ := D₁ * W (2*m+2) * normAmp g
        let K₂ := D₂ * W (2*m+1) * normAmp g
        let D := (S.scaling L).symm
        (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
        ∀ {v z : H.E}, Graph ((S.fock h).energy.power (2*m+2 : ℕ)) (D v) z →
          ∃ y, (v = S.vac → ∀ {f : Amp}, Amplitude f → ⟪S.expVec f, y⟫_ℂ = -Complex.I * pairAmp f g) ∧
            ∀ b : ℝ,
              let s := L*b^2
              let v' := D (S.displacement (((b^2 : ℝ) : ℂ) • X) v)
              s ≤ 1 →
                (S.fock h).energy.graphBound m (v' - D v) (s * (P * (K₁ * ‖z‖))) ∧
                (S.fock h).energy.graphBound m (v' - D v - ((s : ℂ) * Complex.I) • y)
                  ((P * (K₂ * (K₁ * ‖z‖))) * s^2 / 2) := by
  obtain ⟨C, D₁, D₂, hC, hD₁, hD₂, hTaylor⟩ := rareReturn_closing_annular_centre_taylor S hh m
  refine ⟨C, D₁, D₂, hC, hD₁, hD₂, ?_⟩
  intro L hL X hX r R hr hR g W P K₁ K₂ D hBand v z hz
  have hg : Amplitude g := line_valid (dilate_valid (inv_pos.mpr hL) hX) _
  obtain ⟨y, _, hSymbol, hRem⟩ := hTaylor hr hR hg hBand hz
  refine ⟨y, ?_, ?_⟩
  · intro hv f hf
    have hD : D v = S.vac := by
      rw [hv]
      exact (S.scaling L).symm_apply_eq.mpr (S.scaling_vac hL).symm
    exact hSymbol hD hf
  · intro b s v' hs
    have hs₀ : 0 ≤ s := mul_nonneg hL.le (sq_nonneg b)
    have hMove : v' = S.displacement (s • g) (D v) :=
      rareReturn_closing_displacement_scale S hL b hX v
    rw [hMove]
    simpa only [abs_of_nonneg hs₀] using hRem s (by rwa [abs_of_nonneg hs₀])

variable {c : Constants} {x : Realized c}

/-- Keep the exact restored displacement, its vacuum column and the
installed map on the transported orbit. The displacement errors retain
their first and second powers of the count scale, with the lab-to-comoving
loss of the registered map displayed separately. -/
theorem rareReturn_closing_registered_centre_taylor {f : Factors x} (hAssigned : Assigned x f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {p : ℝ} (hp : 0 ≤ p) :
    ∃ (m : ℕ) (K C D₁ D₂ : ℝ), 0 < K ∧ 0 < C ∧ 0 < D₁ ∧ 0 < D₂ ∧
      ∀ {L : ℝ}, 1 ≤ L → ∀ {X : Amp}, Amplitude X →
        ∀ {r R : ℝ}, 0 < r → 0 ≤ R →
        let g := L⁻¹ • dilate L⁻¹ X
        let W (j : ℕ) := (1+R)^j * (1+r^(-3/4 : ℝ))
        let P := (3 + C*(c.hbar*R*W m*normAmp g) + c.hbar*R*(normAmp g)^2)^m
        let K₁ := D₁ * W (2*m+2) * normAmp g
        let K₂ := D₂ * W (2*m+1) * normAmp g
        let D := (x.F.scaling L).symm
        let V := (x.J.trans x.energyMap).trans D
        (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
        ∀ {v z : x.H.E}, Graph (x.F.energy.power (2*m+2 : ℕ)) (D v) z →
          ∃ y, (v = S.vac → ∀ {f₀ : Amp}, Amplitude f₀ → ⟪S.expVec f₀, y⟫_ℂ = -Complex.I * pairAmp f₀ g) ∧
            ∀ b : ℝ,
              let s := L*b^2
              let v' := V (S.displacement (((b^2 : ℝ) : ℂ) • X) v)
              s ≤ 1 →
                x.F.energy.graphBound p (v' - V v)
                  ((max 1 L)^p * (K * (s * (P * (K₁ * ‖z‖))))) ∧
                x.F.energy.graphBound p (v' - V v - ((s : ℂ) * Complex.I) • V (x.F.scaling L y))
                  ((max 1 L)^p * (K * ((P * (K₂ * (K₁ * ‖z‖))) * s^2 / 2))) := by
  obtain ⟨m, K, hK, hMap⟩ := rareReturn_closing_registered_scaled_map hAssigned S hF hp
  obtain ⟨C, D₁, D₂, hC, hD₁, hD₂, hTaylor⟩ := rareReturn_closing_restored_centre_taylor S c.quantum m
  refine ⟨m, K, C, D₁, D₂, hK, hC, hD₁, hD₂, ?_⟩
  intro L hL X hX r R hr hR g W P K₁ K₂ D V hBand v z hz
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hD (u : x.H.E) : D u = (S.scaling L).symm u := by
    dsimp only [D]
    rw [hF]
    rfl
  rw [hD, hF] at hz
  obtain ⟨y, hSymbol, hRem⟩ := hTaylor hL₀ hX hr hR hBand hz
  refine ⟨y, hSymbol, ?_⟩
  intro b s v' hs
  let R₁ := S.displacement (((b^2 : ℝ) : ℂ) • X) v - v
  let a := ((s : ℝ) : ℂ) * Complex.I
  let R₂ := R₁ - a • x.F.scaling L y
  obtain ⟨⟨u, hu, huN⟩, ⟨w, hw, hwN⟩⟩ := hRem b hs
  have hu' : Graph (x.F.energy.power m) (D R₁) u := by
    rw [hF]
    simpa only [R₁, map_sub, hD] using hu
  have hw' : Graph (x.F.energy.power m) (D R₂) w := by
    change Graph (x.F.energy.power m)
      (D (R₁ - a • x.F.scaling L y)) w
    rw [map_sub, map_smul, show D (x.F.scaling L y) = y from (x.F.scaling L).symm_apply_apply y,
      show D R₁ = _ from map_sub D _ _, hD, hD, hF]
    exact hw
  obtain ⟨u', hu', hu'N⟩ := hMap hL hu'
  obtain ⟨w', hw', hw'N⟩ := hMap hL hw'
  have hU : V R₁ = v' - V v := map_sub V _ _
  have hW : V R₂ = v' - V v - a • V (x.F.scaling L y) := by simp only [R₂, map_sub, map_smul, hU]
  change Graph (x.F.energy.power p) (V R₁) u' at hu'
  change Graph (x.F.energy.power p) (V R₂) w' at hw'
  rw [hU] at hu'
  rw [hW] at hw'
  refine ⟨⟨u', hu', hu'N.trans ?_⟩, ⟨w', hw', hw'N.trans ?_⟩⟩ <;>
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by assumption) hK.le) (by positivity)

/-- The vacuum-centre bound reduces to the registered displacement's
second remainder and a single bound on the difference between its exact
linear column plus the clock centre and the physical return. -/
theorem rareReturn_closing_vacuum_centre_of_linear_match {f : Factors x}
    (hAssigned : Assigned x f) (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (b p : ℝ) (X : Amp) (y single centre : x.H.E) {K R : ℝ} :
    let s := L*b^2
    let V := (x.J.trans x.energyMap).trans (x.F.scaling L).symm
    let P := S.displacement (((b^2 : ℝ) : ℂ) • X)
    let Y := V (x.F.scaling L (Complex.I • y))
    x.F.energy.graphBound p (V (P S.vac) - V S.vac - (s : ℂ) • Y) K →
    x.F.energy.graphBound p ((s : ℂ) • (Y - single) + centre) R →
    x.F.energy.graphBound p (V (P S.vac) + centre - x.F.o - (s : ℂ) • single) (K+R) := by
  intro s V P Y hTaylor hMatch
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum, hF]; rfl
  have hDo : (x.F.scaling L).symm x.F.o = x.F.o := by
    rw [hF]
    exact (S.scaling L).symm_apply_eq.mpr (S.scaling_vac hL).symm
  have hV : V S.vac = x.F.o := by
    have hP := (f.symmetries f.particle (by simp)).1
    have hR := (f.symmetries f.radial (by simp)).1
    change (x.F.scaling L).symm (x.energyMap (x.J S.vac)) = x.F.o
    rw [← ho, fieldMap_preserves_vacuum hAssigned, hAssigned.1,
      show x.o = x.F.o from x.Q.vacuum, LinearIsometryEquiv.trans_apply,
      f.particle.symm_apply_eq.mpr hP.symm, hR]
    exact hDo
  obtain ⟨u, hu, huN⟩ := hTaylor
  obtain ⟨v, hv, hvN⟩ := hMatch
  refine ⟨u+v, ?_, (norm_add_le _ _).trans (add_le_add huN hvN)⟩
  have h := graphMem.mpr ((x.F.energy.power p).graph.add_mem (graphMem.mp hu) (graphMem.mp hv))
  convert h using 1
  simp only [hV, smul_sub]
  abel

/-- The exact displacement derivative in the vacuum is the normalized
single occupation of the comoving displacement label. -/
theorem rareReturn_closing_vacuum_column_single (S : Sectors H) {g : Amp} (hg : Amplitude g)
    {y : H.E} (hSymbol : ∀ {f : Amp}, Amplitude f → ⟪S.expVec f, y⟫_ℂ = -Complex.I * pairAmp f g) :
    S.wave 1 (Complex.I • y) =ᵐ[volume] rareSingleSector g ∧
      ∀ n, n ≠ 1 → S.wave n (Complex.I • y) =ᵐ[volume] 0 := by
  obtain ⟨v, hv, hv₀⟩ := exists_rareSingleVector S hg
  have he : Complex.I • y = v := by
    apply eqByTotal (config_total S)
    intro u
    rw [inner_smul_right, hSymbol (config_valid u), single_coherent_pair S (config_valid u) hv hv₀,
      ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  exact he ▸ ⟨hv, hv₀⟩

end QG.Scalar.Fields
