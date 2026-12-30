import QG.Scalar.Fields.Newton.Activation.NewtonOrderedCopy
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedValue
import QG.Scalar.Fields.Newton.Activation.NewtonMiddleRate
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledEinsteinTrial

/-! The two fitted copies on one near dyad of the Newton opening. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion QG.Spectral
open private trialOrderedHeight trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord

set_option autoImplicit false
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {F : Profiles} {a b₀ C₀ b ℓ r : ℝ} {j : ℕ}
    {ha : 0 < a} {hj : 3 ≤ j} {hb : 0 < b} {hbj : b ≤ (j:ℝ)^18}
    {hℓ : 0 < ℓ} {ps : List TrialRealTaylorTerm}
    (W : TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) hj hb hbj hℓ ps)

local notation "β" => trialOrderedGuard a j
local notation "height" => trialOrderedHeight b

/-- The three original columns before polynomial evaluation, on each
of the two annular lower edges. -/
def NewtonGramColumns (x : Realized c) (F : Profiles) (hj : 3 ≤ j) (ha : 0 < a)
    (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18) (hℓ : 0 < ℓ) (ps : List TrialRealTaylorTerm)
    (hr : 1 ≤ r) (w : ℝ → ℝ × ℝ × ℝ) (u : x.H.E) (δ : ℝ) : Prop :=
  ∀ (q : ℝ), q = 1 ∨ q = 2 → ∀ hq : 1 ≤ q,
    ‖trialStagePhysicalTaylorWick x F j hj ha hq hr ℓ hℓ β ps u - (w q).1 • u‖ ≤ δ ∧
    ‖trialOrderedOneGram x F j hj ha hr ℓ hℓ hq u - (w q).2.1 • u‖ ≤ δ ∧
    ‖trialOrderedReserveGram x F j hj ha hr hb hbj ℓ hℓ hq u - (w q).2.2 • u‖ ≤ δ

/-- The value of the signed ordered word, including the first-edge sine. -/
def newtonGramSoftValue (f : Amp) (L r : ℝ) (w : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  let z (q : ℝ) := newtonOrderedCenter c F j q r height f L
  let t (q : ℝ) := newtonOrderedCopyValue c a j b W.saturation W.slack (z q) (w q)
  t 1 + (1/7:ℝ) * trialOrderedSineSymbol a (z 1)^2 * (t 1 - t 2)

set_option maxHeartbeats 1800000 in
/-- Uniformly in the radius and stage of a near dyad, the three raw
column estimates on each edge suffice for the whole middle bound. -/
theorem newton_gram_soft (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb₀ : 0 < b₀)
    (hSize : b₀*a^3 ≤ 1) (hMargin : c.mass⁻¹ ^ 3 * (2*(b₀*a^3)) + (16*a)^2*(33*a) ≤ C₀) :
    ∀ᶠ L : ℝ in atTop, ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
      {b ℓ r : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18), 1 ≤ b →
      ∀ (hℓ : 0 < ℓ) (ps : List TrialRealTaylorTerm)
        (W : TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) hj hb hbj hℓ ps),
        W.controls → W.onset ≤ r → ∀ hr : 1 ≤ r,
        L ≤ A*r → r ≤ B*L → Real.exp ((j:ℝ)^4) ≤ r →
        ∀ {f : Amp}, Amplitude f → (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
        Amplitude (toEnergy c f) → normAmp (weightAmp (labelWeight 2) f) ≤ L^(1/1024:ℝ) →
        L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * r →
        ∀ {v : x.H.E} {N : ℝ}, (S.fock c.hbar).energy.graphBound 16 v N →
        let u := S.scaling L (S.displacement (L • f) v)
        ∀ w : ℝ → ℝ × ℝ × ℝ, (∀ q, q = 1 ∨ q = 2 → |(w q).1| ≤ (b₀*a^3)/2) →
        NewtonGramColumns x F hj ha hb hbj hℓ ps hr w u (L^(-1+5/4096:ℝ)*N) →
        let Y := trialOrderedGramSoft x F j hj ha hr hb hbj W.saturation W.slack ℓ hℓ ps
        ‖Y u - newtonGramSoftValue W f L r w • u‖ ≤ L^(-1+1/512:ℝ)*N := by
  obtain ⟨K,hK,hRead⟩ := newton_ordered_value S hFree ha
  obtain ⟨C,hC,D,hD,hCopy⟩ := newton_ordered_copy x ha hb₀ hSize hMargin
  filter_upwards [newton_middle_rate hA hB hK hC hD, eventually_ge_atTop (1:ℝ)] with L hRate hL
  intro F j hj b ℓ r hb hbj hOne hℓ ps W hW hPaid hr hLo hHi hCount
    f hf hfW hE h₂ hLower v N hv u w hw hCols Y
  let h := trialOrderedHeight b
  let δ := L^(-1+5/4096:ℝ) * N
  let τ := (6+D*h*11)*δ
  let z (q : ℝ) := newtonOrderedCenter c F j q r h f L
  let t (q : ℝ) := newtonOrderedCopyValue c a j b W.saturation W.slack (z q) (w q)
  let T {q : ℝ} (hq : 1 ≤ q) :=
    trialOrderedGramCopy x F j hj ha hr hb hbj W.saturation W.slack ℓ hℓ ps hq
  obtain ⟨y,hy,hyN⟩ := hv
  obtain ⟨y₁,hy₁,h₁⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (by norm_num : (1:ℝ) ≤ 16) hy
  have hr₀ := zero_lt_one.trans_le hr
  obtain ⟨hh,hKδ,hTotal⟩ := hRate j r b _ hr₀ hLo hHi hCount hb hbj (Real.sqrt_nonneg _) h₂
  have hN := (norm_nonneg y).trans hyN
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hMeasured := mul_le_mul hKδ (h₁.trans hyN) (norm_nonneg _) (by positivity)
  have hδτ : δ ≤ τ := le_mul_of_one_le_left hδ (by
    have := one_le_mul_of_one_le_of_one_le hD hh
    dsimp only [h]
    linarith only [this])
  have hEdge (q : ℝ) (hq₂ : q = 1 ∨ q = 2) (hq : 1 ≤ q) :
      ‖T hq‖ ≤ C ∧ ‖T hq u - t q • u‖ ≤ C*τ ∧
        ‖trialOrderedRead x F j q r h (trialOrderedSineSymbol a) 1 u -
          trialOrderedSineSymbol a (z q) • u‖ ≤ τ := by
    obtain ⟨hz,hJ,hK₁,hU,hA₁,hLen⟩ := hRead F j q r h hr₀ hh hL hf hfW hE hLower hy₁
    obtain ⟨hT,h₀,hν⟩ := hCols q hq₂ hq
    obtain ⟨_,_,hSlack,B',hB',hSat,hWick⟩ := hW
    have hJ' := hJ.trans hMeasured
    obtain ⟨hNorm,hCol⟩ := hCopy F j hj hb hbj hOne hℓ ps W hr hq
      ⟨B',hB',hWick q hq₂ hq r hPaid,hSat⟩ hSlack (z q) (w q) u δ hz (hw q hq₂) hT h₀ hν
      hJ' (hK₁.trans hMeasured) (hU.trans hMeasured) (hA₁.trans hMeasured) (hLen.trans hMeasured)
    exact ⟨hNorm,hCol,hJ'.trans hδτ⟩
  obtain ⟨hT₁,ht₁,hJ⟩ := hEdge 1 (Or.inl rfl) le_rfl
  obtain ⟨hT₂,ht₂,_⟩ := hEdge 2 (Or.inr rfl) (by norm_num)
  have hs : |trialOrderedSineSymbol a (z 1)| ≤ 1 := Real.abs_sin_le_one _
  refine (newton_soft_column hC
    (trialOrderedRead_norm x F j 1 r h (trialOrderedSineSymbol_measurable a) zero_le_one)
    hs hT₁ hT₂ hJ ht₁ ht₂).trans ?_
  simpa only [τ,δ,h,mul_assoc] using mul_le_mul_of_nonneg_right hTotal hN

end QG.Scalar.Fields
