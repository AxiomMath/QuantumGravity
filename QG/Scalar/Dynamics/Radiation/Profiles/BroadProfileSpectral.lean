import QG.Scalar.Dynamics.Radiation.SoftModes.BroadPowers
import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfileProduct
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRate
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJet
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadNormalized
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadProfileScale

/-! Ordered occupation profiles in `sp:II:largeball`. On an energy ball of radius R the
power series is estimated after dilation by R. The operator, its scalar arguments and its
jet all use the original lab-frame cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The same polynomial gives the right and left expansions. Its
quadratic jet uses the true two centering constants. The weights on
the centre enter the rates only through smooth energy bounds. -/
theorem broad_profile_spectral (c : Constants) {δ a η : ℝ}
    (hδ : 0 < δ) (ha : 0 < a) (hη : 0 < η) (N : ℕ) (M : ℕ → ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ {s j R : ℝ},
      l^(98/100:ℝ) ≤ s → s ≤ l^(102/100:ℝ) →
      3 ≤ j → j ≤ 1+Real.log (1+s) → ∀ hR : 1 ≤ R, R ≤ l^(41/100:ℝ) →
      ∀ (B : ℝ) {y : Amp}, SmoothEnergy y → (∀ m ≤ N+48, xNorm m y ≤ M m) →
        Amplitude (toAmp c y) →
        let S := completedSectors
        let E := (S.fock c.hbar).energy
        let e := broadCoreScale c hR
        let C := e.conjAlgEquiv ℂ
        let f := toAmp c y
        let U := (S.displacement (l • f)).trans (S.scaling l)
        let t := 1/s
        let u := j^32/s
        let χ := newtonColourLogFactor δ a j
        let ψ := newtonColourAffineFactor δ j
        let x := newtonProfileCentre c l B t f
        let z := newtonProfileCentre c l B u f
        let X := ((newtonColourCharge c B t).spectral S).bounded (fun q => (χ q : ℂ))
        let Y := ((newtonColourCharge c B u).spectral S).bounded (fun q => (ψ q : ℂ))
        ∀ (T : NewtonProfileInsertion S c l B t f) (V : NewtonProfileInsertion S c l B u f),
          let P := newtonProfilePair χ ψ x z l⁻¹ T.additive T.linear V.additive V.linear
          let Q := newtonProfilePairJet χ ψ x z l⁻¹ T.additive T.linear V.additive V.linear
          let κ := l^(11/1000:ℝ)*R^(1/2:ℝ)
          let P₁ := broadProfileFirst χ ψ x z T.linear V.linear
          let P₂ := broadProfileSecond χ ψ x z T.additive T.linear V.additive V.linear
          (∀ v : movingEnergyCore E,
            ‖X (Y (U v.1)) - U (P v).1‖ ≤ l^(-9:ℝ) * ‖movingCorePower E 46 (e v)‖) ∧
          ∀ m ≤ N, movingCoreBound (C P) m (m+44) (l^η) ∧
            movingCoreBound (C (P-Q)) m (m+44) (l^(-2966/1000:ℝ)*R^(3/2:ℝ)) ∧
            movingCoreBound ((κ:ℂ)⁻¹ • C P₁) m (m+44) (l^η) ∧
            movingCoreBound (((κ:ℂ)⁻¹)^2 • C P₂) m (m+44) (l^η) := by
  obtain ⟨D,hD,hDer⟩ := newtonColourFactor_jet_bound hδ ha 12
  filter_upwards [eventually_ge_atTop (1:ℝ), broad_profile_rates D hD hη,
    broad_profile_normalized c (N+46) M] with l hl rate normalized
  intro s j R hs hs' hj hj' hR hR' B y hy hM hf S E e C f U t u χ ψ x z X Y T V
  have hl₀ := zero_lt_one.trans_le hl
  have hR₀ := zero_lt_one.trans_le hR
  let κ := l^(11/1000:ℝ)*R^(1/2:ℝ)
  let p := l⁻¹*κ
  let K := D*j^12
  have hκ : 0 < κ := by unfold κ; positivity
  have hp : 0 ≤ p := mul_nonneg (inv_nonneg.mpr hl₀.le) hκ.le
  have hj₂ : 2 ≤ j := by linarith
  have hK : 0 ≤ K := mul_nonneg hD (by positivity)
  obtain ⟨hp',hError,hPrice,hJet⟩ := rate hs hs' hj hj' hR hR'
  have hParam : p ∈ Icc (0:ℝ) 1 := ⟨hp,by change p*2 ≤ 1 at hp'; linarith⟩
  let A₁ := T.additive
  let X₁ := T.linear
  let A₂ := V.additive
  let X₂ := V.linear
  have hG₁ := broad_charge_powers c hl₀ B t hy hf T
  have hG₂ := broad_charge_powers c hl₀ B u hy hf V
  let G₁ := ((l⁻¹:ℝ):ℂ) • X₁ + ((l⁻¹:ℝ):ℂ)^2 • A₁
  let G₂ := ((l⁻¹:ℝ):ℂ) • X₂ + ((l⁻¹:ℝ):ℂ)^2 • A₂
  let add (A : Module.End ℂ (movingEnergyCore E)) := ((κ:ℂ)⁻¹)^2 • C A
  let lin (X : Module.End ℂ (movingEnergyCore E)) := (κ:ℂ)⁻¹ • C X
  have left := normalized hs hs' hj hj' hR t (.inl rfl) hy hf hM T
  have right := normalized hs hs' hj hj' hR u (.inr rfl) hy hf hM V
  dsimp only at left right
  have hLeft : ∀ m i, m+2*i ≤ 46 → movingCoreBound ((C G₁)^i) m (m+2*i) ((p*2)^i) := by
    rw [show C G₁ = _ from broad_charge_rescale e l⁻¹ hκ A₁ X₁]
    exact fun m i hi => broad_price_powers hParam (add A₁) (lin X₁) left m i (by omega)
  have hRight : ∀ m i, m+2*i ≤ 46 → movingCoreBound ((C G₂)^i) m (m+2*i) ((p*2)^i) := by
    rw [show C G₂ = _ from broad_charge_rescale e l⁻¹ hκ A₂ X₂]
    exact fun m i hi => broad_price_powers hParam (add A₂) (lin X₂) right m i (by omega)
  intro P Q κ' P₁ P₂
  constructor
  · intro v
    obtain ⟨hχ,hψ⟩ := newtonColourFactor_smooth hδ ha hj₂
    have h := broad_profile_product c hR ((newtonColourCharge c B t).spectral S)
      ((newtonColourCharge c B u).spectral S) U χ ψ hχ hψ
      (newtonColourLogFactor_abs_le_one δ a j) (newtonColourAffineFactor_abs_le_one δ j)
      x z hK ⟨mul_nonneg hp (by norm_num : (0:ℝ) ≤ 2),hp'⟩ (hDer j hj₂)
      G₁ G₂ hG₁ hG₂ hLeft hRight v
    exact h.trans (mul_le_mul_of_nonneg_right hError (norm_nonneg _))
  · intro m hm
    have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
    have hBound := broad_pair_price (N := N) hE hK hp hp' χ ψ x z (hDer j hj₂)
      (add A₁) (lin X₁) (add A₂) (lin X₂) left right m hm
    obtain ⟨eqP,eqQ⟩ := broad_profile_rescale e χ ψ x z l⁻¹ hκ A₁ X₁ A₂ X₂
    rw [map_sub, show C P = _ from eqP, show C Q = _ from eqQ]
    have hCoeffs := broad_profile_coefficients (m := m) hE hK χ ψ x z (hDer j hj₂)
      (add A₁) (lin X₁) (add A₂) (lin X₂) (fun k hk => left k (by omega))
      (fun k hk => right k (by omega))
    obtain ⟨eq₁,eq₂⟩ := broad_coefficients_rescale e χ ψ x z κ A₁ X₁ A₂ X₂
    rw [show (κ':ℂ)⁻¹ • C P₁ = _ from eq₁,show ((κ':ℂ)⁻¹)^2 • C P₂ = _ from eq₂]
    exact ⟨movingCoreBound_mono hPrice hBound.1,movingCoreBound_mono hJet hBound.2,
      movingCoreBound_mono hPrice hCoeffs.1,movingCoreBound_mono hPrice hCoeffs.2⟩

end QG.Scalar.Dynamics.Radiation
