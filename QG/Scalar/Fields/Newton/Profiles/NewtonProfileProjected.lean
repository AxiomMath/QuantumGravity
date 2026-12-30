import QG.Scalar.Fields.Newton.Profiles.NewtonProfileDisplaced
import QG.Scalar.Fields.Newton.Profiles.NewtonProfileSeries
import QG.Scalar.Integration.Experiments.RegisteredNewtonRows
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm

/-! Expansion at the projected output of the selected Newton rotation. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical.RadialDelay QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredNearby
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourInput newtonColourBand newton_projected_power NewtonWeight)
open private weightAmp_budget labelWeight_nonneg labelWeight_mono
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The joint band in NewtonColourMotion is in the common domain of
the two charged polynomials. The actual graph of order p pays their
order-46 input and the incident order 16. -/
theorem newton_profile_incident (c : Constants) {L p : ℝ} (hL : 0 < L) (hp : 46 ≤ p)
    {v y : completedHilbert.E}
    (hv : (completedSectors.jointEnergy c.hbar 1).P (Iic (L^(1/8:ℝ))) v = v)
    (hy : Graph ((completedSectors.jointEnergy c.hbar 1).power p) v y) :
    let E := (completedSectors.fock c.hbar).energy
    ∃ v₀ : movingEnergyCore E, v₀.1 = v ∧
      ‖movingCorePower E 46 v₀‖ ≤ ‖y‖ ∧
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v ‖y‖ := by
  intro E
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hCore : v ∈ movingEnergyCore E := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    have h := newton_projected_power hJ (Nat.cast_nonneg (α := ℝ) m)
      (Real.rpow_nonneg hL.le (1/8:ℝ)) v
    rw [hv] at h
    obtain ⟨z,hz,_⟩ := NewtonWeight.joint.free (c := c) (S := completedSectors)
      (Nat.cast_nonneg m) h
    exact graphExists.mpr ⟨z,hz⟩
  let v₀ : movingEnergyCore E := ⟨v,hCore⟩
  have h46 := powerMono hJ hp hy
  obtain ⟨z,hz,hN⟩ := NewtonWeight.joint.free (c := c) (S := completedSectors)
    (by norm_num : (0:ℝ) ≤ 46) h46
  have hv₀ : Graph (E.power 46) v (movingCorePower E 46 v₀) := by
    simpa only [Nat.cast_ofNat] using movingCorePower_graph E 46 v₀
  refine ⟨v₀,rfl,?_,powerMono hJ (by linarith : (16:ℝ) ≤ p) hy⟩
  exact (congrArg norm (graphUnique hv₀ hz)).trans_le hN

/-- On the common installed row, one finite set and one family of
polynomials serve **every** incident vector and every physical ceiling
above the enlarged band. The left profile retains its literal action. -/
theorem newton_profile_projected {N : ℕ} (c : Constants) (cube : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {visible : ℕ} {ε Ec δ a : ℝ}
      {Z : Choice c cube 25 ε j₀ W} (Y : NewtonRows Z visible Ec δ a),
      0 < δ → 0 < a → ∀ {P : Set Amp}, (∀ p ∈ P, Amplitude p ∧ 0 < normAmp p) →
      IsCompact (ampLp '' P) → ∀ {b A η : ℝ}, 0 < b → 0 < A → 0 < η → ∀ m : ℕ,
      ∃ ρ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ p ∈ P, ∀ {f : Amp},
        Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ ρ →
        (b ≤ normAmp (toEnergy c f)^2 ∧ normAmp (toEnergy c f)^2 ≤ A) →
        Amplitude f → (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
        normAmp (weightAmp (labelWeight (m+49)) f) ≤ L^(1/4:ℝ) →
        ∀ {d : ℝ}, b*L ≤ d → |L*normAmp (toEnergy c f)^2-d| ≤ d/1000 →
        ∀ (z : Bool) (j : ℕ), d/8 ≤ c.mass * r j →
        let w := Z.window
        let E := (completedSectors.fock c.hbar).energy
        let J := completedSectors.jointEnergy c.hbar 1
        let U := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
        let n := ⌈L^4⌉₊
        let Q : Op completedHilbert := (base c).F.number.P (Iic (n:ℝ))
        let X : Op completedHilbert := (base c).F.energy.P (newtonColourBand d 10)
        ∃ (s : Finset ℕ) (F G : ℕ → Module.End ℂ (movingEnergyCore E)),
          (∀ i, i ∈ s ↔ newtonRawKeep w.d z j i ∧ r (w.d+i) ≤ L^32) ∧
          (∀ i ∈ s,
            (∀ v : movingEnergyCore E,
              ‖Y.mask j i (U v.1) - U (F i v).1‖ ≤ 5*(L^8)⁻¹ * ‖movingCorePower E 46 v‖) ∧
            (∀ k ≤ m, movingCoreBound (F i) k (k+44) (L^η)) ∧
            (normAmp (weightAmp (labelWeight (m+49)) f) ≤ L^(1/1024:ℝ) →
              ∀ k ≤ m, movingCoreBound (F i-G i) k (k+44) (L^(-3+1/64:ℝ))) ∧
            let l := (w.J i : ℝ)
            let t := 1 / r (w.d+i)
            let u := l^32 / r (w.d+i)
            let χ := newtonColourLogFactor δ a l
            let ψ := newtonColourAffineFactor δ l
            let x := newtonProfileCentre c L (r j) t f
            let y := newtonProfileCentre c L (r j) u f
            ∃ (T : NewtonProfileInsertion completedSectors c L (r j) t f)
              (V : NewtonProfileInsertion completedSectors c L (r j) u f),
              F i = newtonProfilePair χ ψ x y L⁻¹ T.additive T.linear V.additive V.linear ∧
              G i = newtonProfilePairJet χ ψ x y L⁻¹ T.additive T.linear V.additive V.linear) ∧
          ∀ D ≥ 2*d, ∀ (v : movingEnergyCore E), ‖movingCorePower E 46 v‖ ≤ L^(1/4:ℝ) →
            J.graphBound 16 v.1 (L^(1/4:ℝ)) →
            ‖X (Y.A true z n j (newtonColourInput c L f v.1) -
              ∑ i ∈ s, Y.mask j i (w.datedShell completedSectors (Y.U D) i (Q (U (F i v).1))))‖ ≤
              (L^2)⁻¹ := by
  filter_upwards [newton_profile_series c cube] with j₀ series
  intro W visible ε Ec δ a Z Y hδ ha P hP hCompact b A η hb hA hη m
  obtain ⟨ρ, hρ, displaced⟩ := newton_profile_displaced Z.window W Y.profiles
    Y.masks hP hCompact hb hA hδ ha hη m
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [series Z.scheduled Z.start Y.windows hb, displaced,
    eventually_gt_atTop (0:ℝ)] with L hSeries hDisplaced hL
  intro p hp f hfE hClose hEnergy hf hfW hWeight d hd hNear z j hj w E J U n Q X
  obtain ⟨s,hs,approx⟩ := hSeries (Y.masks j) (Y.masked z j)
  have columns := hDisplaced p hp hfE hClose hEnergy hf hfW hWeight hd z j hj
  choose! F G hError hPrice hJet hId using fun i (hi : i ∈ s) =>
    columns i ((hs i).mp hi).1 ((hs i).mp hi).2
  refine ⟨s,F,G,hs,fun i hi => ⟨hError i hi,hPrice i hi,hJet i hi,hId i hi⟩,?_⟩
  intro D hD v hv hvJ
  have h17 : normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4:ℝ) := by
    have h := (weightAmp_budget hf (LabelBounds.measurable_labelWeight 17) (hfW (m+49))
      zero_le_one fun k => by
        rw [abs_of_nonneg (labelWeight_nonneg _ _), abs_of_nonneg (labelWeight_nonneg _ _),
          one_mul]
        exact labelWeight_mono (by omega : 17 ≤ m+49) k).2
    exact h.trans ((one_mul _).trans_le hWeight)
  exact approx hf hfW hfE hEnergy.1 h17 hvJ ((mul_pos hb hL).trans_le hd) hNear hD
    (fun i => U (F i v).1) (fun i hi =>
      (hError i hi v).trans (mul_le_mul_of_nonneg_left hv (by positivity)))

end QG.Scalar.Fields
