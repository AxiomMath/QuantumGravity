import QG.Scalar.Measurements.Stations.Rays.StationCollarBounds
import QG.Scalar.Measurements.Stations.Rays.StationCollarLists

/-! The two joined inequalities and compact CCR from ordinary Cauchy data. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry Fields QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {c : Constants} {b t M : ℝ} {S : Finset ModeIndex} {P : Finset StationPolarIndex}

def stationCauchyCut (b : ℝ) (a : Bool) (q p : StationCutSlot S P → ℝ → ℝ) :
    StationCutList b S P :=
  WithLp.toLp 2 fun i => stationCutMode b (order a (stationCutIndex i)) (q i) (p i)

def StationCauchyTest (a : Bool) (z : StationCutList t S P) : Prop :=
  ∀ i, StationCutTest t (order a (stationCutIndex i)) (z i)

/-- The outside radius t may be fixed before the mark. The same regular Cauchy
pair on (0,t) gives the physical reading at radius b. Only compactly supported
tests strictly inside (0,t) enter the amplitude estimates. -/
def StationCauchy (c : Constants) (a : Bool) (t M : ℝ)
    (read : Amp → StationCutList b S P → Prop) : Prop :=
  ∃ X : Amp → StationCutList t S P,
    (∀ f, Annular f → ‖X f‖ ≤ M * normAmp (toEnergy c f) ∧
      ∃ q p : StationCutSlot S P → ℝ → ℝ, (∀ i, StationCutRegular t (q i) (p i)) ∧
        X f = stationCauchyCut t a q p ∧ read f (stationCauchyCut b a q p)) ∧
    ∃ u : StationCutList t S P → Amp,
      (∀ z, StationCauchyTest a z → Amplitude (u z) ∧ Amplitude (toEnergy c (u z)) ∧
        normAmp (toEnergy c (u z)) ≤ M * ‖z‖ ∧
        ∀ f, Annular f → (X f).form z = -2 * (pairAmp f (u z)).im) ∧
      ∀ z, StationCauchyTest a z → ∀ v, StationCauchyTest a v →
        -2 * (pairAmp (u z) (u v)).im = z.form v

/-- The price of passing through the rim depends only on the two radii
and their separation. It is independent of the readout and the angular list. -/
theorem stationCauchyBounds {D : ℝ} (hD : 1 ≤ D) :
    ∃ L ≥ (1:ℝ), ∀ {b t : ℝ} (hb : 0 < b), b ≤ D → b⁻¹ ≤ D → b < t →
      t-b ≤ D → (t-b)⁻¹ ≤ D → ∀ {c : Constants} {a : Bool} {M : ℝ}, 1 ≤ M →
      ∀ {S : Finset ModeIndex} {P : Finset StationPolarIndex}
        {read : Amp → StationCutList b S P → Prop}, StationCauchy c a t M read →
      ∃ Y : Amp → StationCutJoined hb a S P,
        StationCutBounds c (M*L) Y ∧ ∀ f, Annular f → read f (Y f).val.1.val := by
  obtain ⟨K,hK,collar⟩ := stationCollarLists hD
  refine ⟨Real.sqrt K,Real.one_le_sqrt.mpr hK,?_⟩
  intro b t hb hbD hbInv ht htD htInv c a M hM S P read h
  obtain ⟨d,hd,rfl⟩ : ∃ d : ℝ, 0 < d ∧ t = b+d :=
    ⟨t-b,sub_pos.mpr ht,by ring⟩
  rw [add_sub_cancel_left] at htD htInv
  obtain ⟨E,hE,hPair,restricts⟩ := collar hb hbD hbInv hd htD htInv (a := a) (S := S) (P := P)
  obtain ⟨X,hX,u,hu,hCCR⟩ := h
  have pull (f : Amp) (hf : Annular f) :
      ∃ x : StationCutJoined hb a S P, ‖x‖^2 ≤ K * ‖X f‖^2 ∧ read f x.val.1.val ∧
        ∀ z, StationJoinedPlateau z → (X f).form (E z) = stationJoinedForm x z := by
    obtain ⟨q,p,hqp,houter,hinner⟩ := (hX f hf).2
    obtain ⟨x,hNorm,hCut,hForm⟩ := restricts q p hqp
    rw [houter]
    refine ⟨x,hNorm,?_,hForm⟩
    have eq : x.val.1.val = stationCauchyCut b a q p := PiLp.ext hCut
    rwa [eq]
  choose! Y hNorm hRead hForm using pull
  refine ⟨Y,?_,hRead⟩
  exact stationCollarBounds hK hM X Y E (StationCauchyTest a)
    (fun f hf => (hX f hf).1) (fun f hf => ⟨hNorm f hf,hForm f hf⟩) hE hPair u hu hCCR

end QG.Scalar.Measurements.Stations
