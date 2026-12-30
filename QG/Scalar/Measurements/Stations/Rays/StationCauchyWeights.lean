import QG.Scalar.Measurements.Stations.Rays.StationCauchyForm
import QG.Scalar.Measurements.Stations.Rays.StationCauchySize
import QG.Scalar.Measurements.Stations.Rays.StationCauchyPrice
import QG.Scalar.Measurements.Stations.Rays.StationCauchyNorm

/-! Both physical weights on compact data give the ordinary ball estimates. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry Fields QG.Scalar.Laboratory

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {b t M : ℝ} {a : Bool} {S : Finset ModeIndex} {P : Finset StationPolarIndex}

local notation "Data" => StationCutSlot S P → ℝ → ℝ

/-- The positive and negative restored energy estimates are both on compact
smooth tests. The lower-order norm uses the dual of the ordinary energy under
the equatorial form. The input f needs regularity and identification only. -/
def StationCauchyWeights (c : Constants) (a : Bool) (t M : ℝ)
    (read : Amp → StationCutList b S P → Prop) : Prop :=
  ∃ q p : Amp → Data,
    (∀ f, Annular f → (∀ i, StationCutRegular t (q f i) (p f i)) ∧
      read f (stationCauchyCut b a (q f) (p f))) ∧
    ∃ u : (Data) → (Data) → Amp,
      (∀ g r, StationCauchySmooth t g r →
        Amplitude (u g r) ∧ Amplitude (toEnergy c (u g r)) ∧ Amplitude (toAmp c (u g r)) ∧
        normAmp (toEnergy c (u g r)) ≤ M * stationCauchySize t a g r ∧
        (∀ L ≥ (0:ℝ), (∀ F P : Data, (∀ i, StationCutRegular t (F i) (P i)) →
          |stationCauchyForm t F P g r| ≤ L * stationCauchySize t a F P) →
          normAmp (toAmp c (u g r)) ≤ M * L) ∧
        ∀ f, Annular f → stationCauchyForm t (q f) (p f) g r = -2 * (pairAmp f (u g r)).im) ∧
      ∀ g r, StationCauchySmooth t g r → ∀ h s, StationCauchySmooth t h s →
        -2 * (pairAmp (u g r) (u h s)).im = stationCauchyForm t g r h s

/-- The same loss works simultaneously for every finite angular set. -/
theorem StationCauchyWeights.cauchy (ht : 0 < t) (hM : 1 ≤ M)
    {read : Amp → StationCutList b S P → Prop} (h : StationCauchyWeights c a t M read) :
    StationCauchy c a t (M * max (1+t) (2*Real.sqrt 5)) read := by
  classical
  obtain ⟨q,p,pair,u,price,ccr⟩ := h
  let C := max (1+t) (2*Real.sqrt 5)
  have hM₀ := zero_le_one.trans hM
  have inside (f : Amp) (hf : Annular f) :
      ∃ y : StationCutInside ht a S P, y.val = stationCauchyCut t a (q f) (p f) := by
    refine ⟨⟨_,(stationCutProduct_mem ht a _).2 ?_⟩,rfl⟩
    exact fun i => stationCutSpace_mem ht _ ((pair f hf).1 i)
  choose! X hX using inside
  choose! g r smooth rep using fun (z : StationCutList t S P) (hz : StationCauchyTest a z) =>
    stationCauchyRepresentative hz
  let v (z : StationCutList t S P) := u (g z) (r z)
  have reading (z : StationCutList t S P) (hz : StationCauchyTest a z) (f : Amp) (hf : Annular f) :
      (X f).val.form z = -2 * (pairAmp f (v z)).im := by
    have eq := stationCauchyForm_eq ht a (pair f hf).1 (smooth z hz).regular
    rw [rep z hz,← hX f hf] at eq
    exact eq.trans ((price _ _ (smooth z hz)).2.2.2.2.2 f hf)
  have weak (z : StationCutList t S P) (hz : StationCauchyTest a z) :
      Amplitude (v z) ∧ Amplitude (toAmp c (v z)) ∧
      (∀ L ≥ (0:ℝ), (∀ y : StationCutInside ht a S P, |y.val.form z| ≤ L * ‖y‖) →
        normAmp (toAmp c (v z)) ≤ (M*Real.sqrt 5)*L) ∧
      ∀ f, Annular f → (X f).val.form z = -2 * (pairAmp f (v z)).im := by
    obtain ⟨hv,_,hl,_,dual,_⟩ := price _ _ (smooth z hz)
    refine ⟨hv,hl,?_,reading z hz⟩
    intro L hL bound
    rw [mul_assoc, mul_comm (Real.sqrt 5) L]
    apply dual _ (mul_nonneg hL (Real.sqrt_nonneg _))
    intro F P' reg
    let Y : StationCutInside ht a S P := ⟨stationCauchyCut t a F P',
      (stationCutProduct_mem ht a _).2 (fun i => stationCutSpace_mem ht _ (reg i))⟩
    rw [← stationCauchyForm_eq ht a reg (smooth z hz).regular,rep z hz,mul_assoc]
    exact (bound Y).trans (mul_le_mul_of_nonneg_left (stationCauchySize_bound ht a F P' reg).1 hL)
  have direct := stationCauchyPrice c (fun (y : StationCutInside ht a S P) z => y.val.form z)
    (StationCauchyTest a) X v weak
  refine ⟨fun f => (X f).val,?_,v,?_,?_⟩
  · intro f hf
    refine ⟨?_,q f,p f,(pair f hf).1,hX f hf,(pair f hf).2⟩
    have hE : 0 ≤ normAmp (toEnergy c f) := Real.sqrt_nonneg _
    have hC : 2*(M*Real.sqrt 5) ≤ M*C := by
      rw [← mul_assoc, mul_comm (2:ℝ) M, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) hM₀
    exact (stationCauchyNorm ht a (X f) (by positivity) (direct f hf)).trans
      (mul_le_mul_of_nonneg_right hC hE)
  · intro z hz
    obtain ⟨hv,hh,_,energy,_,_⟩ := price _ _ (smooth z hz)
    refine ⟨hv,hh,?_,reading z hz⟩
    have hsize := (stationCauchySize_bound ht a _ _ (smooth z hz).regular).2
    rw [rep z hz] at hsize
    rw [mul_assoc]
    exact energy.trans (mul_le_mul_of_nonneg_left
      (hsize.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))) hM₀)
  · intro z hz w hw
    have eq := stationCauchyForm_eq ht a (smooth z hz).regular (smooth w hw).regular
    rw [rep z hz,rep w hw] at eq
    exact (ccr _ _ (smooth z hz) _ _ (smooth w hw)).trans eq.symm

end QG.Scalar.Measurements.Stations
