import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalOpening
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayTests

/-! The actual opening at a fixed momentum label. The local part
uses the clipped shell sum and two position estimates on unguarded columns. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering Witness Canonical.RadialDelay QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000

/-- The price already imposed on the ordered pair pays the two
incident bounds needed for the comparison on the inner arc. -/
theorem newton_ray_incident {c : Constants} {s : Schedule} {visible : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {b L p θ A : ℝ} {x y : Amp} (hL : 1 ≤ L) (hp : 17 ≤ p) (hA : A ≤ L^(1/4:ℝ))
    (pair : NewtonColourPair c s visible stage K H near false b L p ((1 + L^θ)^p) A x y) :
    Amplitude x ∧ (∀ j, Amplitude (weightAmp (labelWeight j) x)) ∧
    Amplitude (toEnergy c x) ∧ b ≤ normAmp (toEnergy c x)^2 ∧
    let E := completedSectors.jointEnergy c.hbar 1
    ∀ {v}, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
      E.P (Iic (L^(1/8:ℝ))) v = v ∧ E.graphBound 16 v (L^(1/4:ℝ)) := by
  obtain ⟨f,g,M,N,hx,_,_,hM,hN,price,⟨hf,_,test⟩,_⟩ := pair
  subst x
  obtain ⟨hw,he,hb,_⟩ := test 0 left_mem_uIcc
  refine ⟨hf 0,hw,he,hb,?_⟩
  intro E v hv hvN
  have hL₀ := zero_lt_one.trans_le hL
  have hP : 0 < (1 + L^θ)^p := by positivity
  have hPrice : (1 + L^θ)^p ≤ L^(1/4:ℝ) :=
    (le_mul_of_one_le_right hP.le (Real.one_le_exp (by positivity : 0 ≤ M+1))).trans
      ((le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity : 0 ≤ N+1))).trans
        (price.trans hA))
  have hθ : L^θ ≤ L^(1/8:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (1 + L^θ)^2 :=
        pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2
      _ ≤ (1 + L^θ)^p := by
        rw [← Real.rpow_natCast _ 2]
        exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity))
          (by norm_num; linarith only [hp])
      _ ≤ L^(1/4:ℝ) := hPrice
      _ = _ := by rw [← Real.rpow_mul_natCast hL₀.le]; norm_num
  have hE := completedSectors.joint_nonnegative c.quantum zero_le_one
  obtain ⟨z,hz,hzN⟩ := newton_projected_power hE (by linarith : 0 ≤ p)
    (by positivity : 0 ≤ L^θ) v
  rw [show (completedSectors.jointEnergy c.hbar 1).P (Iic (L^θ)) v = v from hv] at hz
  obtain ⟨w,hw,hwN⟩ := powerMono hE (by linarith : (16:ℝ) ≤ p) hz
  refine ⟨?_,w,hw,hwN.trans (hzN.trans ((mul_le_of_le_one_right hP.le hvN).trans hPrice))⟩
  have h := outer_projection_of_subset E (I := Iic (L^θ)) measurableSet_Iic
    measurableSet_Iic (Iic_subset_Iic.mpr hθ) v
  rwa [hv] at h

/-- On every fixed entrance label the count constant can depend on
the actual coherent mean. No guard or count-tail test remains. -/
theorem newton_ray_opening_rows {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert}
    {H₀ Hg : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T₀ Tg : Bool → ℕ → Op completedHilbert} {C B b : ℝ}
    {U₀ Ug : FactorMap (elementaryBoundary c)}
    {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (spectators : ∀ i, NewtonRaySpectators c visible (K i))
    (localRows : FromRows c s visible first stage K H₀ near T₀ C B U₀.map)
    (globalRows : FromRows c s visible first stage K Hg near Tg C B Ug.map)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (raw : ∀ i, Raw c visible first stage (K i) (H₀ i) C)
    (rows : NewtonRaySum Z H₀)
    (localForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (K i) (H₀ i) near d)
    (globalForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (K i) (Hg i) near d)
    (growth : Tendsto stage atTop atTop) (hb : 0 < b) (x : Amp) :
    ∀ᶠ L : ℝ in atTop, ∀ {p θ : ℝ} {y : Amp}, 320 ≤ p →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (z : Amp) := (completedSectors.displacement (L • z)).trans (completedSectors.scaling L)
      NewtonColourPair c s visible stage K Hg near false b L p ((1 + L^θ)^p) (L^(1/4:ℝ)) x y →
      ∀ v, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
      NewtonRayPosition c s visible first stage K near D L x v →
        let u := (U y).symm ((Z.regular (U₀.inverse.trans Ug)).map (U x v))
        ‖u - E.P (Iic (L^(1/256:ℝ))) u‖ ≤ L^(-(7/8):ℝ) := by
  let a := (pairAmp x (weightAmp (fun k => c.hbar * ‖k‖ + 1) x)).re
  have hA : 0 < max 1 (a + 1) := zero_lt_one.trans_le (le_max_left _ _)
  have hUpper : 0 < normAmp (toEnergy c x)^2 + 1 := by positivity
  have smooth := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop
    (normAmp (weightAmp (labelWeight 65) x))
  filter_upwards [eventually_ge_atTop (1:ℝ),smooth,
    newton_ray_tests_rows (R := 1) (H := H₀) (s := s) le_rfl rotation spectators
      pos hC hidden raw rows growth hA hb hUpper,
    newton_local_opening (U₀ := U₀) (Ug := Ug) rotation localRows globalRows pos hC hB
      hidden raw localForm globalForm hb] with L hL h65 tests opening
  intro p θ y hp E U pair v hv hvN hTest
  obtain ⟨hf,hw,_,he,hInput⟩ := newton_ray_incident hL (by linarith) le_rfl pair
  obtain ⟨hv',hvG⟩ := hInput hv hvN
  exact opening hp pair v hv hvN (tests hf hw (by simpa only [one_mul] using h65) (le_max_right _ _)
    he (le_add_of_nonneg_right zero_le_one) hv' hvN hvG hTest)

/-- Specialization to the band lifts of the common rows. -/
theorem newton_ray_opening {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ∀ i : ℕ, Op (bandSpace c {p | frequency c p < (r i ^ 4)⁻¹})}
    {H₀ Hg : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T₀ Tg : Bool → ℕ → Op completedHilbert} {C B b : ℝ}
    {U₀ Ug : FactorMap (elementaryBoundary c)}
    {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube q ε j₀ W}
    {D : Bool → NewtonLocalGroup c}
    (rotation : NewtonLocalRotation Z D)
    (localRows : FromRows c s visible first stage (fun i => hiddenLift c (K i)) H₀ near T₀ C B U₀.map)
    (globalRows : FromRows c s visible first stage (fun i => hiddenLift c (K i)) Hg near Tg C B Ug.map)
    (pos : Position c first near) (hC : 0 ≤ C) (hB : 0 < B)
    (hidden : ∀ i, Hidden c visible (hiddenLift c (K i)) C)
    (raw : ∀ i, Raw c visible first stage (hiddenLift c (K i)) (H₀ i) C)
    (rows : NewtonRaySum Z H₀)
    (localForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (hiddenLift c (K i)) (H₀ i) near d)
    (globalForm : ∀ i, ∀ᶠ d : ℝ in atTop,
      NewtonColourRawForm c s visible first stage (hiddenLift c (K i)) (Hg i) near d)
    (growth : Tendsto stage atTop atTop) (hb : 0 < b) (x : Amp) :
    ∀ᶠ L : ℝ in atTop, ∀ {p θ : ℝ} {y : Amp}, 320 ≤ p →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (z : Amp) := (completedSectors.displacement (L • z)).trans (completedSectors.scaling L)
      let T := fun i => hiddenLift c (K i)
      NewtonColourPair c s visible stage T Hg near false b L p ((1 + L^θ)^p) (L^(1/4:ℝ)) x y →
      ∀ v, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
      NewtonRayPosition c s visible first stage T near D L x v →
        let u := (U y).symm ((Z.regular (U₀.inverse.trans Ug)).map (U x v))
        ‖u - E.P (Iic (L^(1/256:ℝ))) u‖ ≤ L^(-(7/8):ℝ) :=
  newton_ray_opening_rows (U₀ := U₀) (Ug := Ug) rotation
    (fun i => newton_ray_spectators_lift c visible (K i)) localRows globalRows pos hC hB
    hidden raw rows localForm globalForm growth hb x

end QG.Scalar.Laboratory
