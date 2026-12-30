import QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCubeBudget
import QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCutCenter

/-! Square-summed graph estimates for the exact Gaussian and vacuum words. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition QG.Spectral QG.Scalar.Fields
open Canonical.BH.Calibration
open QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private calibrationNativeComovingCut_eq_truncation calibrationNativeComovingCut_weight
  calibrationNativeComovingCut_valid calibrationNativeComovingCut_contract
  from QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCutCenter

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem calibrationNativeCoreCarrier {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
    (κ : Density (fockCarrier x.F (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl x.F (carrier D) f) =
        Complex.exp (-(gaussian p n T f / 2 : ℝ) : ℂ)) (m : ℕ) :
    ∃ u : Idle x.H ℕ, ∀ j,
      Graph ((S.fock c.hbar).energy.power m) (κ.vec j : x.H.E) (u j) := by
  obtain ⟨u, hu, hsum⟩ := installedCarrier_power_columns x.F c.quantum.le D κ hκ
    (L := 1) zero_lt_one m (Nat.cast_nonneg _)
  refine ⟨⟨u, memℓp_gen (by simpa using hsum)⟩, fun j => ?_⟩
  have ht := hu j
  change Graph (x.F.energy.power m) (x.F.scaling 1 (κ.vec j : x.H.E)) (u j) at ht
  have hE : x.F.energy = (S.fock c.hbar).energy := congrArg Fock.energy hF
  have hScale : x.F.scaling 1 (κ.vec j : x.H.E) = (κ.vec j : x.H.E) :=
    (congrArg (fun G : Fock x.H c.hbar => G.scaling 1 (κ.vec j : x.H.E)) hF).trans
      (by rw [show (S.fock c.hbar).scaling 1 = S.scaling 1 from rfl, S.scaling_one])
  rw [hE, hScale] at ht
  exact ht

private theorem calibrationNativeCoreVacuum {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) : x.F.o ∈ movingEnergyCore (S.fock c.hbar).energy := by
  apply (Submodule.mem_iInf _).mpr
  intro m
  have h := Fields.vacuum_power x (m : ℝ)
  rw [show x.o = x.F.o from x.Q.vacuum, show x.F.energy = (S.fock c.hbar).energy from
    congrArg Fock.energy hF] at h
  exact h.1

private theorem calibrationNativeComovingCut_budget (L : ℝ) {f : Amp} (m : ℕ)
    (h : Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp (labelWeight m) (calibrationNativeComovingCut L f)) ∧
      normAmp (weightAmp (labelWeight m) (calibrationNativeComovingCut L f)) ≤
        normAmp (weightAmp (labelWeight m) f) := by
  rw [calibrationNativeComovingCut_weight]
  exact ⟨calibrationNativeComovingCut_valid L h, calibrationNativeComovingCut_contract L h⟩

/-- For a fixed original carrier, the moved estimate is square-summable
and the fresh estimate acts on the true vacuum. The normalized labels are
cut only at the prescribed physical upper frequency. -/
theorem calibrationNativeCenteredPower_carrierColumns {c : Constants} {x : Realized c}
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (p : ℕ)
    {U V M : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {priorLaw : Prior} {n : ℕ} {T : Tangent} (D : Difference priorLaw n T)
      (κ : Density (fockCarrier x.F (carrier D))),
      (∀ f, Amplitude f → ampLp f ∈ carrier D →
        κ.read (carrierWeyl x.F (carrier D) f) =
          Complex.exp (-(gaussian priorLaw n T f / 2 : ℝ) : ℂ)) →
      (∃ u : Idle x.H ℕ,
        (∀ j, Graph ((S.fock c.hbar).energy.power p) (κ.vec j : x.H.E) (u j)) ∧ ‖u‖ ≤ M) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {fₘ f𝒻 s : Amp},
      (∀ f ∈ ({fₘ, f𝒻} : Set Amp), Amplitude f ∧
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) ∧
        normAmp (weightAmp (labelWeight (p+1)) f) ≤ U ∧
        normAmp (weightAmp (labelWeight (2*(p+1)+1)) f) ≤ U) →
      Amplitude s → (∀ m, Amplitude (weightAmp (labelWeight m) s)) →
      normAmp (weightAmp (labelWeight (p+2)) s) ≤ V →
      let gₘ := calibrationNativeTruncatedLabel L (dilate L (L • fₘ))
      let g𝒻 := calibrationNativeTruncatedLabel L (dilate L (L • f𝒻))
      let bₘ := selectedReceiverCenterEnergy E L gₘ
      let b𝒻 := selectedReceiverCenterEnergy E L g𝒻
      let ρ := installCarrierDensity x.F (carrier D) κ L
      ∃ zₘ : Idle x.H ℕ, ∃ z𝒻 : x.H.E,
        (∀ j, Graph (x.F.energy.mult fun e => ((e-L*bₘ : ℝ) : ℂ)^p)
          (E.W S B gₘ (x.F.D (dilate L s) (ρ.vec j))) (zₘ j)) ∧
        Graph (x.F.energy.mult fun e => ((e-L*b𝒻 : ℝ) : ℂ)^p) (E.W S B g𝒻 x.F.o) z𝒻 ∧
        ‖zₘ‖ + ‖z𝒻‖ ≤ C * L^(((p : ℝ)+1)/20) := by
  obtain ⟨C, hC, hCentered⟩ := calibrationNativeCenteredPower_budget E S B hF p hU hV
  refine ⟨C * (1 + M + ‖x.F.o‖), by positivity, ?_⟩
  intro priorLaw n T D κ hκ hInput
  obtain ⟨u, hu, huN⟩ := hInput
  have hCore (j : ℕ) : (κ.vec j : x.H.E) ∈ movingEnergyCore (S.fock c.hbar).energy := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨u, hu⟩ := calibrationNativeCoreCarrier S hF D κ hκ m
    exact (hu j).1
  let hVac := calibrationNativeCoreVacuum S hF
  have hVacN : movingCorePower (S.fock c.hbar).energy p ⟨x.F.o, hVac⟩ = x.F.o := by
    apply graphUnique (movingCorePower_graph _ p ⟨x.F.o, hVac⟩)
    have h := Fields.vacuum_power x p
    rw [show x.o = x.F.o from x.Q.vacuum, show x.F.energy = (S.fock c.hbar).energy from
      congrArg Fock.energy hF] at h
    exact h
  intro L hL fₘ f𝒻 s hf hs hsW hsN gₘ g𝒻 bₘ b𝒻 ρ
  let K := C * L^(((p : ℝ)+1)/20)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hL₀ := zero_lt_one.trans_le hL
  have hgₘ : dilate L (L • calibrationNativeComovingCut L fₘ) = gₘ :=
    calibrationNativeComovingCut_eq_truncation hL₀ fₘ
  have hg𝒻 : dilate L (L • calibrationNativeComovingCut L f𝒻) = g𝒻 :=
    calibrationNativeComovingCut_eq_truncation hL₀ f𝒻
  have hAt (j : ℕ) : ∃ z : x.H.E,
      Graph (x.F.energy.mult fun e => ((e-L*bₘ : ℝ) : ℂ)^p)
        (E.W S B gₘ (x.F.D (dilate L s) (ρ.vec j))) z ∧ ‖z‖ ≤ K * ‖u j‖ := by
    obtain ⟨hm, hmW, hm₄, hm₉⟩ := hf fₘ (by simp)
    obtain ⟨z, hz, hzN⟩ := hCentered hL (calibrationNativeComovingCut_valid L hm)
      (fun m => (calibrationNativeComovingCut_budget L m (hmW m)).1)
      ((calibrationNativeComovingCut_budget L (p+1) (hmW (p+1))).2.trans hm₄)
      ((calibrationNativeComovingCut_budget L (2*(p+1)+1) (hmW (2*(p+1)+1))).2.trans hm₉)
      hs hsW hsN (hCore j)
    rw [graphUnique (movingCorePower_graph _ p ⟨_, hCore j⟩) (hu j)] at hzN
    refine ⟨z, ?_, hzN⟩
    rw [hgₘ] at hz
    have hv : ρ.vec j = S.scaling L (κ.vec j : x.H.E) := by
      change x.F.scaling L (κ.vec j : x.H.E) = _
      exact congrArg (fun A : Fock x.H c.hbar => A.scaling L (κ.vec j : x.H.E)) hF
    simpa only [bₘ, hv] using hz
  choose f hz hfN using hAt
  have hsum : Summable (fun j => ‖f j‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
      ((idleSquare u).summable.mul_left (K^2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hfN j) 2
  let zₘ : Idle x.H ℕ := ⟨f, memℓp_gen (by simpa using hsum)⟩
  have hzN : ‖zₘ‖ ≤ K * ‖u‖ := idleBound hK hfN
  obtain ⟨hFr, hFrW, hFr₄, hFr₉⟩ := hf f𝒻 (by simp)
  have hZero (m : ℕ) : weightAmp (labelWeight m) (0 : Amp) = 0 := by
    funext k
    exact smul_zero _
  obtain ⟨z𝒻, hGraph, hNorm⟩ := hCentered hL (s := 0) (calibrationNativeComovingCut_valid L hFr)
    (fun m => (calibrationNativeComovingCut_budget L m (hFrW m)).1)
    ((calibrationNativeComovingCut_budget L (p+1) (hFrW (p+1))).2.trans hFr₄)
    ((calibrationNativeComovingCut_budget L (2*(p+1)+1) (hFrW (2*(p+1)+1))).2.trans hFr₉)
    zero_amplitude (fun m => by rw [hZero]; exact zero_amplitude)
    (by rwa [hZero, normAmp_zero]) hVac
  have hV₀ : S.scaling L x.F.o = x.F.o := by
    have he : x.F.o = S.vac := congrArg (fun F : Fock x.H c.hbar => F.o) hF
    rw [he, S.scaling_vac hL₀]
  have hD₀ : x.F.D (dilate L 0) x.F.o = x.F.o := by
    have he : dilate L (0 : Amp) = 0 := by funext k i; simp [dilate]
    rw [he]
    have hD : x.F.D (0 : Amp) = S.displacement 0 := by rw [hF]; rfl
    rw [hD, S.displacement_zero]
  rw [hg𝒻, hV₀, hD₀] at hGraph
  rw [hVacN] at hNorm
  refine ⟨zₘ, z𝒻, hz, hGraph, ?_⟩
  calc
    _ ≤ K * ‖u‖ + K * ‖x.F.o‖ := add_le_add hzN hNorm
    _ ≤ K * (1 + M + ‖x.F.o‖) := by
      rw [mul_add, mul_add]
      have hUM := mul_le_mul_of_nonneg_left huN hK
      linarith
    _ = _ := by dsimp only [K]; ring

/-- For a fixed original carrier, the moved estimate is square-summable
and the fresh estimate acts on the true vacuum. The normalized labels are
cut only at the prescribed physical upper frequency. -/
theorem calibrationNativeCube_carrierColumns {c : Constants} {x : Realized c}
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {U V M : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ {p : Prior} {n : ℕ} {T : Tangent} (D : Difference p n T)
      (κ : Density (fockCarrier x.F (carrier D))),
      (∀ f, Amplitude f → ampLp f ∈ carrier D →
        κ.read (carrierWeyl x.F (carrier D) f) =
          Complex.exp (-(gaussian p n T f / 2 : ℝ) : ℂ)) →
      (∃ u : Idle x.H ℕ,
        (∀ j, Graph ((S.fock c.hbar).energy.power 3) (κ.vec j : x.H.E) (u j)) ∧ ‖u‖ ≤ M) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {fₘ f𝒻 s : Amp},
      (∀ f ∈ ({fₘ, f𝒻} : Set Amp), Amplitude f ∧
        (∀ m, Amplitude (weightAmp (labelWeight m) f)) ∧
        normAmp (weightAmp (labelWeight 4) f) ≤ U ∧
        normAmp (weightAmp (labelWeight 9) f) ≤ U) →
      Amplitude s → (∀ m, Amplitude (weightAmp (labelWeight m) s)) →
      normAmp (weightAmp (labelWeight 5) s) ≤ V →
      let gₘ := calibrationNativeTruncatedLabel L (dilate L (L • fₘ))
      let g𝒻 := calibrationNativeTruncatedLabel L (dilate L (L • f𝒻))
      let bₘ := selectedReceiverCenterEnergy E L gₘ
      let b𝒻 := selectedReceiverCenterEnergy E L g𝒻
      let ρ := installCarrierDensity x.F (carrier D) κ L
      ∃ zₘ : Idle x.H ℕ, ∃ z𝒻 : x.H.E,
        (∀ j, Graph (x.F.energy.mult fun e => ((e-L*bₘ : ℝ) : ℂ)^3)
          (E.W S B gₘ (x.F.D (dilate L s) (ρ.vec j))) (zₘ j)) ∧
        Graph (x.F.energy.mult fun e => ((e-L*b𝒻 : ℝ) : ℂ)^3) (E.W S B g𝒻 x.F.o) z𝒻 ∧
        ‖zₘ‖ + ‖z𝒻‖ ≤ C * L^(39/20 : ℝ) := by
  obtain ⟨C,hC,hPower⟩ := calibrationNativeCenteredPower_carrierColumns E S B hF 3 hU hV hM
  refine ⟨C,hC,?_⟩
  intro p n T D κ hκ hThird L hL fₘ f𝒻 s hf hs hsW hsN gₘ g𝒻 bₘ b𝒻 ρ
  obtain ⟨zₘ,z𝒻,hzₘ,hz𝒻,hBound⟩ := hPower D κ hκ hThird hL hf hs hsW hsN
  have hExponent : ((3 : ℝ)+1)/20 ≤ 39/20 := by norm_num
  exact ⟨zₘ,z𝒻,hzₘ,hz𝒻,hBound.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExponent) hC.le)⟩

end QG.Scalar.Geometry
