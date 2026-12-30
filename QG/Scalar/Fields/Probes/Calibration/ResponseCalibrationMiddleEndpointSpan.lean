import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleBandBasis

/-! The literal localized endpoint belongs to the span of the undivided Wick probes. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Scalar.Laboratory
open private count_raw_memLp from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private sectorRep from QG.Boson.Completion
open private ambientWave ambientWave_rep from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private middleEndpointKernel middleEndpointKernel_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleKernelLimit
open private indexedModeProbe_one_prod wickKernel_one_rep from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleProductBasis
open private middle_joinedEndpoint middle_joinedEndpoint_memLp middle_joinedEndpoint_screen
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleEndpointScreen
open private middle_bandToScreen middle_mask_mem_bandSpan from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleBandTensor
open private middle_sector_modes_sections middle_scalarRead middle_scalarRead_rep middle_orderedRead
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleModeRead
open private middle_conjAmp middle_conj_valid middle_conj_support middle_conj_dense
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleBandBasis

universe u

private structure MiddleBandFamily where
  band : Set Space3
  measurable : MeasurableSet band
  index : Type u
  amp : index → Amp
  valid : ∀ a, Amplitude (amp a)
  support : ∀ a, ∀ᵐ q ∂volume, q ∉ band → amp a q = 0
  total : Dense (Submodule.span ℂ (range fun a => faceAmpOfBand (amp a) (valid a) (support a)) :
    Set (faceOneBodyBand band))

private theorem middle_family_amp_cast {F G : MiddleBandFamily.{u}}
    (h : F = G) (a : F.index) : F.amp a = G.amp (cast (congrArg MiddleBandFamily.index h) a) := by
  subst G
  rfl

private theorem middle_band_measurable (s : ℝ) : MeasurableSet (responseCalibrationBand s) :=
  measurableSet_Ico.preimage measurable_norm

set_option maxHeartbeats 1700000 in
/-- In the Lebesgue-momentum, counting-spin L² norm, the endpoint of two
valid original sectors paired over one common spectator lies in the
closed span on the five assigned annuli. The two ordered blocks carry
independently indexed modes, even when an annulus is repeated. -/
theorem responseCalibration_middleSupportedEndpoint_mem_bandSpan
    {J : Type*} {I : J → Type u} {l k m : ℕ} {u : Sector (l + m)} {v : Sector (k + m)}
    (hu : SymmetricSector u) (hv : SymmetricSector v)
    (e : ∀ j, I j → Amp) (he : ∀ j a, Amplitude (e j a))
    (P : Fin k → J) (Q : Fin l → J) (s : Fin 5 → ℝ) (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (hP : ∀ t a, ∀ᵐ q ∂volume, q ∉ responseCalibrationBand (s (ω (.inr t))) → e (P t) a q = 0)
    (hQ : ∀ t a, ∀ᵐ q ∂volume, q ∉ responseCalibrationBand (s (ω (.inl t))) → e (Q t) a q = 0)
    (hTP : ∀ t, Dense (Submodule.span ℂ (range fun a =>
      faceAmpOfBand (e (P t) a) (he (P t) a) (hP t a)) :
      Set (faceOneBodyBand (responseCalibrationBand (s (ω (.inr t)))))))
    (hTQ : ∀ t, Dense (Submodule.span ℂ (range fun a =>
      faceAmpOfBand (e (Q t) a) (he (Q t) a) (hQ t a)) :
      Set (faceOneBodyBand (responseCalibrationBand (s (ω (.inl t))))))) :
    responseCalibration_middleSupportedEndpoint (count_raw_memLp hu) (count_raw_memLp hv)
        (responseCalibration_middleBandSupport_measurable s ω) ∈
      (Submodule.span ℂ (range fun w : (∀ t, I (Q t)) × (∀ t, I (P t)) =>
        responseCalibrationWickKernel e he 1
          (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩))).topologicalClosure := by
  let FQ (t : Fin l) : MiddleBandFamily.{u} :=
    ⟨_, middle_band_measurable (s (ω (.inl t))), I (Q t), e (Q t), he (Q t), hQ t, hTQ t⟩
  let FP (t : Fin k) : MiddleBandFamily.{u} :=
    ⟨_, middle_band_measurable (s (ω (.inr t))), I (P t), fun a => middle_conjAmp (e (P t) a),
      fun a => middle_conj_valid (he (P t) a), fun a => middle_conj_support (hP t a),
      middle_conj_dense (e (P t)) (he (P t)) (hP t) (hTP t)⟩
  let F : Fin (l + k) → MiddleBandFamily.{u} := Fin.addCases FQ FP
  let A (j : Fin (l + k)) : Set Space3 := (F j).band
  let B (j : Fin (l + k)) (a : (F j).index) : faceOneBodyBand (A j) :=
    faceAmpOfBand ((F j).amp a) ((F j).valid a) ((F j).support a)
  let hA (j : Fin (l + k)) := (F j).measurable
  let W := responseCalibrationMiddleBandSupport s ω
  have hW : MeasurableSet W := responseCalibration_middleBandSupport_measurable s ω
  have hSupp (z : Modes l × Modes k) : (join z.1 z.2).1 ∈ univ.pi A ↔ z ∈ W := by
    change (∀ j ∈ univ, Fin.append z.1.1 z.2.1 j ∈ A j) ↔
      (∀ t, z.1.1 t ∈ (FQ t).band) ∧ (∀ t, z.2.1 t ∈ (FP t).band)
    constructor
    · intro h
      refine ⟨fun t => ?_, fun t => ?_⟩
      · simpa only [Fin.append_left, A, F, Fin.addCases_left] using
          h (Fin.castAdd k t) (mem_univ _)
      · simpa only [Fin.append_right, A, F, Fin.addCases_right] using
          h (Fin.natAdd l t) (mem_univ _)
    · rintro ⟨hq, hp⟩ j _
      cases j using Fin.addCases with
      | left t => simpa only [Fin.append_left, A, F, Fin.addCases_left] using hq t
      | right t => simpa only [Fin.append_right, A, F, Fin.addCases_right] using hp t
  let V := middle_joinedEndpoint u v
  have hV := middle_sector_modes_sections (middle_joinedEndpoint_memLp hu hv)
  let Z : dialOrderedSpace (l + k) :=
    ⟨ambientWave V hV, by
      filter_upwards [ambientWave_rep V hV, middle_joinedEndpoint_screen hu hv] with q hRep hScreen
      simpa only [hRep, V] using hScreen⟩
  let E := responseCalibration_middleSupportedEndpoint (count_raw_memLp hu) (count_raw_memLp hv) hW
  let T := middle_orderedRead l k
  have hEndpoint : T (dialOrderedMask hA Z) = E := by
    have hRep : sectorRep (dialOrderedMask hA Z : _) =ᵐ[volume] (univ.pi A).indicator V := by
      filter_upwards [dialOrderedMask_rep hA Z, ambientWave_rep V hV] with q hq hr
      by_cases hm : q ∈ univ.pi A
      · rw [hq, indicator_of_mem hm, indicator_of_mem hm]
        exact hr
      · rw [hq, indicator_of_notMem hm, indicator_of_notMem hm]
    have hE := ((middleEndpointKernel_memLp (count_raw_memLp hu) (count_raw_memLp hv)).indicator
      hW.nullMeasurableSet).coeFn_toLp
    apply Lp.ext
    filter_upwards [middle_scalarRead_rep (l := l) (k := k) (dialOrderedMask hA Z : _),
      ae_join hRep, hE] with z hz hr hez
    change E z = W.indicator (middleEndpointKernel (dm m) (fun z => raw u z.1 z.2)
      (fun z => raw v z.1 z.2)) z at hez
    change middle_scalarRead (dialOrderedMask hA Z : _) z = E z
    rw [hz, hr, hez]
    by_cases hm : z ∈ W
    · rw [indicator_of_mem ((hSupp z).2 hm), indicator_of_mem hm]
      dsimp only [V, middle_joinedEndpoint]
      rw [← joinEquiv_apply, MeasurableEquiv.symm_apply_apply]
    · have hNot : (join z.1 z.2).1 ∉ univ.pi A := fun h => hm ((hSupp z).1 h)
      rw [indicator_of_notMem hNot, indicator_of_notMem hm]
      rfl
  let K (w : (∀ t, I (Q t)) × (∀ t, I (P t))) :=
    responseCalibrationWickKernel e he 1
      (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩)
  let U := (Submodule.span ℂ (range K)).topologicalClosure
  have hGen (a : ∀ j, (F j).index) :
      T (dialOrderedPoint (l + k) (fun j => middle_bandToScreen (A j) (B j (a j)))) ∈ U := by
    have hLeft (t : Fin l) : F (Fin.castAdd k t) = FQ t := Fin.addCases_left t
    have hRight (t : Fin k) : F (Fin.natAdd l t) = FP t := Fin.addCases_right t
    let x (t : Fin l) : I (Q t) :=
      cast (congrArg MiddleBandFamily.index (hLeft t)) (a (Fin.castAdd k t))
    let y (t : Fin k) : I (P t) :=
      cast (congrArg MiddleBandFamily.index (hRight t)) (a (Fin.natAdd l t))
    let f (j : Fin (l + k)) := middle_bandToScreen (A j) (B j (a j))
    have hLeg (j : Fin (l + k)) : ∀ᵐ q : Shell (l + k) ∂volume,
        frameRep (f j : RealFrameAmbient) (q j) = (F j).amp (a j) (q j) :=
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (l + k) => (volume : Measure Space3)) j).ae
        (frameRep_ampLp ((F j).valid (a j)))
    have hProd : sectorRep (dialOrderedPoint (l + k) f : _) =ᵐ[volume]
        productSector (fun j => (F j).amp (a j)) := by
      filter_upwards [dialOrderedPoint_rep (l + k) f, ae_all_iff.mpr hLeg] with q hq hlegs
      rw [hq]
      funext p
      exact Finset.prod_congr rfl fun j _ => congrFun (hlegs j) (p j)
    have hIdent : T (dialOrderedPoint (l + k) f) = K (x, y) := by
      apply Lp.ext
      filter_upwards [middle_scalarRead_rep (l := l) (k := k) (dialOrderedPoint (l + k) f : _),
        ae_join hProd, wickKernel_one_rep e he (fun t => ⟨P t, y t⟩) (fun t => ⟨Q t, x t⟩)]
        with z h₁ h₂ h₃
      change middle_scalarRead (dialOrderedPoint (l + k) f : _) z = K (x, y) z
      rw [h₁, h₂, h₃]
      simp only [productSector, Removal.join, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
        indexedModeProbe_one_prod, map_prod, RCLike.conj_conj]
      congr 1
      · exact Finset.prod_congr rfl fun t _ => congrFun (congrFun
          (middle_family_amp_cast (hLeft t) (a (Fin.castAdd k t))) (z.1.1 t)) (z.1.2 t)
      · exact Finset.prod_congr rfl fun t _ => congrFun (congrFun
          (middle_family_amp_cast (hRight t) (a (Fin.natAdd l t))) (z.2.1 t)) (z.2.2 t)
    rw [show _ = K (x, y) from hIdent]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self (x, y)))
  let C := U.comap T.toLinearMap
  have hC : IsClosed (C : Set (dialOrderedSpace (l + k))) :=
    (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  have hSpan : Submodule.span ℂ (range fun a : ∀ j, (F j).index =>
      dialOrderedPoint (l + k) (fun j => middle_bandToScreen (A j) (B j (a j)))) ≤ C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hGen a
  have hZ := closure_minimal hSpan hC (middle_mask_mem_bandSpan hA B (fun j => (F j).total) Z)
  change T (dialOrderedMask hA Z) ∈ U at hZ
  rw [hEndpoint] at hZ
  exact hZ

end QG.Scalar.Fields
