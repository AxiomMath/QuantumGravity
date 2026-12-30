import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningFamily
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel

/-! Uniform launch energy tests on compact finite-plane families. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Witness Boson Fields QG.Approximation
open QG.Geometry (testDerivatives testDerivatives_apply weightTest weightTest_apply)
open QG.Boson.Labels (sliceComponent)
open QG.Scalar.Geometry (energyData_smul xNorm_eq_of_ae)
open private position_energyData velocity_energyData from QG.Canonical.EnergyLabels
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants}

private theorem compactSliceBound (K : Set Label) (hK : IsCompact K) (B : Label →L[ℝ] Slice)
    (m d : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ z ∈ K, ∀ (w : Fin m → Axis) i r,
      |spatialDerivative (sliceComponent i (B z)) (List.ofFn w) r| * bracket r ^ d ≤ M := by
  classical
  let F (j : (Fin m → Axis) × ScalarModel.Component) :=
    weightTest (d : ℝ) ∘L testDerivatives (List.ofFn j.1) ∘L sliceComponent j.2 ∘L B
  let p := SchwartzMap.seminorm ℝ (E := Space3) (F := ℝ) 0 0
  have hp : Continuous p := (schwartz_withSeminorms ℝ Space3 ℝ).continuous_seminorm (0,0)
  have hb (j : (Fin m → Axis) × ScalarModel.Component) : ∃ M, ∀ z ∈ K, p (F j z) ≤ M := by
    obtain ⟨M, hM⟩ := (hK.image (hp.comp (F j).continuous)).bddAbove
    exact ⟨M, fun z hz => hM (mem_image_of_mem _ hz)⟩
  choose M hM using hb
  refine ⟨∑ j, max 0 (M j), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro z hz w i r
  let j := (w,i)
  have h := SchwartzMap.norm_le_seminorm ℝ (F j z) r
  have hpoint : F j z r =
      bracket r ^ d * spatialDerivative (sliceComponent i (B z)) (List.ofFn w) r := by
    change weightTest (d : ℝ) (testDerivatives (List.ofFn w) (sliceComponent i (B z))) r = _
    rw [weightTest_apply, testDerivatives_apply, Real.rpow_natCast]
    rfl
  have hbracket : 0 ≤ bracket r ^ d := pow_nonneg (Real.sqrt_nonneg _) _
  rw [hpoint, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hbracket, mul_comm] at h
  exact h.trans ((hM j z hz).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun k _ => le_max_left 0 (M k)) (Finset.mem_univ j))))

private theorem compactDataBound {n : ℕ} (z : Fin n → Label) (K : Set Label)
    (hK : IsCompact K) (hSpan : K ⊆ Submodule.span ℝ (range z)) (m : ℕ) :
    ∃ M ≥ (0 : ℝ), ∀ a ∈ K, uniformData m M (energyData c a) := by
  let V := Submodule.span ℝ (range z)
  have hCompact : IsCompact ((Subtype.val : V → Label) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun a ha => ⟨⟨a, hSpan ha⟩, rfl⟩)
  let L : V →ₗ[ℝ] RealFrameAmbient :=
    { toFun := fun a => ampLp (xWeight m (energyData c a))
      map_add' := by
        intro a b
        have h : xWeight m (energyData c ((a + b : V) : Label)) =
            xWeight m (energyData c a) + xWeight m (energyData c b) := by
          change xWeight m (energyData c ((a : Label) + (b : Label))) = _
          rw [energyData_add]
          funext k
          exact smul_add ..
        rw [h, ampLp_add (Canonical.CarrierLabels.smoothLabels c a m)
          (Canonical.CarrierLabels.smoothLabels c b m)]
      map_smul' := by
        intro s a
        rw [RingHom.id_apply]
        have h : xWeight m (energyData c ((s • a : V) : Label)) =
            (s : ℂ) • xWeight m (energyData c a) := by
          change xWeight m (energyData c (s • (a : Label))) = _
          rw [energyData_smul]
          funext k
          change bracket k ^ m • (s • energyData c a k) =
            (s : ℂ) • (bracket k ^ m • energyData c a k)
          rw [Complex.coe_smul, smul_comm (bracket k ^ m) s]
        rw [h, ampLp_smul _ (Canonical.CarrierLabels.smoothLabels c a m)]
        rfl }
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite _ (finite_range z)
  obtain ⟨B, hB⟩ := hCompact.exists_bound_of_continuousOn
    L.continuous_of_finiteDimensional.continuousOn
  obtain ⟨P, hP, hPos⟩ := compactSliceBound K hK (ContinuousLinearMap.fst ℝ Slice Slice) m (m+1)
  obtain ⟨Q, _, hVel⟩ := compactSliceBound K hK (ContinuousLinearMap.snd ℝ Slice Slice) m (m+2)
  refine ⟨max B (max P Q), hP.trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro a ha
  refine ⟨?_, fun l i r => ?_⟩
  · have h := hB (⟨a,hSpan ha⟩ : V) ha
    change ‖ampLp (xWeight m (energyData c a))‖ ≤ B at h
    rw [ampLp_norm (Canonical.CarrierLabels.smoothLabels c a m)] at h
    exact h.trans (le_max_left _ _)
  · rw [position_energyData, velocity_energyData]
    exact ⟨(hPos a ha l i r).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hVel a ha l i r).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The full compact finite-plane label family gives a good family of
single kicks and zero waits with a common restart margin. -/
theorem opening_goodFamily {x : Realized c} (e : Canonical.Background x)
    {n : ℕ} (z : Fin n → Label) (K : Set Label)
    (hK : IsCompact K) (hSpan : K ⊆ Submodule.span ℝ (range z))
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) e.small)
    (hsize : ∀ a ∈ K, xNorm 6 (energyData c a) ≤ δ) :
    Canonical.GoodFamily e ((fun a => [(a,(0:ℝ))]) '' K) := by
  left
  refine ⟨?_, ?_, ?_⟩
  · let F : Label → Fin 1 → Label × ℝ := fun a _ => (a,0)
    have hF : Continuous F := continuous_pi fun _ => continuous_id.prodMk continuous_const
    refine ⟨1, F '' K, hK.image hF, ?_⟩
    rw [Set.image_image]
    rfl
  · let η := min (e.small - δ) e.time
    have hη : 0 < η := lt_min (sub_pos.mpr hδ.2) e.positive.2.2.1
    refine ⟨η, hη, ?_⟩
    rintro _ ⟨a,ha,rfl⟩ i
    have hre : Canonical.restart e [(a,(0:ℝ))] i = energyData c a := by
      simp [Canonical.restart, Canonical.follow]
    rw [hre]
    refine ⟨Canonical.CarrierLabels.smoothLabels c _, δ, hδ.1, hsize a ha, ?_, ?_⟩
    · have := min_le_left (e.small - δ) e.time
      dsimp only [η]
      linarith
    · simp [η]
  · intro m
    obtain ⟨B,hB,hData⟩ := compactDataBound (c := c) z K hK hSpan m
    refine ⟨B, ?_⟩
    rintro _ ⟨a,ha,rfl⟩ h hh
    rcases hh with rfl | ⟨i,hi,t,_,rfl⟩
    · have hp (j : ScalarModel.Component) : position (0 : Amp) j = 0 := by
        rw [← QG.Scalar.Geometry.energyData_zero c, position_energyData]
        simp
      have hv (j : ScalarModel.Component) : velocity (0 : Amp) j = 0 := by
        rw [← QG.Scalar.Geometry.energyData_zero c, velocity_energyData]
        simp
      simpa [Canonical.follow, uniformData, hp, hv, QG.Geometry.spatialDerivative_zero] using hB
    · have hi₀ : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      have hflow : Canonical.follow e (prefixAt [(a,(0:ℝ))] 0 t) = e.flow (energyData c a) 0 := by
        simp [prefixAt, Canonical.follow]
      have he := ((e.evolution _ δ (Canonical.CarrierLabels.smoothLabels c _)
        (hsize a ha) ⟨hδ.1,hδ.2.le⟩).1).1
      rw [hflow]
      obtain ⟨hp,hv⟩ := Canonical.RegularSlices.fields_congr he
      simpa only [uniformData, xNorm_eq_of_ae m he, hp, hv] using hData a ha

variable {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o
local notation "E" => D.background F p o

/-- The charge RMS at the actual zero-wait mark supplies the compact
opening test, with the energy of the restricted Einstein chart. -/
theorem opening_rms_of_moves
    (hMoves : ∀ U, Canonical.GoodFamily E U → ∀ f, Probe c f →
      ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ U, Canonical.Moves W E L ε d f)
    {n : ℕ} (z : Fin n → Label) (K : Set Label) (hK : IsCompact K)
    (hSpan : K ⊆ Submodule.span ℝ (range z)) (hSmall : ∀ a ∈ K, smallData D.s a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ a ∈ K,
      rms (X₀).D.energy (launch W a L) (L * (X₀).Q.cutoff.chart.energy a) (L * ε) := by
  let U : Set History := (fun a => [(a,(0:ℝ))]) '' K
  have hsize (a : Label) (ha : a ∈ K) : xNorm 6 (energyData c a) ≤ D.δ :=
    (D.entrance a (hSmall a ha)).2.1
  have hU : Canonical.GoodFamily E U :=
    opening_goodFamily E z K hK hSpan D.entranceSize hsize
  have hProbe : Probe c (0 : Amp) := by
    refine ⟨zero_amplitude, fun m => ?_⟩
    have he : probeWeight c m (0 : Amp) = 0 := by
      funext k
      simp [probeWeight, weightedAmp]
    rw [he]
    exact zero_amplitude
  filter_upwards [hMoves U hU 0 hProbe ε hε] with L hL a ha
  have hMark : Mark [(a,(0:ℝ))] [(a,(0:ℝ))] := by
    right
    exact ⟨0, by simp, 0, ⟨le_rfl, zero_le_one⟩, by simp [prefixAt]⟩
  have h := ((hL _ (mem_image_of_mem _ ha)) _ hMark).2.1.1
  have hflow : Canonical.follow E [(a,(0:ℝ))] = (E).flow (energyData c a) 0 := by
    simp [Canonical.follow]
  have hRun : run W L [(a,(0:ℝ))] (X₀).o = launch W a L := by
    simp [run, launch, marked_wait_zero]
  have hs := (E).evolution _ D.δ (Canonical.CarrierLabels.smoothLabels c a)
    (hsize a ha) ⟨D.entranceSize.1, D.entranceSize.2.le⟩
  have hEnergy := (hs.2.2 0 (by rw [abs_zero]; exact div_nonneg (E).positive.2.2.1.le D.entranceSize.1.le)).2.1
  have hagrees := (E).agrees a (hSmall a ha) (D.entrance a (hSmall a ha)).2.2.1
  rw [hRun, hflow, hEnergy, hagrees] at h
  exact h

end QG.Scalar.Dynamics.Einstein
