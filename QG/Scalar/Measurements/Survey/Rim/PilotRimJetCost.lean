import QG.Scalar.Measurements.Survey.Rim.PilotRimJetCostCalculus
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

/-! Pointwise cost of the forty-eighth derivative of the registered rim inverse. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof QG.Scalar.Laboratory.NativePilotAdmission
open Filter Set
open scoped ContDiff Topology

open private smooth_velocity from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
open private rimCost_iteratedLinear rimCost_iteratedSub rimCost_applicationBound rimCost_coordinateJets
  from QG.Scalar.Measurements.Survey.Rim.PilotRimJetCostCalculus

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2500000

private theorem rimCost_hessianBound {c : Constants} {F : EinsteinFlow c}
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U) {y u : ℝ → Amp}
    (hy : ∀ s ∈ U, inBall F.gradient.radius (y s) ∧ SmoothEnergy (y s))
    (hyReg : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) U)
    (hu : ∀ s ∈ U, SmoothEnergy (u s)) (huReg : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ u) U)
    (w : ℕ → Amp) (hw : ∀ j, SmoothEnergy (w j))
    (hwRep : ∀ j k, iteratedDeriv j (coordinates k ∘ u) t = coordinates k (w j))
    (m r : ℕ) {M B : ℝ} (hM : 0 ≤ M)
    (hLin : ∀ i ≤ r, ∀ q, SmoothEnergy q →
      ‖iteratedDeriv i (fun s => coordinates m (F.gradient.linearization (y s) q)) t‖ ≤
        M * xNorm (m+i) q)
    (hInput : ∀ i j : ℕ, i+j = r → xNorm (m+i) (w j) ≤ B) :
    ‖iteratedDeriv r (fun s => coordinates m (F.gradient.linearization (y s) (u s))) t‖ ≤
      2^r * (M*B) := by
  let k := 2 + m
  let Y := coordinates k ∘ y
  let L : Phase →L[ℝ] Phase := scaleBase ∘L scaleBase
  let D := fderiv ℝ (F.gradient.gradScale m)
  let A (s : ℝ) := L.comp (D (Y s))
  let O := (scaleDrop m) ⁻¹' Metric.ball (0 : Phase) F.gradient.radius
  have hAnalytic : AnalyticOnNhd ℝ D O :=
    fun _ hz => (F.gradient.gradScale_analyticAt m hz).fderiv
  have hMap : MapsTo Y U O := by
    intro s hs
    change scaleDrop m (coordinates (2+m) (y s)) ∈ Metric.ball (0 : Phase) F.gradient.radius
    rw [scaleDrop_coordinates m (hy s hs).2]
    exact F.gradient.coordinates_mem (hy s hs).1
  have hD : ContDiffOn ℝ ∞ (D ∘ Y) U :=
    hAnalytic.contDiffOn_of_completeSpace.comp (hyReg k) hMap
  have hA : ContDiffOn ℝ ∞ A U :=
    (ContinuousLinearMap.compL ℝ Phase Phase Phase L).contDiff.comp_contDiffOn hD
  have hApply (s : ℝ) (hs : s ∈ U) (q : Amp) (hq : SmoothEnergy q) :
      coordinates m (F.gradient.linearization (y s) q) = A s (coordinates k q) := by
    let v := F.gradient.linearization (y s) q
    have hv := F.gradient.linearization_smoothEnergy (hy s hs).1 (hy s hs).2 hq
    calc
      coordinates m v = L (coordinates (2+m) v) := by
        change coordinates m v = scaleBase (scaleBase (coordinates (2+m) v))
        rw [Nat.add_comm 2 m, ← coordinates_lower (hv (m+2)), ← coordinates_lower (hv (m+1))]
      _ = A s (coordinates k q) :=
        congrArg L (F.gradient.linearization_coordinates_succ m (hy s hs).1 (hy s hs).2 hq)
  have hEq : (fun s => coordinates m (F.gradient.linearization (y s) (u s))) =ᶠ[𝓝 t]
      (fun s => A s (coordinates k (u s))) := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact hApply s hs (u s) (hu s hs)
  rw [hEq.iteratedDeriv_eq r]
  change ‖iteratedDeriv r (fun s => A s ((coordinates k ∘ u) s)) t‖ ≤ _
  refine rimCost_applicationBound hU ht hA (huReg k) r (fun i j hij => ?_)
  rw [hwRep j k]
  have hFrozen : (fun s => coordinates m (F.gradient.linearization (y s) (w j))) =ᶠ[𝓝 t]
      (fun s => A s (coordinates k (w j))) := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact hApply s hs (w j) (hw j)
  have hEval := rimCost_iteratedLinear (ContinuousLinearMap.apply ℝ Phase (coordinates k (w j)))
    (n := i) ((hA.contDiffAt (hU.mem_nhds ht)).of_le (by simp))
  change iteratedDeriv i (fun s => A s (coordinates k (w j))) t =
    iteratedDeriv i A t (coordinates k (w j)) at hEval
  rw [← hEval, ← hFrozen.iteratedDeriv_eq i]
  exact (hLin i (by omega) (w j) (hw j)).trans (mul_le_mul_of_nonneg_left (hInput i j hij) hM)

private theorem rimCost_vectorBound (m : ℕ) {v : Amp} (hv : SmoothEnergy v) :
    xNorm m (vectorField v) ≤ (Fintype.card Axis : ℝ) * xNorm (m+1) v := by
  have hAxis (j : Axis) := spatialAxis_bound m j (hv (m+1))
  calc
    _ ≤ ∑ j : Axis, xNorm m (spatialAxis j v) :=
      (vectorField_bound_of_spatial m fun j => (hAxis j).1).2
    _ ≤ ∑ _j : Axis, xNorm (m+1) v := Finset.sum_le_sum fun j _ => (hAxis j).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c} {e : Canonical.Background x}
  {S : History → Tangent}

theorem pilotRimJetCost (hF : QG.Scalar.Integration.PilotBounds F e S) {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H} (θ : P.box)
      {f : Amp}, Amplitude f → SmoothEnergy (toEnergy c f) →
      ∀ t ∈ Ioo 0 P.time,
      let z := P.z θ.val
      let R := fun s => S [(z,s)]
      let y := F.flow (energyData c z)
      (∀ m r : ℕ, m+r ≤ 48 → ∀ q, SmoothEnergy q →
        ‖iteratedDeriv r (fun s => coordinates m (F.gradient.linearization (y s) q)) t‖ ≤
          M * xNorm (m+r) q) →
      ‖iteratedDeriv 48 (fun s => ampLp ((R s).inverse f)) t‖^2 ≤
        C * (xNorm 47 (toEnergy c f) * xNorm 48 (toEnergy c f)) := by
  obtain ⟨K, hK, hTransport⟩ := stationPrior_transport hF
  let D := Real.sqrt (Fintype.card Component)
  let d : ℝ := Fintype.card Axis
  let rate := D * (1 + 2^48 * (M*d))
  let price (n : ℕ) := (D*M) * rate^n
  let C := max 1 (K^2 * (c.hbar⁻¹ * (price 47)^2))
  have hM₀ := zero_le_one.trans hM
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hRate : 0 ≤ rate := by dsimp only [rate]; positivity
  have hPrice (n : ℕ) : 0 ≤ price n := by dsimp only [price]; positivity
  refine ⟨C, le_max_left _ _, ?_⟩
  intro χ b H P θ f hf hs t ht z R y hLin
  let I := Ioo (0:ℝ) P.time
  have hOpen : IsOpen I := isOpen_Ioo
  have hNear : ∀ᶠ s in 𝓝 t, s ∈ I := hOpen.mem_nhds ht
  obtain ⟨_, T, hT, hInterval⟩ := stationPrior_interval hF θ
  have hSub : I ⊆ Ioo (-T) T := fun _ h =>
    ⟨(neg_nonpos.mpr (P.future.1.le.trans hT)).trans_lt h.1, h.2.trans_le hT⟩
  have hy (s : ℝ) (h : s ∈ I) : inBall F.gradient.radius (y s) ∧ SmoothEnergy (y s) := by
    obtain ⟨hb, hs, _⟩ := hInterval.solved.2 s (Ioo_subset_Icc_self (hSub h))
    exact ⟨⟨hb.1, hb.2.trans_le F.subset⟩, hs⟩
  have hyReg (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ y) I :=
    (F.gradient.solves_smooth F.subset hInterval.solved m).mono hSub
  obtain ⟨_, v, hv, hvReg, hFirst, hRec, hInv⟩ := pilotRimInverse_jets hF θ hf hs
  choose w hwZero hw hwRep using fun n => rimCost_coordinateJets (hv n) (hvReg n)
  let q₀ := toEnergy c f
  let u (n : ℕ) := vectorField ∘ v n
  let A (n m : ℕ) (s : ℝ) := coordinates m (F.gradient.linearization (y s) (u n s))
  have hu (n : ℕ) (s : ℝ) (h : s ∈ I) : SmoothEnergy (u n s) := smooth_velocity (hv n s h)
  have huEq (n k : ℕ) :
      (coordinates k ∘ u n) =ᶠ[𝓝 t] (fun s => scaleHamiltonian (coordinates (k+1) (v n s))) := by
    filter_upwards [hNear] with s hs
    exact coordinates_vectorField (hv n s hs (k+1))
  have huReg (n k : ℕ) : ContDiffOn ℝ ∞ (coordinates k ∘ u n) I :=
    (scaleHamiltonian.contDiff.comp_contDiffOn (hvReg n (k+1))).congr
      fun s hs => coordinates_vectorField (hv n s hs (k+1))
  have huRep (n j k : ℕ) :
      iteratedDeriv j (coordinates k ∘ u n) t = coordinates k (vectorField (w n j t)) := by
    rw [(huEq n k).iteratedDeriv_eq j]
    change iteratedDeriv j (fun s => scaleHamiltonian ((coordinates (k+1) ∘ v n) s)) t = _
    rw [rimCost_iteratedLinear scaleHamiltonian
      (((hvReg n (k+1)).contDiffAt (hOpen.mem_nhds ht)).of_le (by simp)),
      ← hwRep n j (k+1) t ht, coordinates_vectorField (hw n j t ht (k+1))]
  have hAReg (n m : ℕ) : ContDiffOn ℝ ∞ (A n m) I :=
    F.gradient.contDiffOn_linearization hy (hu n) hyReg (huReg n) m
  have hBound (n m r : ℕ) (hmr : m+n+r ≤ 48) :
      xNorm m (w n r t) ≤ price n * xNorm (m+n+r) q₀ := by
    induction n generalizing m r with
    | zero =>
      have hEq : (coordinates m ∘ v 0) =ᶠ[𝓝 t]
          (fun s => -coordinates m (F.gradient.linearization (y s) q₀)) := by
        filter_upwards [hNear] with s h
        change coordinates m (v 0 s) = _
        rw [hFirst s h, ← zero_sub, coordinates_sub (x_zero m)
          (F.gradient.linearization_smoothEnergy (hy s h).1 (hy s h).2 hs m),
          coordinates_zero, zero_sub]
      have h := xNorm_le_coordinates (hw 0 r t ht m)
      rw [hwRep 0 r m t ht, hEq.iteratedDeriv_eq r, iteratedDeriv_fun_neg, norm_neg] at h
      simpa only [price, pow_zero, mul_one, Nat.add_zero, mul_assoc] using
        h.trans (mul_le_mul_of_nonneg_left (hLin m r (by omega) q₀ hs) hD)
    | succ n ih =>
      let N := xNorm (m+(n+1)+r) q₀
      have hN : 0 ≤ N := xNorm_nonneg _ _
      have hLeft : ‖iteratedDeriv (r+1) (coordinates m ∘ v n) t‖ ≤ price n * N := by
        rw [← hwRep n (r+1) m t ht]
        have he : m+n+(r+1) = m+(n+1)+r := by omega
        exact (coordinates_norm_le_xNorm (hw n (r+1) t ht m)).trans
          (by simpa only [he] using ih m (r+1) (by omega))
      have hInput (i j : ℕ) (hij : i+j = r) :
          xNorm (m+i) (vectorField (w n j t)) ≤ d * (price n * N) := by
        have he : (m+i+1)+n+j = m+(n+1)+r := by omega
        exact (rimCost_vectorBound (m+i) (hw n j t ht)).trans
          (mul_le_mul_of_nonneg_left (by simpa only [he] using ih (m+i+1) j (by omega)) hd)
      have hRight : ‖iteratedDeriv r (A n m) t‖ ≤ 2^r * (M*(d*(price n*N))) :=
        rimCost_hessianBound hOpen ht hy hyReg (hu n) (huReg n) (fun j => vectorField (w n j t))
          (fun j => smooth_velocity (hw n j t ht)) (huRep n) m r hM₀
          (fun i hi => hLin m i (by omega)) hInput
      have hEq : (coordinates m ∘ v (n+1)) =ᶠ[𝓝 t]
          (fun s => deriv (coordinates m ∘ v n) s - A n m s) := by
        filter_upwards [hNear] with s h
        have hCorr := F.gradient.linearization_smoothEnergy (hy s h).1 (hy s h).2 (hu n s h)
        have hDerivative := (hRec n m s h).deriv
        change deriv (coordinates m ∘ v n) s =
          coordinates m (v (n+1) s + F.gradient.linearization (y s) (u n s)) at hDerivative
        rw [coordinates_add (hv (n+1) s h m) (hCorr m)] at hDerivative
        change deriv (coordinates m ∘ v n) s = coordinates m (v (n+1) s) + A n m s at hDerivative
        change coordinates m (v (n+1) s) = _
        rw [hDerivative, add_sub_cancel_right]
      have hDerReg : ContDiffOn ℝ ∞ (deriv (coordinates m ∘ v n)) I :=
        (hvReg n m).deriv_of_isOpen hOpen le_rfl
      have h := xNorm_le_coordinates (hw (n+1) r t ht m)
      rw [hwRep (n+1) r m t ht, hEq.iteratedDeriv_eq r,
        rimCost_iteratedSub ((hDerReg.contDiffAt (hOpen.mem_nhds ht)).of_le (by simp))
          (((hAReg n m).contDiffAt (hOpen.mem_nhds ht)).of_le (by simp)),
        ← iteratedDeriv_succ'] at h
      calc
        _ ≤ D * (‖iteratedDeriv (r+1) (coordinates m ∘ v n) t‖ + ‖iteratedDeriv r (A n m) t‖) :=
          h.trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hD)
        _ ≤ D * (price n*N + 2^r * (M*(d*(price n*N)))) :=
          mul_le_mul_of_nonneg_left (add_le_add hLeft hRight) hD
        _ ≤ D * (price n*N + 2^48 * (M*(d*(price n*N)))) := by
          have hPow : (2:ℝ)^r ≤ 2^48 := pow_le_pow_right₀ (by norm_num) (by omega)
          have hFactor : 0 ≤ M*(d*(price n*N)) := by positivity
          exact mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right hPow hFactor)) hD
        _ = price (n+1) * N := by dsimp only [price, rate]; rw [pow_succ]; ring

  let p := v 47 t
  let V := toAmp c (vectorField p)
  have hp : SmoothEnergy p := hv 47 t ht
  have hVAmp : Amplitude V := amplitude_velocity c (hp 2)
  have hMap := mapValid (R t).continuous.2 hVAmp
  have hKBound := (((hTransport θ).1 t (Ioo_subset_Icc_self ht)).1.2 V hVAmp).2
  have h0 : xNorm 0 p ≤ price 47 * xNorm 47 q₀ := by
    simpa only [hwZero 47] using hBound 47 0 0 (by decide)
  have h1 : xNorm 1 p ≤ price 47 * xNorm 48 q₀ := by
    simpa only [hwZero 47] using hBound 47 1 0 (by decide)
  rw [show iteratedDeriv 48 (fun s => ampLp ((R s).inverse f)) t = ampLp ((R t).inverse V)
    from hInv 47 t ht, ampLp_norm hMap]
  calc
    _ ≤ (K * normAmp V)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hKBound _
    _ = K^2 * (normAmp V)^2 := mul_pow _ _ _
    _ ≤ K^2 * (c.hbar⁻¹ * (xNorm 0 p * xNorm 1 p)) := by
      rw [xNorm_zero_eq_normAmp]
      exact mul_le_mul_of_nonneg_left (pilotHamiltonianVelocity_sq (c := c) (hp 2)) (sq_nonneg _)
    _ ≤ K^2 * (c.hbar⁻¹ * ((price 47 * xNorm 47 q₀) * (price 47 * xNorm 48 q₀))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul h0 h1 (xNorm_nonneg 1 p) (mul_nonneg (hPrice 47) (xNorm_nonneg 47 q₀)))
        (inv_nonneg.mpr c.quantum.le)) (sq_nonneg K)
    _ = (K^2 * (c.hbar⁻¹ * (price 47)^2)) * (xNorm 47 q₀ * xNorm 48 q₀) := by ring
    _ ≤ C * (xNorm 47 q₀ * xNorm 48 q₀) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (xNorm_nonneg _ _) (xNorm_nonneg _ _))

end QG.Scalar.Measurements.Stations
