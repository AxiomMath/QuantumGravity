import QG.Scalar.Dynamics.Einstein.Opening.OpeningVelocityIntegral

/-! Localized Riesz pairing for the physically projected cubic velocity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation Recognition
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_edges)
open private openingAbs openingAbs_integrable opening_contact_bound from
  QG.Scalar.Dynamics.Einstein.Opening.OpeningVelocityIntegral
open private Rotation rotationHaar from QG.Scalar.Fields.Occupation.Frames
open private wickVertexDyadic_restFrame from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction
open private physicalSymmetry_matrix from QG.Scalar.Fields.Returns.Closing.RareReturnMaximalOpeningGraph
open private datedGapPower_rotation datedGapPower_sign datedGapPower_mate from
  QG.Scalar.Scattering.DatedPackets.DatedGapSymmetry
open private idealColourLocal_rotation_norm from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourLocal
open private idealColourPower_other from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourTranslatePolynomial
open private idealColourContact_cartesian idealColourContact_reverse_zero from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbolBlocks
open private idealColourVelocity_pair idealColourVelocityBra from
  QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityRiesz

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private def radialTest (T : Set Space3) (a : Amp) : Prop :=
  ∀ k ∉ T, a k = 0

private theorem opening_sign_add (a X : Amp) : signAmp (a+X) = signAmp a + signAmp X := by
  funext k i
  by_cases hi : i = sc
  · simp [signAmp,hi,add_comm]
  · simp [signAmp,hi]

private theorem opening_mate_add (a X : Amp) : realMate (a+X) = realMate a + realMate X := by
  funext k i
  simp [realMate]

private theorem opening_transform_add (A : Lorentz) (a X : Amp) :
    transformAmp A (a+X) = transformAmp A a + transformAmp A X := by
  funext k i
  rcases i with ⟨i,j⟩ | i <;> simp [transformAmp,mul_add,Finset.sum_add_distrib]

private theorem opening_polar_rotation {H : Hilbert} (S : Sectors H) (r : Rotation)
    {a X : Amp} (ha : Amplitude a) (hX : Amplitude X) :
    let A := wickVertexDyadic_restFrame r⁻¹
    (wickVertexDyadic_physicalRotation S r).symm (idealColourPolar S a X) =
      idealColourPolar S (transformAmp A a) (transformAmp A X) := by
  intro A
  simp only [idealColourPolar, map_sub,
    datedGapPower_rotation S r 2 (amplitude_add ha hX),
    datedGapPower_rotation S r 2 ha, datedGapPower_rotation S r 2 hX, opening_transform_add]
  rfl

private theorem opening_polar_sign {H : Hilbert} (S : Sectors H)
    {a X : Amp} (ha : Amplitude a) (hX : Amplitude X) :
    S.sign (idealColourPolar S a X) = idealColourPolar S (signAmp a) (signAmp X) := by
  simp only [idealColourPolar,map_sub,datedGapPower_sign S 2 (amplitude_add ha hX),
    datedGapPower_sign S 2 ha, datedGapPower_sign S 2 hX, opening_sign_add]

private theorem opening_polar_mate {H : Hilbert} (S : Sectors H)
    {a X : Amp} (ha : Amplitude a) (hX : Amplitude X) :
    S.mate (idealColourPolar S a X) = idealColourPolar S (realMate a) (realMate X) := by
  have hSub (u v : H.E) : S.mate (u-v) = S.mate u - S.mate v := map_sub S.mateEquiv u v
  simp only [idealColourPolar,hSub,datedGapPower_mate S 2 (amplitude_add ha hX),
    datedGapPower_mate S 2 ha, datedGapPower_mate S 2 hX, opening_mate_add]

private theorem opening_sign_support {T : Set Space3} {a : Amp}
    (ha : radialTest T a) : radialTest T (signAmp a) := by
  intro k hk
  funext i
  simp [signAmp,ha k hk]

private theorem opening_mate_support {T : Set Space3} {a : Amp}
    (hT : ∀ k l : Space3, ‖k‖ = ‖l‖ → (k ∈ T ↔ l ∈ T))
    (ha : radialTest T a) : radialTest T (realMate a) := by
  intro k hk
  have hn : -k ∉ T := fun h => hk ((hT (-k) k (norm_neg k)).mp h)
  funext i
  simp [realMate,ha (-k) hn]

private theorem opening_rotation_support {T : Set Space3} {a : Amp}
    (hT : ∀ k l : Space3, ‖k‖ = ‖l‖ → (k ∈ T ↔ l ∈ T))
    (ha : radialTest T a) (r : Rotation) :
    radialTest T (transformAmp (wickVertexDyadic_restFrame r) a) := by
  intro k hk
  let p := ((wickVertexDyadic_restFrame r).L.symm (nullVec k)).2
  have hn : p ∉ T := fun h => hk ((hT p k (idealColourLocal_rotation_norm r k)).mp h)
  funext i
  cases i <;> simp [transformAmp,show
    ((wickVertexDyadic_restFrame r).L.symm (nullVec k)).2 = p from rfl, ha p hn]

private theorem opening_half_add {z w : ℂ} {D : ℝ} (hz : ‖z‖ ≤ D) (hw : ‖w‖ ≤ D) :
    ‖(z+w)/2‖ ≤ D := by
  rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact (div_le_iff₀ (by norm_num)).mpr ((norm_add_le _ _).trans (by linarith))

private theorem opening_half_sub {z w : ℂ} {D : ℝ} (hz : ‖z‖ ≤ D) (hw : ‖w‖ ≤ D) :
    ‖(z-star w)/2‖ ≤ D := by
  rw [sub_eq_add_neg]
  apply opening_half_add hz
  simpa only [norm_neg,norm_star] using hw

private theorem opening_projected_matrix_bound {H : Hilbert} (S : Sectors H) (B : Op H)
    {T : Set Space3} (hrad : ∀ k l : Space3, ‖k‖ = ‖l‖ → (k ∈ T ↔ l ∈ T))
    (U V : Amp → Amp → H.E) (D : ℝ → ℝ → ℝ)
    (hBase : ∀ a X, Amplitude a → Amplitude X → radialTest T a →
      ‖⟪U a X, B (V a X)⟫_ℂ‖ ≤ D (normAmp a) (normAmp X))
    (hRot : ∀ r : Rotation, ∀ {a X : Amp}, Amplitude a → Amplitude X →
      let A := wickVertexDyadic_restFrame r⁻¹
      (wickVertexDyadic_physicalRotation S r).symm (U a X) =
        U (transformAmp A a) (transformAmp A X) ∧
      (wickVertexDyadic_physicalRotation S r).symm (V a X) =
        V (transformAmp A a) (transformAmp A X))
    (hSign : ∀ {a X : Amp}, Amplitude a → Amplitude X →
      S.sign (U a X) = U (signAmp a) (signAmp X) ∧
      S.sign (V a X) = V (signAmp a) (signAmp X))
    (hMate : ∀ {a X : Amp}, Amplitude a → Amplitude X →
      S.mate (U a X) = U (realMate a) (realMate X) ∧
      S.mate (V a X) = V (realMate a) (realMate X))
    {a X : Amp} (ha : Amplitude a) (hX : Amplitude X) (haT : radialTest T a) :
    ‖⟪U a X, wickVertexDyadic_physicalSymmetry S B (V a X)⟫_ℂ‖ ≤
      D (normAmp a) (normAmp X) := by
  let avg (u v : H.E) : ℂ := ∫ r : Rotation,
    ⟪(wickVertexDyadic_physicalRotation S r).symm u,
      B ((wickVertexDyadic_physicalRotation S r).symm v)⟫_ℂ ∂rotationHaar
  let signed (u v : H.E) : ℂ := (avg u v + avg (S.sign u) (S.sign v))/2
  have hAvg {b Y : Amp} (hb : Amplitude b) (hY : Amplitude Y) (hbT : radialTest T b) :
      ‖avg (U b Y) (V b Y)‖ ≤ D (normAmp b) (normAmp Y) := by
    unfold avg
    refine (norm_integral_le_of_norm_le_const (C := D (normAmp b) (normAmp Y)) ?_).trans_eq ?_
    swap
    · rw [probReal_univ,mul_one]
    apply ae_of_all
    intro r
    obtain ⟨hU,hV⟩ := hRot r hb hY
    rw [hU,hV]
    let A := wickVertexDyadic_restFrame r⁻¹
    have hNorm {f : Amp} (hf : Amplitude f) : normAmp (transformAmp A f) = normAmp f := by
      simp only [normAmp,transform_pair A hf hf]
    simpa only [hNorm hb,hNorm hY] using
      hBase (transformAmp A b) (transformAmp A Y) (transform_valid A hb) (transform_valid A hY)
        (opening_rotation_support hrad hbT r⁻¹)
  have hSigned {b Y : Amp} (hb : Amplitude b) (hY : Amplitude Y) (hbT : radialTest T b) :
      ‖signed (U b Y) (V b Y)‖ ≤ D (normAmp b) (normAmp Y) := by
    unfold signed
    rw [(hSign hb hY).1,(hSign hb hY).2]
    apply opening_half_add (hAvg hb hY hbT)
    have hNorm (f : Amp) : normAmp (signAmp f) = normAmp f := by simp only [normAmp,sign_pair]
    simpa only [hNorm] using hAvg (sign_valid hb) (sign_valid hY) (opening_sign_support hbT)
  have hMat : ⟪U a X, wickVertexDyadic_physicalSymmetry S B (V a X)⟫_ℂ =
      (signed (U a X) (V a X) - star (signed (S.mate (U a X)) (S.mate (V a X))))/2 :=
    physicalSymmetry_matrix S B (fun u v => ⟪u, B v⟫_ℂ) (fun _ _ => rfl) _ _
  rw [hMat,(hMate ha hX).1,(hMate ha hX).2]
  apply opening_half_sub (hSigned ha hX haT)
  have hNorm (f : Amp) : normAmp (realMate f) = normAmp f := by
    simp only [normAmp,mate_pair,Complex.conj_re]
  simpa only [hNorm] using hSigned (mate_valid ha) (mate_valid hX) (opening_mate_support hrad haT)

theorem opening_velocity_pair_bound (c : Constants) :
    ∃ K ≥ (0:ℝ), ∀ {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
      (i : ℕ) {X a : Amp} (hX : Amplitude X) (_ha : Amplitude a) {T : Set Space3},
      MeasurableSet T → volume T < ⊤ →
      (∀ k l : Space3, ‖k‖ = ‖l‖ → (k ∈ T ↔ l ∈ T)) → (∀ k ∉ T, a k = 0) →
      ‖pairAmp a (idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX)‖ ≤
        K * wickVertexDyadicStageLength (w.J i)^3 * Real.sqrt (idealColourCutRadius w i) *
          Real.sqrt (volume.real T) * normAmp a * (normAmp X)^2 := by
  obtain ⟨K,hK,hContact⟩ := opening_contact_bound c
  refine ⟨(3/c.hbar)*K,by positivity [c.quantum],?_⟩
  intro N C w i X a hX ha T hT hVol hRad haT
  let S := completedSectors
  let B := newtonCubicContact C w i
  let ℓ := wickVertexDyadicStageLength (w.J i)
  let r := idealColourCutRadius w i
  let R := wickVertexDyadic_physicalSymmetry S B
  let D (s t : ℝ) := K*ℓ^3*Real.sqrt r*Real.sqrt (volume.real T)*s*t^2
  have hℓ : 0 ≤ ℓ := zero_le_one.trans (idealColourCut_stage w i).1
  have hB := (newton_cubic_contacts C w) i
  have hMatrix {b Y : Amp} (hb : Amplitude b) (hY : Amplitude Y) (hbT : radialTest T b) :
      ‖⟪idealColourPolar S b Y, B (datedGapPower S 1 Y)⟫_ℂ‖ ≤ 2*D (normAmp b) (normAmp Y) ∧
      ‖⟪datedGapPower S 1 b, B (datedGapPower S 2 Y)⟫_ℂ‖ ≤ D (normAmp b) (normAmp Y) := by
    obtain ⟨hBi,hBNorm⟩ := openingAbs_integrable hb hT hVol hbT
    obtain ⟨hm₁,hm₂⟩ := hContact C w S i hb hY hBi
    have hRev : idealColourContact C (ramp c) (profile c) w completedSectors 0 i
        (datedGapPower S 1 Y) (idealColourPolar S b Y) = 0 := by
      rw [idealColourContact_cartesian C (ramp c) (profile c) (profile_edges c).1 (profile_edges c).2]
      exact datedGap_spectator_zero c (ramp c) (profile c) ℓ r _ _
        (Or.inl (idealColourPower_other S (by decide : 2 ≠ 1) Y))
    have hScale (e : ℝ) (he : 0 ≤ e) :
        Real.sqrt r * (e * (K*ℓ^3*(∫ k, openingAbs b k)*normAmp Y^2)) ≤ e*D (normAmp b) (normAmp Y) := by
      dsimp only [D]
      calc
        _ ≤ Real.sqrt r * (e * (K*ℓ^3*(Real.sqrt (volume.real T)*normAmp b)*normAmp Y^2)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBNorm (by positivity)) (sq_nonneg _))
            he) (Real.sqrt_nonneg _)
        _ = _ := by ring
    constructor
    · rw [hB,hRev,map_zero,add_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hm₁ (Real.sqrt_nonneg _)).trans (hScale 2 (by norm_num))
    · rw [hB,idealColourContact_reverse_zero C (ramp c) (profile c) (profile_edges c).1
        (profile_edges c).2,zero_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_conj]
      exact (mul_le_mul_of_nonneg_left hm₂ (Real.sqrt_nonneg _)).trans
        (by simpa only [one_mul] using hScale 1 zero_le_one)
  have h₁ := opening_projected_matrix_bound S B hRad
    (fun b Y => idealColourPolar S b Y) (fun _ Y => datedGapPower S 1 Y) (fun s t => 2*D s t)
    (fun b Y hb hY ht => (hMatrix hb hY ht).1)
    (fun r _ _ hb hY => ⟨opening_polar_rotation S r hb hY, datedGapPower_rotation S r 1 hY⟩)
    (fun hb hY => ⟨opening_polar_sign S hb hY,datedGapPower_sign S 1 hY⟩)
    (fun hb hY => ⟨opening_polar_mate S hb hY,datedGapPower_mate S 1 hY⟩)
    ha hX haT
  have h₂ := opening_projected_matrix_bound S B hRad
    (fun b _ => datedGapPower S 1 b) (fun _ Y => datedGapPower S 2 Y) D
    (fun b Y hb hY ht => (hMatrix hb hY ht).2)
    (fun r _ _ hb hY => ⟨datedGapPower_rotation S r 1 hb,datedGapPower_rotation S r 2 hY⟩)
    (fun hb hY => ⟨datedGapPower_sign S 1 hb,datedGapPower_sign S 2 hY⟩)
    (fun hb hY => ⟨datedGapPower_mate S 1 hb,datedGapPower_mate S 2 hY⟩)
    ha hX haT
  change ‖pairAmp a (idealColourVelocity S c R hX)‖ ≤ _
  rw [idealColourVelocity_pair S c R hX ha,norm_mul,norm_div,norm_neg,Complex.norm_I,
    Complex.norm_real,Real.norm_of_nonneg c.quantum.le,idealColourVelocityBra]
  calc
    _ ≤ (1/c.hbar)*(2*D (normAmp a) (normAmp X) + D (normAmp a) (normAmp X)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (by positivity [c.quantum])
    _ = _ := by dsimp only [D,ℓ,r]; ring

end QG.Scalar.Dynamics.Einstein
