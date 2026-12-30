import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingLowerInverseCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingReachedInverseCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingMiddleFitPrice

/-! The applied signed radial graph with the fitted-source boundary exposed. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
open private closing_apply_graphControl closing_energy_column from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonRegistered
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

variable {c : Constants} {collision : CollisionData}

private theorem outgoing_upper_join {x : Realized c} {factors : Factors x}
    {pack : Packets x} {collision : CollisionData} (R : RadialProduct.Data pack collision factors)
    {a : ℝ} (ha : R.M.B ≤ a) {v y : x.H.E} {em et : x.H.E} :
    let E := x.F.energy
    let hi := E.P (Ici (c.mass*R.M.B))
    let mid := E.P (Icc (c.mass*R.M.B) (c.mass*a))
    let tail := E.P (Ioi (c.mass*a))
    Graph E.operator (factors.radial (mid v)) (factors.radial (mid y) + em) →
    Graph E.operator (factors.radial (tail v)) (factors.radial (tail y) + et) →
    Graph E.operator (factors.radial (hi v)) (factors.radial (hi y) + (em+et)) := by
  intro E hi mid tail hm ht
  have hLe := mul_le_mul_of_nonneg_left ha (planck_pos c).le
  have hSplit (w : x.H.E) : mid w + tail w = hi w := by
    have hP : E.P (Iic (c.mass*a)) * hi = mid := by
      dsimp only [hi, mid]
      rw [← E.inter _ _ measurableSet_Iic measurableSet_Ici]
      congr 1
      ext e
      exact and_comm
    have hTail : tail * hi = tail := by
      dsimp only [tail, hi]
      rw [← E.inter _ _ measurableSet_Ioi measurableSet_Ici,
        inter_eq_left.mpr (show Ioi (c.mass*a) ⊆ Ici (c.mass*R.M.B) from fun _ he => hLe.trans he.le)]
    have h := response_projection_complement (x := x) (Iic (c.mass*a)) measurableSet_Iic (hi w)
    rw [compl_Iic] at h
    change (E.P (Iic (c.mass*a)) * hi) w + (tail * hi) w = hi w at h
    rwa [hP, hTail] at h
  have h := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hm) (graphMem.mp ht))
  change Graph E.operator (factors.radial (mid v) + factors.radial (tail v))
    (factors.radial (mid y) + em + (factors.radial (tail y) + et)) at h
  rw [← map_add, hSplit, show factors.radial (mid y) + em + (factors.radial (tail y) + et) =
    (factors.radial (mid y) + factors.radial (tail y)) + (em+et) by abel, ← map_add, hSplit] at h
  exact h

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The registered ordinary signed graph has an arbitrary inverse scale
radial defect. The fitted source on the large-count middle part is paid
by one extra inverse scale order in the ordinary norm. The applied
pre-radial image is an independent graph premise. -/
theorem rareReturn_outgoing_registered_radial_defect_of_fit_price
    (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (b : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor selection.core b)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) (A : Shear c) {f : Amp} (hf : Annular f)
    {d η loss : ℝ} (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2)
    (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (L β : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hβ : BoundedCounts L β)
    (hJoint : let ops := operating selection.core o
      let x := QG.Scalar.Integration.finalCut F plan ops
      let factors := QG.Scalar.Integration.registeredFactors F plan ops
      let V := (((((factors.emission.trans factors.occupied).trans
        factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular)
      Canonical.DS.jointPowers x.F V.symm) :
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let radial := rareReturnRegisteredRadial selection b F hF plan o
    ∀ j : ℕ, ∃ δ > (0 : ℝ), δ ≤ 1/32 ∧ ∃ Q > (0 : ℝ), ∀ F₀ ≥ (0 : ℝ),
      ∃ C ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) → ∀ w : x.H.E,
      x.F.energy.P (Iic (R*(L n)^η)) w = w →
        let E := x.F.energy
        let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (β n) w
        ∃ y, Graph E.operator u y ∧ ∀ (s : ℝ) (ePre : x.H.E),
          let U := x.J.trans x.energyMap
          let V := (((((factors.emission.trans factors.occupied).trans
            factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular)
          let v := E.P (Ioi d) (x.F.free s u)
          let yv := E.P (Ioi d) (x.F.free s y)
          let r := V yv + ePre
          let a := (L n)^δ
          let mid := E.P (Icc (c.mass*radial.M.B) (c.mass*a))
          let high := x.F.number.P (Ioi (max 3 (Q^2*a^4)))
          Graph E.operator (V v) r →
          ‖radial.upper.fit.X (high (mid (V v)))‖ ≤ F₀/(L n)^(j+1)*‖w‖ →
          ∃ e, Graph E.operator (U v) (factors.radial r + e) ∧
            ‖e‖ ≤ C/(L n)^j*‖w‖ := by
  intro ops x factors radial j
  let E := x.F.energy
  have hE : E.nonnegative := (freeOrbit x.F c.quantum).positive
  have hMass := planck_pos c
  have hFactors : FactorBounds factors := F.controlsAt (cutPowerCore c) ops plan.registeredApproximation
  have hAssigned : Assigned x factors := (F.finalLaws.registeredAssignment plan ops factors rfl rfl).1.2.2
  obtain ⟨hEnds, _, hGain⟩ := rareReturn_registered_radial_lowerGain selection b F hF plan o
  have hUpper : RareReturnUpperInsertionGain radial completedSectors :=
    rareReturn_registered_upperInsertionGain selection b F hF plan o
  obtain ⟨B, hB⟩ := hβ
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hCount (n : ℕ) : L n*(β n)^2 ≤ B₀ := (hB n).trans (le_max_left _ _)
  obtain ⟨p, D, hD, hInv⟩ := rareReturn_outgoing_reached_inverse_count hFactors A completedSectors
    rfl hf hB₀ hd hη hη₁ hJoint (j+1)
  obtain ⟨K₁, hK₁, hLo⟩ := rareReturn_outgoing_lower_radial_of_inverse_count radial completedSectors
    rfl (by linarith) p (hGain hLoss hLoss₁ 0 p)
  have hRadial : QG.Scalar.Integration.PowerOrderOn E factors.radial univ 1 1 :=
    (QG.Scalar.Integration.registeredRadialProduct_power F plan ops radial (hEnds false) zero_le_one).1
  obtain ⟨Q, hQ, k, K₂, hK₂, Kfit, hKfit, hMiddle⟩ :=
    rareReturn_outgoing_middle_radial_of_fit_price radial
    completedSectors rfl (hFactors factors.radial (by simp)).1 hUpper p
  let δ : ℝ := 1/(32+(k : ℝ))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let t : ℝ := (j : ℝ)/δ
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  obtain ⟨q, A₀, _, hA₀, hWord⟩ := rareReturn_outgoing_pre_radial_graphControl hFactors (t+1) (by positivity)
  obtain ⟨m : ℕ, hm⟩ := exists_nat_ge q
  obtain ⟨A₁, hA₁, hMom⟩ := rareReturn_outgoing_capped_frame_moments (x := x) A completedSectors
    rfl hf hB₀ hη₁ m
  obtain ⟨A₂, hA₂, hRad⟩ := hRadial
  let K₃ := (A₂+1)*c.mass^(-t)*A₀*A₁
  have hK₃ : 0 ≤ K₃ := by dsimp only [K₃]; positivity
  have hCap : δ ≤ 1/32 := by
    dsimp only [δ]
    gcongr
    exact le_add_of_nonneg_right (Nat.cast_nonneg k)
  refine ⟨δ, hδ, hCap, Q, hQ, ?_⟩
  intro F₀ hF₀
  let C := K₁*D+(K₂*D+Kfit*F₀)+K₃
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hL.eventually hInv, hL.eventually (eventually_ge_atTop (1 : ℝ)),
    ((tendsto_rpow_atTop hδ).comp hL).eventually_ge_atTop radial.M.B] with n hInv hL₁ hEdge
  intro R hR hRup w hw E' u
  have hL₀ := zero_lt_one.trans_le hL₁
  let a := (L n)^δ
  have ha : 1 ≤ a := Real.one_le_rpow hL₁ hδ.le
  obtain ⟨z, hz⟩ := rareReturn_outgoing_capped_frame_graph (x := x) A completedSectors rfl hf hL₀
    (show 0 ≤ R*(L n)^η by positivity [zero_le_one.trans hR]) (β n) 1 hw
  obtain ⟨y, hy, _⟩ := closing_energy_column hE (p := 0) le_rfl
    (by simpa only [Nat.cast_one, zero_add] using hz)
  refine ⟨y, hy, ?_⟩
  intro s ePre U V v yv r a' mid high hPre hFit
  let lo := E.P (Iio (c.mass*radial.M.B))
  let Klo := K₁*D/(L n)^j*‖w‖
  let Kmid := (K₂*D+Kfit*F₀)/(L n)^j*‖w‖
  let Ktail := K₃/(L n)^j*‖w‖
  have hFullInverse := hInv R hR hRup (β n) (hCount n) s hw
  have hInverse {I : Set ℝ} (hI : MeasurableSet I) :
      ‖closingInverseNumber completedSectors c.hbar p (E.P I (V v))‖ ≤ D/(L n)^(j+1)*‖w‖ :=
    (rareReturn_outgoing_inverse_count_projection completedSectors c.hbar p hI (V v)).trans hFullInverse
  have haPow : a^k ≤ L n := by
    change ((L n)^δ)^k ≤ L n
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    conv_rhs => rw [← Real.rpow_one (L n)]
    apply Real.rpow_le_rpow_of_exponent_le hL₁
    dsimp only [δ]
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hCancel : L n/(L n)^(j+1) = 1/(L n)^j := by
    rw [pow_succ]
    field_simp [hL₀.ne']
  have hDefLo : Graph E.operator (lo (V v)) (lo r) →
      ∃ e, Graph E.operator (factors.radial (lo (V v))) (factors.radial (lo r) + e) ∧ ‖e‖ ≤ Klo := by
    intro h
    have hFix : lo (lo (V v)) = lo (V v) := by
      change (E.P _ * E.P _) (V v) = _
      rw [← E.inter _ _ measurableSet_Iio measurableSet_Iio, inter_self]
    obtain ⟨e, he, heN⟩ := hLo hFix h
    refine ⟨e, he, heN.trans ?_⟩
    calc
      _ ≤ K₁*(D/(L n)^(j+1)*‖w‖) := mul_le_mul_of_nonneg_left (hInverse measurableSet_Iio) hK₁
      _ ≤ K₁*(L n*(D/(L n)^(j+1)*‖w‖)) := by
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hL₁) hK₁
      _ = Klo := by dsimp only [Klo]; calc
        _ = K₁*D*(L n/(L n)^(j+1))*‖w‖ := by ring
        _ = _ := by rw [hCancel]; ring
  have hFixMid : mid (mid (V v)) = mid (V v) := by
    change (E.P _ * E.P _) (V v) = _
    rw [← E.inter _ _ measurableSet_Icc measurableSet_Icc, inter_self]
  obtain ⟨em, hem, hemN⟩ := hMiddle ha hFixMid (projectionGraph measurableSet_Icc freqMeas hPre)
  have hMidOcc : K₂*a^k*‖closingInverseNumber completedSectors c.hbar p (mid (V v))‖ ≤
      K₂*D/(L n)^j*‖w‖ := calc
    _ ≤ (K₂*(L n))*(D/(L n)^(j+1)*‖w‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left haPow hK₂) (hInverse measurableSet_Icc)
        (norm_nonneg _) (by positivity)
    _ = K₂*D*(L n/(L n)^(j+1))*‖w‖ := by ring
    _ = _ := by rw [hCancel]; ring
  have hMidFit : Kfit*a^k*‖radial.upper.fit.X (high (mid (V v)))‖ ≤ Kfit*F₀/(L n)^j*‖w‖ := calc
    _ ≤ (Kfit*(L n))*(F₀/(L n)^(j+1)*‖w‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left haPow hKfit) hFit (norm_nonneg _) (by positivity)
    _ = Kfit*F₀*(L n/(L n)^(j+1))*‖w‖ := by ring
    _ = _ := by rw [hCancel]; ring
  have hemBound : ‖em‖ ≤ Kmid := hemN.trans ((add_le_add hMidOcc hMidFit).trans_eq (by
    dsimp only [Kmid]
    ring))
  obtain ⟨z, hz, hzN⟩ := hMom hL₁ hR hRup (hCount n) hw
  obtain ⟨z', hz', hz'N⟩ := powerMono hE hm hz
  obtain ⟨hFree, hFreeN⟩ := response_free_energyGraph q s hz'
  obtain ⟨zV, hzV, hzVN⟩ := closing_apply_graphControl hWord
    (projectionGraph (measurableSet_Ioi (a := d)) (powerMeas q) hFree)
  have hzPrice : ‖zV‖ ≤ A₀*(A₁*‖w‖) := hzVN.trans (mul_le_mul_of_nonneg_left
    ((response_projection_contract E measurableSet_Ioi _).trans (hFreeN.le.trans (hz'N.trans hzN))) hA₀.le)
  have hWeight : (1+c.mass*a)^(-t) ≤ c.mass^(-t)*((L n)^(-(j : ℝ))) := by
    have ha₀ := zero_lt_one.trans_le ha
    calc
      _ ≤ (c.mass*a)^(-t) := Real.rpow_le_rpow_of_nonpos (mul_pos hMass ha₀)
        (by linarith) (neg_nonpos.mpr ht)
      _ = _ := by
        change (c.mass*(L n)^δ)^(-t) = _
        rw [Real.mul_rpow hMass.le (Real.rpow_nonneg hL₀.le _), ← Real.rpow_mul hL₀.le]
        rw [show δ*(-t) = -(j : ℝ) by dsimp only [t]; field_simp [hδ.ne']]
  obtain ⟨et, het, hetN⟩ := rareReturn_outgoing_radial_tail_of_power E factors.radial hA₂
    (fun v z => hRad v (mem_univ v) z) (show 0 ≤ c.mass*a by positivity) ht hPre hzV
  have hetBound : ‖et‖ ≤ Ktail := calc
    _ ≤ (A₂+1)*(c.mass^(-t)*(L n)^(-(j : ℝ)))*(A₀*(A₁*‖w‖)) := hetN.trans (by gcongr)
    _ = _ := by rw [Real.rpow_neg hL₀.le, Real.rpow_natCast]; dsimp only [Ktail, K₃]; ring
  let hi := E.P (Ici (c.mass*radial.M.B))
  have hDefHi (_ : Graph E.operator (hi (V v)) (hi r)) :
      ∃ e, Graph E.operator (factors.radial (hi (V v))) (factors.radial (hi r) + e) ∧
        ‖e‖ ≤ Kmid+Ktail :=
    ⟨em+et, outgoing_upper_join radial hEdge hem het, (norm_add_le _ _).trans (add_le_add hemBound hetBound)⟩
  obtain ⟨el, hel, helN⟩ := hDefLo (projectionGraph measurableSet_Iio freqMeas hPre)
  obtain ⟨eh, heh, hehN⟩ := hDefHi (projectionGraph measurableSet_Ici freqMeas hPre)
  have hSplit (z : x.H.E) : lo z + hi z = z := by
    simpa only [lo, hi, compl_Iio] using response_projection_complement
      (x := x) (Iio (c.mass*radial.M.B)) measurableSet_Iio z
  have hUv : U v = factors.radial (V v) :=
    rareReturn_assigned_energy_order hAssigned v
  have hAdd := graphMem.mpr (E.operator.graph.add_mem (graphMem.mp hel) (graphMem.mp heh))
  change Graph E.operator (factors.radial (lo (V v)) + factors.radial (hi (V v)))
    (factors.radial (lo r) + el + (factors.radial (hi r) + eh)) at hAdd
  rw [← map_add, hSplit, ← hUv, show factors.radial (lo r) + el + (factors.radial (hi r) + eh) =
    (factors.radial (lo r) + factors.radial (hi r)) + (el + eh) by abel, ← map_add, hSplit] at hAdd
  refine ⟨el + eh, hAdd, (norm_add_le _ _).trans ((add_le_add helN hehN).trans_eq ?_)⟩
  dsimp only [Klo, Kmid, Ktail, C]
  ring

end QG.Scalar.Fields
