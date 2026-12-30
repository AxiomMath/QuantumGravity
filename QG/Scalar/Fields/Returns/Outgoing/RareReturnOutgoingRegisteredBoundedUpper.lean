import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredBoundedTail
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingHighNumber

/-! The registered signed generator comparison at bounded counts. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Witness Boson Recognition Canonical Scattering QG.Spectral QG.Approximation
open RadialRegistration

variable {c : Constants}

set_option maxHeartbeats 3000000 in
/-- At bounded counts, the strict lower comparison and growing upper
split leave only the applied insertion on the bounded part. The
pre-radial graph remains an independent hypothesis. -/
theorem rareReturn_outgoing_registered_bounded_upper
    {collision : CollisionData} (selection : Selection c collision)
    {upper : UpperClock.Data selection.design
      (physicalReserveData selection.core.fullSignedRealization selection.blocks
        (trialPhysicalLogCutoff c) selection.reserve)}
    (radialBounds : PhysicalRadialBounds selection.low upper)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = factor selection.core radialBounds)
    {P : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert) (A : Shear c) {f : Amp} (hf : Annular f)
    {d η loss : ℝ} (hd : 0 < d) (hη : 0 < η) (hη₁ : η < 1/2)
    (hLoss : 0 < loss) (hLoss₁ : loss < 1)
    (L b : ℕ → ℝ) (hL : Tendsto L atTop atTop) (hb : BoundedCounts L b) :
    let ops := operating selection.core o
    let x := QG.Scalar.Integration.finalCut F plan ops
    let factors := QG.Scalar.Integration.registeredFactors F plan ops
    let radial := rareReturnRegisteredRadial selection radialBounds F hF plan o
    radial.M = selection.mesh ∧ radial.low.apply = selection.low.apply ∧
    radial.upper.fit.map = upper.fit.map ∧ (∀ out, radial.EndGraphBounds out) ∧
    LowerClockPrescription radial.low ∧
    ∀ j : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ R : ℝ, 1 ≤ R → R ≤ (L n)^(1/100 : ℝ) → ∀ w : x.H.E,
      x.F.energy.P (Iic (R*(L n)^η)) w = w →
        let E := x.F.energy
        let u := rareReturnOutgoingFirstKickFrame (x := x) A completedSectors f (L n) (b n) w
        ∃ y, Graph E.operator u y ∧ ∀ (s : ℝ) (ePre : x.H.E),
          let U := x.J.trans x.energyMap
          let V := (((((factors.emission.trans factors.occupied).trans
            factors.clockRotation.symm).trans factors.binding).trans factors.placement).trans factors.regular)
          let v := E.P (Ioi d) (x.F.free s u)
          let yv := E.P (Ioi d) (x.F.free s y)
          let r := V yv + ePre
          let lo := E.P (Iio (c.mass*radial.M.B))
          let hi := E.P (Ici (c.mass*radial.M.B))
          let mid := E.P (Icc (c.mass*radial.M.B) (c.mass*(L n)^(1/32 : ℝ)))
          let I := radial.upper.insert.run 1
          let a := lo (V v)
          let B := R*(L n)^η/(L n)
          Graph E.operator (V v) r → E.P (Ioi d) a = a →
          (∀ k, ∀ᵐ p ∂volume, (∃ i : Fin k, B < c.hbar * ‖p i‖) →
            completedSectors.wave k a p = 0) →
          (∀ k, ∀ᵐ p ∂volume, (∃ i : Fin k, B < c.hbar * ‖p i‖) →
            completedSectors.wave k (hi (V v)) p = 0) →
          ∀ Kmid : ℝ,
          (Graph E.operator (mid (V v)) (mid r) →
            ∃ eMid, Graph E.operator (I (mid (V v))) (I (mid r) + eMid) ∧ ‖eMid‖ ≤ Kmid) →
          ∃ e, Graph E.operator (U v) (U yv + e) ∧
            ‖e‖ ≤ ‖ePre‖ + C/(L n)^j*‖w‖ + Kmid := by
  intro ops x factors radial
  obtain ⟨hMesh, hLow, hFit, hEnds, hPrescription, hlo⟩ :=
    rareReturn_outgoing_registered_lower_signed selection radialBounds F hF plan o A hf
      hd hη hη₁ hLoss hLoss₁
  refine ⟨hMesh, hLow, hFit, hEnds, hPrescription, ?_⟩
  obtain ⟨B₀, hB₀⟩ := hb
  let B₁ := max B₀ 0
  have hCount (n : ℕ) : L n*(b n)^2 ≤ B₁ := (hB₀ n).trans (le_max_left _ _)
  have hUpper := rareReturn_outgoing_registered_upper_signed_of_split radial completedSectors
    rfl A f (d := d) hη hη₁
  intro j
  obtain ⟨C, hC, hLo⟩ := hlo j
  obtain ⟨K, hK, hTail⟩ := rareReturn_outgoing_registered_bounded_tail F plan ops radial
    (hEnds false) A hf (η := η) (d := d) (le_max_right B₀ 0) hη₁ j
  refine ⟨C+K, add_nonneg hC hK, ?_⟩
  filter_upwards [hL.eventually hLo, hL.eventually hUpper, hL.eventually (eventually_ge_atTop (1 : ℝ))]
    with n hnLo hnUpper hn
  intro R hR hRup w hw E u
  obtain ⟨y, hy, hLower⟩ := hnLo R hR hRup (b n) w hw
  refine ⟨y, hy, ?_⟩
  intro s ePre U V v yv r lo hi mid I a B hPre hFloor hSoftLo hSoftHi Kmid hMid
  have hClosed := (hnUpper R hR hRup (b n) s w y ePre hPre hSoftHi).2
    Kmid (K*(L n)^(-(j : ℝ))*‖w‖) hMid
    (fun _ => hTail hn hR hRup (hCount n) s hw hPre)
  obtain ⟨e, he, heN⟩ := (hLower s ePre hPre hFloor hSoftLo).2 _
    (fun _ => hClosed)
  refine ⟨e, he, heN.trans_eq ?_⟩
  rw [Real.rpow_neg (zero_le_one.trans hn), Real.rpow_natCast]
  ring


section Insertion

open private energy_bounded_wave from QG.Boson.JointFlight
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

variable {x : Realized c} {factors : Factors x} {pack : Packets x} {collision : CollisionData}

/-- The Hilbert-order applied estimate for the selected upper insertion.
The constant is uniform in the upper energy cap and comes before the
inverse occupation weight on the input. -/
def RareReturnUpperInsertionGain
    (radial : RadialProduct.Data pack collision factors) (S : Sectors x.H) : Prop :=
  ∀ j : ℕ, ∃ C ≥ (0 : ℝ), ∀ {a : ℝ} {v y : x.H.E},
    x.F.energy.P (Icc (c.mass*radial.M.B) a) v = v → Graph x.F.energy.operator v y →
    let I := radial.upper.insert.run 1
    ∃ e, Graph x.F.energy.operator (I v) (I y + e) ∧
      ‖e‖ ≤ C*‖closingInverseNumber S c.hbar j v‖

/-- The applied insertion estimate, if supplied uniformly in the cap,
gives the requisite rapid bound on the reached bounded part. -/
theorem rareReturn_outgoing_bounded_insertion_of_gain
    (radial : RadialProduct.Data pack collision factors) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (gain : RareReturnUpperInsertionGain radial S)
    {η : ℝ} (hη₁ : η < 1/2) (j : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {L R : ℝ}, 1 ≤ L → 1 ≤ R → R ≤ L^(1/100 : ℝ) →
    ∀ {v y : x.H.E},
      let E := x.F.energy
      let hi := E.P (Ici (c.mass*radial.M.B))
      let mid := E.P (Icc (c.mass*radial.M.B) (c.mass*L^(1/32 : ℝ)))
      let I := radial.upper.insert.run 1
      (∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, R*L^η/L < c.hbar * ‖k i‖) →
        S.wave n (hi v) k = 0) →
      Graph E.operator (mid v) (mid y) →
      ∃ e, Graph E.operator (I (mid v)) (I (mid y) + e) ∧
        ‖e‖ ≤ K/L^j*‖v‖ := by
  obtain ⟨C, hC, hGain⟩ := gain (4*j)
  let d := c.mass*radial.M.B/2
  have hEdge : 0 < c.mass*radial.M.B := mul_pos (planck_pos c) radial.M.low
  have hd : 0 < d := div_pos hEdge (by norm_num)
  let K := C*(1/d)^(4*j)
  refine ⟨K, by dsimp only [K]; positivity, ?_⟩
  intro L R hL hR hRup v y E hi mid I hSoft hy
  let A := Icc (c.mass*radial.M.B) (c.mass*L^(1/32 : ℝ))
  let B := R*L^η/L
  have hA : MeasurableSet A := measurableSet_Icc
  have hId : mid (mid v) = mid v := by
    change (E.P A * E.P A) v = _
    rw [← E.inter _ _ hA hA, inter_self]
  have hFull : mid (hi v) = mid v := by
    change (E.P A * E.P (Ici (c.mass*radial.M.B))) v = _
    rw [← E.inter _ _ hA measurableSet_Ici,
      inter_eq_left.mpr (show A ⊆ Ici (c.mass*radial.M.B) from fun _ ht => ht.1)]
  have hFloor : E.P (Ioi d) (mid v) = mid v := by
    change (E.P (Ioi d) * E.P A) v = _
    rw [← E.inter _ _ measurableSet_Ioi hA,
      inter_eq_right.mpr (show A ⊆ Ioi d from fun _ ht =>
        (show d < c.mass*radial.M.B by dsimp only [d]; linarith).trans_le ht.1)]
  have hSoftMid : ∀ n, ∀ᵐ k ∂volume, (∃ i : Fin n, B < c.hbar * ‖k i‖) →
      S.wave n (mid v) k = 0 := by
    intro n
    have h := energy_bounded_wave S (h := c.hbar) (indBB hA) n (hi v)
    rw [boundedInd _ hA, ← hF] at h
    filter_upwards [h, hSoft n] with k hk hs hBad
    rw [← hFull]
    change S.wave n (x.F.energy.P A (hi v)) k = 0
    rw [hk, hs hBad, smul_zero]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL₀ := zero_lt_one.trans_le hL
  have hBSmall : B ≤ L^(-(1/4) : ℝ) := by
    calc
      _ ≤ (L^(1/100 : ℝ)*L^η)/L := by dsimp only [B]; gcongr
      _ = L^(1/100+η-1 : ℝ) := by
        rw [← Real.rpow_add hL₀]
        conv_lhs => arg 2; rw [← Real.rpow_one L]
        rw [← Real.rpow_sub hL₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hPow : (B/d)^(4*j) ≤ (1/d)^(4*j)/L^j := by
    apply (pow_le_pow_left₀ (div_nonneg hB hd.le)
      (div_le_div_of_nonneg_right hBSmall hd.le) (4*j)).trans_eq
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]
    rw [show (-(1/4) : ℝ) * ((4*j : ℕ) : ℝ) = -(j : ℝ) by push_cast; ring,
      Real.rpow_neg hL₀.le, Real.rpow_natCast, one_div, inv_pow]
    ring
  have hNum := rareReturn_outgoing_high_inverse_number S c.quantum.le hB hd (4*j) hSoftMid
  rw [← hF, hFloor] at hNum
  obtain ⟨e, he, heN⟩ := hGain hId hy
  refine ⟨e, he, heN.trans ?_⟩
  calc
    _ ≤ C*((B/d)^(4*j)*‖mid v‖) := mul_le_mul_of_nonneg_left hNum hC
    _ ≤ C*(((1/d)^(4*j)/L^j)*‖v‖) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul hPow (response_projection_contract E hA v) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [K]; ring

end Insertion

end QG.Scalar.Fields
