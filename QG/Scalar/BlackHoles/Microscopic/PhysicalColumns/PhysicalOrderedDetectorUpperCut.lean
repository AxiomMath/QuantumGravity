import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedDetector
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitGrid
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerComparisonBounds

/-! The entry price bounds the body levels of the literal continued resident columns. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson QG.Recognition
open scoped Classical InnerProductSpace Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private gridCoordinate gridCoordinate_ext gridLabel gridSumEnergy_exists
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
open private partnerBodyColumn from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodySum
open private partnerEmpty_gridCut partnerEmpty_pull_gridCut
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitGrid
open private extraction from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private partnerWindow partnerWindow_mem from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerComparisonBounds

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem turn_fixed_of_commute {K : Hilbert} (R : Spectrum K) (U : Unitary K K)
    (hR : R.P (Ico 0 (2 * Real.pi)) = 1) (hU : R.bounded cis = unitaryOp U)
    (Q : Op K) (hQ : Function.Commute U Q) {χ : ℝ → ℝ}
    (hχ : QG.ScalarModel.BH.step χ (Real.pi / 2) (3 * Real.pi / 2))
    (t : ℝ) (i : Fin 2) (v : K.E) (hv : Q v = v) :
    Q (R.bounded (fun u => fractional χ t u i 0) v) =
      R.bounded (fun u => fractional χ t u i 0) v := by
  have hInv : Function.Commute U.symm Q := by
    intro w
    apply U.injective
    rw [U.apply_symm_apply, hQ (U.symm w), U.apply_symm_apply]
  have hInt (z : ℤ) : Q (partnerSignedIterate U z v) = partnerSignedIterate U z v := by
    cases z with
    | ofNat n =>
      change Q (U^[n] v) = U^[n] v
      rw [← hQ.iterate_left n v, hv]
    | negSucc n =>
      change Q (U.symm^[n.succ] v) = U.symm^[n.succ] v
      rw [← hInv.iterate_left n.succ v, hv]
  let n := ⌊t⌋
  let l := Int.fract t
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have ht : (n : ℝ) + l = t := Int.floor_add_fract t
  let a (q : ℤ) := visitFourierCoeff (fun u => fractional χ l u i 0) q
  let u (N : ℕ) := ∑ q ∈ partnerWindow N, a q • partnerSignedIterate U (n + q) v
  let w := R.bounded (fun u => fractional χ t u i 0) v
  obtain ⟨C, _, htail⟩ := visitFirstColumn_fourier_tail hχ i 1
  have hlim : Tendsto u atTop (𝓝 w) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hden : Tendsto (fun N : ℕ => 1 + (N : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have hsmall : Tendsto (fun N : ℕ => C * ‖v‖ / (1 + (N : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_) hsmall
    have h := partnerTurn_truncation R U hR hU hχ n l hl i (partnerWindow N) v
    rw [ht] at h
    change ‖w - u N‖ ≤ _ at h
    rw [dist_comm, dist_eq_norm]
    exact h.trans (by
      rw [← div_mul_eq_mul_div]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      simpa only [pow_one] using (htail l hl).2 (partnerWindow N) (by positivity : 0 < 1 + (N : ℝ)) (by
        intro q hq
        have hn : N ≤ q.natAbs := le_of_lt (lt_of_not_ge fun h => hq ((partnerWindow_mem N q).mpr h))
        exact add_le_add_right (Nat.cast_le.mpr hn : (N : ℝ) ≤ (q.natAbs : ℝ)) 1))
  apply tendsto_nhds_unique ((Q.continuous.tendsto w).comp hlim)
  apply hlim.congr
  intro N
  change u N = Q (u N)
  simp only [u, map_sum, map_smul, hInt]

variable {c : Constants} {s : IdleLaw.Setting} {x : Realized c} {d : Mesh s}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ}

private theorem partnerGridAtom_body_zero (hs : 0 < spacing s) {initial m : ℕ}
    (hm : initial < m) (j : Fin (dimension d m)) (a : Option D.Index) (u : x.H.E) :
    (partnerGridEnergy x d D).P {PartnerWalk.levelPrice d initial} (partnerBody x d D m j a u) = 0 := by
  by_cases ha : PartnerWalk.legal s m a
  · let b : PartnerBodyIndex d D := ⟨m, j, ⟨a, ha⟩⟩
    let price (i : PartnerBodyIndex d D) := PartnerWalk.levelPrice d i.1
    rw [partnerBody, dite_eq_left ha]
    apply gridCoordinate_ext x
    intro i
    apply Lp.ext
    have h := (gridSumEnergy_exists x (s := s) price).choose_spec
      {PartnerWalk.levelPrice d initial} (measurableSet_singleton _)
      (partnerBodyColumn x d D b u) i
    have hz := Lp.coeFn_zero ℂ 2 (waveMeasure i.2)
    rw [map_zero]
    by_cases hi : i.1 = b
    · filter_upwards [h, hz] with k hk hk0
      have hnot : gridLabel (c := c) (s := s) price i k ∉ ({PartnerWalk.levelPrice d initial} : Set ℝ) := by
        change price i.1 + ∑ l, center s (frequency c (k l)) ∉ ({PartnerWalk.levelPrice d initial} : Set ℝ)
        rw [hi, mem_singleton_iff]
        exact ne_of_gt ((partnerLevelPrice_strictMono (d := d) hs hm).trans_le
          (le_add_of_nonneg_right (Finset.sum_nonneg (fun l _ => by
            unfold IdleLaw.center IdleLaw.mass
            exact mul_nonneg (Nat.cast_nonneg _) hs.le))))
      exact hk.trans (by rw [ite_eq_right hnot, hk0]; rfl)
    · have hz' : gridCoordinate x i (partnerBodyColumn x d D b u) = 0 := by
        change (visitSectors x).coordinate i.2 (lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E)
          2 b u i.1) = 0
        rw [lp.single_apply_ne _ _ _ hi, map_zero]
      filter_upwards [h, hz] with k hk hk0
      refine hk.trans ?_
      simp only [hz', hk0, Pi.zero_apply, ite_self]
  · rw [partnerBody_invalid x d D m j a ha, zero_apply, map_zero]

private theorem partnerGridAtom_adjoint_zero (hs : 0 < spacing s) {initial m : ℕ}
    (hm : initial < m) (j : Fin (dimension d m)) (a : Option D.Index)
    {v : (partnerBodyHilbert x d D).E}
    (hv : (partnerGridEnergy x d D).P {PartnerWalk.levelPrice d initial} v = v) :
    (partnerBody x d D m j a).adjoint v = 0 := by
  let Q := (partnerGridEnergy x d D).P {PartnerWalk.levelPrice d initial}
  let L := partnerBody x d D m j a
  have he : Q.comp L = 0 := ContinuousLinearMap.ext fun u => partnerGridAtom_body_zero hs hm j a u
  have he' := congrArg ContinuousLinearMap.adjoint he
  rw [ContinuousLinearMap.adjoint_comp,
    show Q.adjoint = Q from ((partnerGridEnergy x d D).symm _ (measurableSet_singleton _)).star_eq] at he'
  rw [← hv]
  simpa only [ContinuousLinearMap.comp_apply, map_zero, zero_apply] using DFunLike.congr_fun he' v

namespace StationaryExterior

variable {H : Harmonics} {F : Barrier} {P : PartnerPorts.Data x H F d D}
  (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

/-- The complete real-time resident continuation stays in the entrance price atom. -/
theorem ongoing_gridAtom {χ : ℝ → ℝ}
    (hχ : QG.ScalarModel.BH.step χ (Real.pi / 2) (3 * Real.pi / 2))
    (initial : ℕ) {v : (partnerBodyHilbert x d D).E}
    (hv : v ∈ PartnerComparison.initial (data (P := P) G A K E hmargin decay) initial)
    (t : ℝ) (i : Fin 2) :
    let W := data (P := P) G A K E hmargin decay
    let Q := (partnerGridEnergy x d D).P {PartnerWalk.levelPrice d initial}
    Q (W.ongoing χ t i v) = W.ongoing χ t i v := by
  let W := data (P := P) G A K E hmargin decay
  let S : Set ℝ := {PartnerWalk.levelPrice d initial}
  let hS : MeasurableSet S := measurableSet_singleton _
  let Q := W.energy.P S
  have hc : Function.Commute W.comparison.map Q :=
    DFunLike.congr_fun (W.comparison.preservesEnergy S hS).eq
  have hf : Function.Commute W.Sfull Q := partnerBodyFree_gridCut x d D hS
  have hU : Function.Commute W.U Q := hf.comp_left hc
  have hTurn : Q (W.turnComponent χ t i v) = W.turnComponent χ t i v :=
    turn_fixed_of_commute W.circle W.U W.spectral.1 W.spectral.2 Q hU hχ _ i v
      (initial_gridAtom G A K E hmargin decay initial hv)
  let L := W.energy.bounded (forward 1 t)
  have hL : Function.Commute Q L := by
    intro u
    dsimp only [Q, L]
    rw [← boundedInd W.energy hS, boundedMul W.energy (indBB hS) (forwardBB 1 t),
      boundedMul W.energy (forwardBB 1 t) (indBB hS), mul_comm]
  have hProj (u : (partnerBodyHilbert x d D).E) :
      Q (projector W.empty u) = projector W.empty (Q u) := by
    change (partnerGridEnergy x d D).P S (partnerEmpty x d D (extraction (partnerEmpty x d D) u)) =
      partnerEmpty x d D (extraction (partnerEmpty x d D) ((partnerGridEnergy x d D).P S u))
    rw [partnerEmpty_pull_gridCut x d D hS, partnerEmpty_gridCut x d D hS]
  change Q ((1 - projector W.empty) (L (W.turnComponent χ t i v))) =
    (1 - projector W.empty) (L (W.turnComponent χ t i v))
  simp only [sub_apply, one_apply_eq_self, map_sub]
  rw [hProj (L (W.turnComponent χ t i v)), hL _, hTurn]

end StationaryExterior
namespace PhysicalOrderedDetector

open QG.Canonical.BH.IdleLaw (Feed Live detector)
open PhysicalOrderedSlotRealization (literalColumn literalColumn_eq_zero_iff literalColumn_invalid_resident)
open PhysicalPolygonResidualSupport (Windows)
open private sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead
open PhysicalStationaryOpening (Family)
open QG.Scalar.Integration (registeredStationaryCoefficient)
open private zeroCoefficient_of_zeroContinued from QG.Scalar.Integration.Emission.RegisteredStationarySupport
open private pair_zero_right from QG.Canonical.BlackHoles.KineticCut

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {radius : Radius} {cal : Body.Calibration radius}
  (A : Family B) (key : Live B) (G : Feed cal (A.table.atKey key))

private theorem seed_mem_initial (g : Mat3) (e : PartnerFrame.Signs)
    (j : Fin (A.table.atKey key).orient) :
    let P := A.table.atKey key
    QG.Canonical.BH.IdleLaw.seed G g e j ∈ PartnerComparison.initial P.transport P.initial := by
  dsimp only [QG.Canonical.BH.IdleLaw.seed, PartnerEntry.seed]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨(k, a), rfl⟩

private theorem moving_resident_zero_above_entry (i : Fin 2) (m k : ℕ)
    (hm : (A.table.atKey key).initial < m) (g : Mat3) (e : PartnerFrame.Signs)
    (j : Fin (A.table.atKey key).orient) (a : Option (A.table.atKey key).partnerFrame.Index) (t : ℝ) :
    QG.Canonical.BH.IdleLaw.moving (A.table.atKey key) G.E (.resident i m k) t a (QG.Canonical.BH.IdleLaw.seed G g e j) = 0 := by
  let P := A.table.atKey key
  let Z := A.atKey key
  by_cases hk : 0 < m ∧ k < dimension (A.table.atKey key).d m
  · rw [QG.Canonical.BH.IdleLaw.moving, dite_eq_left hk]
    have hv := StationaryExterior.ongoing_gridAtom Z.contact Z.allocation Z.partnerDesign
      Z.exterior Z.partnerClearance Z.decay P.shape P.initial (seed_mem_initial A key G g e j) t i
    exact partnerGridAtom_adjoint_zero Z.contact.spacing_pos hm ⟨k, hk.2⟩ a hv
  · simp [QG.Canonical.BH.IdleLaw.moving, hk]

/-- The registered coefficient on the original recoil continuation
vanishes at every resident label strictly above the canonical entry. -/
theorem registeredStationaryCoefficient_resident_zero_above_entry (v : x.H.E)
    (i : Fin 2) (m k : ℕ) (hm : (A.table.atKey key).initial < m) :
    registeredStationaryCoefficient A key G (.resident i m k) v = 0 := by
  apply zeroCoefficient_of_zeroContinued
  intro g e q
  simp only [QG.Canonical.BH.IdleLaw.fieldContinued, QG.Canonical.BH.IdleLaw.travelling, moving_resident_zero_above_entry A key G i m k hm,
    map_zero, pair_zero_right, Finset.sum_const_zero]

variable (v : x.H.E) (hw : Windows key.val G.bodies.C)

/-- The same bound holds on the original signed Fock column. -/
theorem literalColumn_resident_zero_above_entry (i : Fin 2) (m k : ℕ)
    (hm : (A.table.atKey key).initial < m) :
    literalColumn A key G v hw (.resident i m k) = 0 :=
  (literalColumn_eq_zero_iff A key G v hw _).mpr
    (registeredStationaryCoefficient_resident_zero_above_entry A key G v i m k hm)

/-- Every nonzero literal resident column pays at most the entry mass,
which is bounded by twice the live key mass. -/
theorem literalColumn_resident_mass_le (i : Fin 2) (m k : ℕ)
    (hn : literalColumn A key G v hw (.resident i m k) ≠ 0) : mass key.val m ≤ 2 * key.val.2.1 := by
  let Z := A.atKey key
  have hm : m ≤ (A.table.atKey key).initial :=
    le_of_not_gt fun h => hn (literalColumn_resident_zero_above_entry A key G v hw i m k h)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) Z.contact.spacing_pos.le).trans Z.entryBand.2

private theorem detector_of_zero (R : ℝ) (u : x.H.E) (hu : u = 0) : detector R key u := by
  subst u
  intro n
  filter_upwards [QG.Scalar.Fields.wave_zero (sectors x) n] with p hp σ hn
  exact (hn (congrFun hp σ)).elim

/-- On sufficiently large active dyads, the apparatus detects every
literal column with the original selector. For larger apparatus radii,
the TT retention condition is on the actual nonzero Fock samples. -/
theorem eventually_literalColumn_detector :
    ∀ᶠ j : ℕ in atTop, ∀ (key : Live B), key.val.1 = j →
      ∀ (G : Feed cal (A.table.atKey key)) (v : x.H.E) (hw : Windows key.val G.bodies.C)
        (z : Slot) (R : ℝ), QG.ScalarModel.BH.active R j →
      (r j < R → ∀ n, ∀ᵐ p : Shell n ∂volume, ∀ σ,
        x.F.wave n (literalColumn A key G v hw z) p σ ≠ 0 →
        ∀ i ∈ clockParticles c (r j) p σ, σ i ≠ sc → R ^ (4 / 5 : ℝ) < frequency c (p i)) →
      detector R key (literalColumn A key G v hw z) := by
  filter_upwards [eventually_active_caps, eventually_active_band_margins] with j hcap hband key hk
    G v hw z R hActive hTT
  subst j
  have hR : 0 ≤ R := by
    have hr : 0 < r key.val.1 := by unfold r; positivity
    linarith only [hr, hActive.2]
  obtain ⟨hW, ⟨hN, hE⟩, hhigh⟩ := hcap key.val rfl key.property.2.1 R hActive
  obtain ⟨hSL, hSU, hRT, hRS, hbands⟩ := hband key.val rfl R hActive
  have hRetain : ∀ n, ∀ᵐ p : Shell n ∂volume, ∀ σ,
      x.F.wave n (literalColumn A key G v hw z) p σ ≠ 0 →
      ∀ i ∈ clockParticles c (r key.val.1) p σ, σ i ≠ sc →
        R ^ (4 / 5 : ℝ) < frequency c (p i) := by
    by_cases hLarge : r key.val.1 < R
    · exact hTT hLarge
    · exact fun n => ae_of_all _ fun p σ _ i hi hsc => selected_tt_retained hR (le_of_not_gt hLarge) hi hsc
  by_cases hLow : mass key.val z.amount ≤ threshold key.val
  · exact literalColumn_low_detector A key G v hw z R hLow hW hN hE hSL hSU hRT hRS hRetain
  cases z with
  | departed i date => exact (hLow (departed_is_low i date)).elim
  | resident i m k =>
    by_cases hzero : literalColumn A key G v hw (.resident i m k) = 0
    · exact detector_of_zero key R _ hzero
    have hvalid : 0 < m ∧ k < dimension (A.table.atKey key).d m := by
      by_contra h
      exact hzero (literalColumn_invalid_resident A key G v hw i m k h)
    have hh : threshold key.val < mass key.val m := lt_of_not_ge hLow
    have hm := literalColumn_resident_mass_le A key G v hw i m k hzero
    have hτ : G.bodies.τ ≤ 1 := G.bodies.range.2.2.trans (by norm_num)
    have hC : 0 ≤ G.bodies.C := zero_le_one.trans G.bodies.range.1.le
    obtain ⟨hHN, hHE⟩ := hhigh G.bodies.C (mass key.val m) G.bodies.τ hw hC hh hm hτ
    exact literalColumn_high_detector A key G v hw i ⟨k, hvalid.2⟩ hvalid.1 hh R
      (hbands _ _ hw hh) hW hHN hHE hSL hSU hRetain

end PhysicalOrderedDetector
end QG.Scalar.Microscopic
