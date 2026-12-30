import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalMountedBodyActions
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions

/-! Transport of the original finite slot sum before the common restoration. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel.BH.IdleLaw hiding travelling moving
open QG.Canonical.BH.IdleLaw (Opening Feed Live travelling moving seed)
open QG.Scalar.Binding
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalMountedPlacedActions

open PhysicalMountedBodyActions
open PhysicalPreassignedBodies (EnergyRotation)
open PhysicalFrozenOpticalActions (ContinuedSign ContinuedRotation
  continuedSign_of_placed continuedRotation_of_placed)
open private rotMatrix inverseRotation rotMatrix_proper rotate_rotMatrix
  from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRotation
open private recoilTurn from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenOpticalActions

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : IdleLaw.Setting}
  {P : Opening B s} {b : Radius} {p : Body.Calibration b} (G : Feed p P)

/-- Below threshold, only the empty partner coordinate is legal. -/
theorem low_placed_sum (z : Slot) (h : mass s z.amount ≤ threshold s)
    (u : Option P.partnerFrame.Index → x.H.E) :
    (∑ l, G.place z l (u l)) = G.pack z (u none) := by
  rw [Fintype.sum_option]
  simp [Feed.place, PartnerWalk.legal, h, not_lt_of_ge h]

/-- Above threshold, every original stored index is retained. -/
theorem high_placed_sum (z : Slot) (h : threshold s < mass s z.amount)
    (u : Option P.partnerFrame.Index → x.H.E) :
    (∑ l, G.place z l (u l)) = ∑ l, G.stored z l (u (some l)) := by
  rw [Fintype.sum_option]
  simp [Feed.place, PartnerWalk.legal, h, not_le_of_gt h]

private theorem pair_zero_right {H K W : Hilbert} (D : Split H K W) (v : H.E) :
    D.pair v 0 = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℂ), D.inner]
  simp

/-- The high departed rows have no stored travelling legs. This also
applies to a departed row whose recorded amount is above threshold. -/
theorem departed_travelling_some (a : Fin 3) (t : Option ℕ) (l : P.partnerFrame.Index)
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    travelling G v g e (.departed a t) (some l) q = 0 := by
  simp [travelling, moving, pair_zero_right]

/-- An invalid resident has no travelling leg on any stored coordinate. -/
theorem invalid_resident_travelling (a : Fin 2) (m k : ℕ)
    (h : ¬(0 < m ∧ k < dimension P.d m)) (l : Option P.partnerFrame.Index)
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs) (q : Four) :
    travelling G v g e (.resident a m k) l q = 0 := by
  simp [travelling, moving, h, pair_zero_right]

/-- Covariance of the low finite sum follows from the original travelling
identity on its one legal coordinate. -/
theorem low_placed_sign (z : Slot) (h : mass s z.amount ≤ threshold s)
    (u v : Option P.partnerFrame.Index → x.H.E)
    (ht : u none = x.θ.boundary.symmetry.sign (v none)) :
    (∑ l, G.place z l (u l)) = x.θ.boundary.symmetry.sign (∑ l, G.place z l (v l)) := by
  rw [low_placed_sum G z h, low_placed_sum G z h, ht, low_pack_sign G z h]

theorem low_placed_rotation (hE : EnergyRotation x) (L : Lorentz)
    (hL : L.L (1, 0) = (1, 0)) (z : Slot) (h : mass s z.amount ≤ threshold s)
    (u v : Option P.partnerFrame.Index → x.H.E)
    (ht : u none = x.F.boost L (v none)) :
    (∑ l, G.place z l (u l)) = x.F.boost L (∑ l, G.place z l (v l)) := by
  rw [low_placed_sum G z h, low_placed_sum G z h, ht, low_pack_rotation G hE L hL z h]

/-- The finite high scalar sum requires the inverse-leg comparison with
the same diagonal scalar phase as the stored body operator. -/
theorem high_placed_sign (a : Fin 2) {m : ℕ} (hm : 0 < m)
    (hh : threshold s < mass s m) (k : Fin (dimension P.d m)) (ε : ℂ)
    (hFill : let b := (G.bodies.large m hm hh).filling k
      x.θ.boundary.symmetry.sign b = ε • b)
    (u v : Option P.partnerFrame.Index → x.H.E)
    (ht : ∀ l : P.partnerFrame.Index, u (some l) =
      (ε * PartnerFrame.character l.2 (false, true)) •
        x.θ.boundary.symmetry.sign (v (some l))) :
    let z := Slot.resident a m k.val
    (∑ l, G.place z l (u l)) = x.θ.boundary.symmetry.sign (∑ l, G.place z l (v l)) := by
  dsimp only
  have h : threshold s < mass s (Slot.resident a m k.val).amount := hh
  rw [high_placed_sum G _ h, high_placed_sum G _ h, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [ht l, map_smul, high_stored_sign G a hm hh k l ε hFill]

/-- The stored action and travelling action are paired by summing over
both original partner indices. The order of the finite sums is immaterial. -/
theorem high_placed_rotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0))
    (g : Mat3) (hg : spinFrame g)
    (hSpatial : ∀ u i, (L.L (0, u)).2 i = g.mulVec u i)
    (a : Fin 2) {m : ℕ} (hm : 0 < m) (hh : threshold s < mass s m)
    (k : Fin (dimension P.d m)) (u v : Option P.partnerFrame.Index → x.H.E)
    (ht : ∀ l : P.partnerFrame.Index, u (some l) = ∑ i,
      P.partnerFrame.rotation g l i • x.F.boost L (v (some i))) :
    let z := Slot.resident a m k.val
    (∑ l, G.place z l (u l)) = x.F.boost L (∑ l, G.place z l (v l)) := by
  dsimp only
  have h : threshold s < mass s (Slot.resident a m k.val).amount := hh
  rw [high_placed_sum G _ h, high_placed_sum G _ h, map_sum]
  simp_rw [ht, map_sum, map_smul,
    high_stored_rotation G L hL g hg hSpatial a hm hh k]
  exact Finset.sum_comm

section Continuation

open PhysicalStationaryOpening (Family)

variable (A : Family B) (key : Live B) (G' : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key
local notation "S" => x.θ.boundary.symmetry.sign

/-- After the precut, signed seed, moving leg and two-wave join, the
remaining comparisons concern the empty partner coordinate below the
threshold and the phase-weighted stored coordinates above it. -/
structure TravellingSign (v : x.H.E) : Prop where
  low : ∀ (z : Slot), mass key.val z.amount ≤ threshold key.val →
    ∀ e : PartnerFrame.Signs, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
      travelling G' (S v) q.1 e z none q.2 =
        S (travelling G' v q.1 (e.1, !e.2) z none q.2)
  high : ∀ (a : Fin 2) (m : ℕ) (hm : 0 < m)
    (hh : threshold key.val < mass key.val m) (k : Fin (dimension (O).d m)),
    ∃ ε : ℂ,
      S ((G'.bodies.large m hm hh).filling k) = ε • (G'.bodies.large m hm hh).filling k ∧
      ∀ e : PartnerFrame.Signs, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
        ∀ l : (O).partnerFrame.Index,
          let z := Slot.resident a m k.val
          travelling G' (S v) q.1 e z (some l) q.2 =
            (ε * PartnerFrame.character l.2 (false, true)) •
              S (travelling G' v q.1 (e.1, !e.2) z (some l) q.2)

/-- The same moving old and new legs must transform with the actual
rest-frame pullback and the stored partner rotation matrix. -/
structure TravellingRotation (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (v : x.H.E) : Prop where
  low : ∀ (z : Slot), mass key.val z.amount ≤ threshold key.val →
    let I := inverseRotation (vacancyLorentzRotation L hL)
    ∀ e : PartnerFrame.Signs, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
      travelling G' (x.F.boost L v) q.1 e z none q.2 =
        x.F.boost L (travelling G' v (rotMatrix I * q.1) e z none (recoilTurn I.val q.2))
  high : ∀ (a : Fin 2) (m : ℕ) (_hm : 0 < m)
    (_hh : threshold key.val < mass key.val m) (k : Fin (dimension (O).d m)),
    let R := vacancyLorentzRotation L hL
    let I := inverseRotation R
    ∀ e : PartnerFrame.Signs, ∀ᵐ q ∂(O).frame.μ.prod (volume : Measure Four),
      ∀ l : (O).partnerFrame.Index,
        let z := Slot.resident a m k.val
        travelling G' (x.F.boost L v) q.1 e z (some l) q.2 =
          ∑ i, (O).partnerFrame.rotation (rotMatrix R) l i • x.F.boost L
            (travelling G' v (rotMatrix I * q.1) e z (some i) (recoilTurn I.val q.2))

/-- The original finite sum and centre restoration give the scalar
continuation law on every resident and departed slot. -/
theorem continued_sign (z : Slot) (v : x.H.E) (ht : TravellingSign A key G' v) :
    ContinuedSign A key G' z v := by
  apply continuedSign_of_placed
  intro e
  by_cases h : mass key.val z.amount ≤ threshold key.val
  · filter_upwards [ht.low z h e] with q hq
    exact low_placed_sign G' z h _ _ hq
  have hh := lt_of_not_ge h
  cases z with
  | departed a t =>
    exact ae_of_all _ fun q => by
      rw [high_placed_sum G' _ hh, high_placed_sum G' _ hh]
      simp only [departed_travelling_some, map_zero, Finset.sum_const_zero]
  | resident a m k =>
    by_cases hv : 0 < m ∧ k < dimension (O).d m
    · obtain ⟨ε, hFill, hMove⟩ := ht.high a m hv.1 hh ⟨k, hv.2⟩
      filter_upwards [hMove e] with q hq
      exact high_placed_sign G' a hv.1 hh ⟨k, hv.2⟩ ε hFill _ _ hq
    · exact ae_of_all _ fun q => by
        rw [high_placed_sum G' _ hh, high_placed_sum G' _ hh]
        simp only [invalid_resident_travelling G' a m k hv, map_zero, Finset.sum_const_zero]

private theorem rest_spatial (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) :
    ∀ u i, (L.L (0, u)).2 i = (rotMatrix (vacancyLorentzRotation L hL)).mulVec u i := by
  intro u i
  rw [vacancyLorentzRotation_apply L hL]
  exact (congrArg (fun p : Space3 => p i) (rotate_rotMatrix (vacancyLorentzRotation L hL) u)).symm

/-- The restored field comparison uses the same inverse frame and
recoil pullback in the original mounted coefficient. -/
theorem continued_rotation (hEnergy : EnergyRotation x) (L : Lorentz)
    (hL : L.L (1, 0) = (1, 0)) (z : Slot) (v : x.H.E)
    (ht : TravellingRotation A key G' L hL v) : ContinuedRotation A key G' L hL z v := by
  apply continuedRotation_of_placed
  dsimp only
  intro e
  by_cases h : mass key.val z.amount ≤ threshold key.val
  · filter_upwards [ht.low z h e] with q hq
    exact low_placed_rotation G' hEnergy L hL z h _ _ hq
  have hh := lt_of_not_ge h
  cases z with
  | departed a t =>
    exact ae_of_all _ fun q => by
      rw [high_placed_sum G' _ hh, high_placed_sum G' _ hh]
      simp only [departed_travelling_some, map_zero, Finset.sum_const_zero]
  | resident a m k =>
    by_cases hv : 0 < m ∧ k < dimension (O).d m
    · filter_upwards [ht.high a m hv.1 hh ⟨k, hv.2⟩ e] with q hq
      exact high_placed_rotation G' L hL _ (rotMatrix_proper _) (rest_spatial L hL)
        a hv.1 hh ⟨k, hv.2⟩ _ _ hq
    · exact ae_of_all _ fun q => by
        rw [high_placed_sum G' _ hh, high_placed_sum G' _ hh]
        simp only [invalid_resident_travelling G' a m k hv, map_zero, Finset.sum_const_zero]

end Continuation

section StationarySource

open OpeningInactiveStore (ReleasedRead)
open PhysicalFrozenChart (frozenInputProjection)
open PhysicalRecoilEventCovariance (completedFrozenInput nativeRecoilFourier)
open PhysicalStationaryLink (FeedInputs source)
open private momentumCut from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockAngularActions

variable {a : QG.Canonical.BH.Inputs B} {cal : IncidentCalibration.OnInputs a}
  {A : PhysicalStationaryOpening.Family B}
  [∀ key : Live B, IsSeparable (a.released.placement (r key.val.1)).labelMeasure]
  [∀ key : Live B, SFinite (a.released.placement (r key.val.1)).labelMeasure]
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)
  (inputs : ∀ key : Live B, FeedInputs (p := p) cal A key)

/-- Restrict the suppliers to the original frozen projection of the
literal stationary source. The sealed placed read can use these rows
with the same native mask hypotheses as before. -/
theorem frozenRows_of_mounted
    (hEnergy : EnergyRotation x)
    (hMomentum : ∀ (U : Set Space3), MeasurableSet U → ∀ (k : Live B) (v : x.H.E),
      frozenInputProjection reads k v = v →
        ∀ᵐ q : Four ∂volume, ∀ᵐ l ∂(a.released.placement (r k.val.1)).labelMeasure,
          let μ := (a.released.placement (r k.val.1)).labelMeasure
          nativeRecoilFourier μ (completedFrozenInput k reads (momentumCut U v)) (l,q) =
            if (c.hbar / c.length) • q.2 ∈ U then
              nativeRecoilFourier μ (completedFrozenInput k reads v) (l,q) else 0)
    (hScalar : ∀ (k : Live B) (v : x.H.E), frozenInputProjection reads k v = v →
      TravellingSign A k (source reads inputs k) v)
    (hRotation : ∀ (L : Lorentz) (hL : L.L (1, 0) = (1, 0)) (k : Live B) (v : x.H.E),
      frozenInputProjection reads k v = v → TravellingRotation A k (source reads inputs k) L hL v) :
    PhysicalAdmittedColumnActions.FrozenRowActions reads A (source reads inputs) :=
  PhysicalFrozenOpticalActions.frozenRows_of_completed_and_continued reads inputs hMomentum
    (fun k v hv z => continued_sign A k (source reads inputs k) z v (hScalar k v hv))
    (fun L hL k v hv z => continued_rotation A k (source reads inputs k) hEnergy L hL z v
      (hRotation L hL k v hv))

end StationarySource

end QG.Scalar.Microscopic.PhysicalMountedPlacedActions
