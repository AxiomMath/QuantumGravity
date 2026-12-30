import QG.Scalar.Laboratory.Communication.WorkingSpace.LowDisplacement
import QG.Scalar.Laboratory.Communication.Offers.AlignedReset
import QG.Scalar.Laboratory.Communication.Apertures.BandInstalled
import QG.Scalar.Laboratory.Communication.WorkingSpace.LowMatrix
import QG.Scalar.Laboratory.Communication.Controllers.ShiftedBlock

/-! The installed physical pulse can be applied after the band adjoint or
inserted as a vector in the position packet before that adjoint. -/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply Canonical.Timing
open ScalarModel.Lab (Means Step Frequency Envelopes packet)
open ContinuousLinearMap
open OccupationSeries (matrixUnit)
open QG.Scalar.Laboratory (occupiedClock)

private theorem pullOp_apply {H : Hilbert} (J : Unitary H H) (B : Op H) (v : H.E) :
    pullOp J B v = J.symm (B (J v)) := rfl

private theorem band_packet_insert {c : Constants} {x : Realized c} {j : ℕ}
    {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H} (hT : BandReader x S j T)
    (hJ : x.J S.vac = x.o) (E : Envelopes) (B : Op x.H)
    (hB : BandCommutes S (lowRegion x) (pullOp x.J B)) :
    B (x.J (T.adjoint ((packet_vector_memLp E j S.vac).toLp _))) =
      x.J (T.adjoint ((packet_vector_memLp E j (x.J.symm (B x.o))).toLp _)) := by
  let Q := pullOp x.J B
  let v := x.J.symm (B x.o)
  let u₀ := (packet_vector_memLp E j S.vac).toLp _
  let u := (packet_vector_memLp E j v).toLp _
  have hQvac : Q S.vac = v := by
    change pullOp x.J B S.vac = x.J.symm (B x.o)
    rw [pullOp_apply, hJ]
  have hLp : Q.compLp u₀ = u := by
    apply Lp.ext
    filter_upwards [Q.coeFn_compLp u₀, (packet_vector_memLp E j S.vac).coeFn_toLp,
      (packet_vector_memLp E j v).coeFn_toLp] with X hX hVac hV
    change u₀ X = packet E j X • S.vac at hVac
    change u X = packet E j X • v at hV
    rw [hX, hVac, hV, map_smul, hQvac]
  have h := congrArg x.J (hT.insert hB u₀)
  change x.J (pullOp x.J B (T.adjoint u₀)) = x.J (T.adjoint (Q.compLp u₀)) at h
  rw [pullOp_apply, x.J.apply_symm_apply] at h
  exact h.trans (congrArg (fun z => x.J (T.adjoint z)) hLp)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {j m order : ℕ} {ε : ℝ} {U : StockBand A j ε}
  {F : Canonical.Spares.Frame U.D m}
  {M : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
  {S : Sectors x.H} {T : x.H.E →L[ℂ] FrameSpace x.H}

set_option maxHeartbeats 600000 in
/-- Each installed physical column is the finite clock sum of the exact
low matrix units followed by the corrected working displacement, with
zero on nonzero high input. -/
theorem BandReader.installed_physicalState_matrixUnits (hT : BandReader x S j T)
    (P : Frame U F order) (σ : Shear c) (β : WhiteBasis)
    (hx : x.θ.boundary = σ.boundary S β) (hJ : x.J S.vac = x.o)
    (D : Columns x.H (Low ι m U.r → ℕ))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.Φ (Sum.elim P.q (modeQ ∘ P.clock) i)) (w.Φ (Sum.elim P.p (modeP ∘ P.clock) i)) i)
    (e : ℕ ≃ Occupations ι m U.r) (H : Circle U.D M ε y g t)
    (hw : 0 < H.weight U.r) (s : Preset) (i : ℕ) :
    (AlignedReset.physicalState e P H hw s).vec i =
      if e i ∘ Sum.inr = 0 then
        ∑ k : Frequency U.r, (H.initial k / (H.weight U.r : ℂ)) •
          w.W (∑ l, (-y l (-1)) • P.p (.inl l))
            (matrixUnit D (Sum.elim 0 (occupiedClock (s, k) false)) (e i ∘ Sum.inl)
              (x.J (T.adjoint ((packet_vector_memLp U.E j S.vac).toLp _))))
      else 0 := by
  have hOcc (k : Frequency U.r) :
      occupied (m := m) s k (0 : ι → ℕ) =
        Sum.elim (Sum.elim (0 : (ι ⊕ Fin m) → ℕ) (occupiedClock (s, k) false)) (fun _ => 1) := by
    funext l
    rcases l with ((l | l) | l) | l <;> try rfl
    simp [occupied, occupiedClock, changeNumber, Function.update_apply]
  have hRead (k : Frequency U.r) := hT.installed_matrixUnit_vacuum P σ β hx hJ D hD
    (Sum.elim 0 (occupiedClock (s, k) false)) (e i)
  simp only [← hOcc] at hRead
  rw [AlignedReset.physicalState_vec, installed_shiftedColumn_eq_physical_sum σ S β hx]
  change (∑ k : Frequency U.r, (H.initial k / (H.weight U.r : ℂ)) •
    w.W (∑ l, (-y l (-1)) • P.p (.inl l)) (matrixUnit P.toColumns (occupied s k 0) (e i) x.o)) = _
  simp_rw [hRead]
  split_ifs
  · rfl
  · simp only [map_zero, smul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 600000 in
/-- In each surviving index the band adjoint may instead act on the
position packet times the ordinary-coordinate physical pulse on the
vacuum. Nonzero high input gives zero. -/
theorem BandReader.installed_physicalState_insert (hT : BandReader x S j T)
    (P : Frame U F order) (σ : Shear c) (β : WhiteBasis)
    (hx : x.θ.boundary = σ.boundary S β) (hJ : x.J S.vac = x.o)
    (D : Columns x.H (Low ι m U.r → ℕ))
    (hD : ∀ i, ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E)
      (w.Φ (Sum.elim P.q (modeQ ∘ P.clock) i)) (w.Φ (Sum.elim P.p (modeP ∘ P.clock) i)) i)
    (e : ℕ ≃ Occupations ι m U.r) (H : Circle U.D M ε y g t)
    (hw : 0 < H.weight U.r) (s : Preset) (i : ℕ) :
    (AlignedReset.physicalState e P H hw s).vec i =
      if e i ∘ Sum.inr = 0 then
        x.J (T.adjoint ((packet_vector_memLp U.E j (x.J.symm
          (∑ k : Frequency U.r, (H.initial k / (H.weight U.r : ℂ)) •
            w.W (∑ l, (-y l (-1)) • P.p (.inl l))
              (matrixUnit D (Sum.elim 0 (occupiedClock (s, k) false)) (e i ∘ Sum.inl) x.o)))).toLp _))
      else 0 := by
  rw [hT.installed_physicalState_matrixUnits P σ β hx hJ D hD e H hw s i]
  split_ifs <;> try rfl
  let r (l : ι) := -y l (-1)
  let W := unitaryOp (w.W (∑ l, r l • P.p (.inl l)))
  let R (k : Frequency U.r) :=
    matrixUnit D (Sum.elim 0 (occupiedClock (s, k) false)) (e i ∘ Sum.inl)
  let z (k : Frequency U.r) := H.initial k / (H.weight U.r : ℂ)
  let B : Op x.H := ∑ k : Frequency U.r, z k • W.comp (R k)
  have hB_apply (u : x.H.E) : B u = ∑ k, z k • W (R k u) := by
    simp only [B, sum_apply, smul_apply, comp_apply]
  have hB_pull (u : x.H.E) :
      pullOp x.J B u = ∑ k, z k • pullOp x.J W (pullOp x.J (R k) u) := by
    simp only [pullOp_apply, hB_apply, map_sum, map_smul, x.J.apply_symm_apply]
  have hW : BandCommutes S (lowRegion x) (pullOp x.J W) :=
    installed_working_displacement_bandCommutes σ S β hx P r
  have hR (k : Frequency U.r) : BandCommutes S (lowRegion x) (pullOp x.J (R k)) :=
    installed_low_matrixUnit_bandCommutes σ S β hx P D hD _ _
  have hB : BandCommutes S (lowRegion x) (pullOp x.J B) := by
    intro f hf hfHigh u
    simp only [hB_pull, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hR k f hf hfHigh, hW f hf hfHigh]
  simpa only [hB_apply] using! band_packet_insert hT hJ U.E B hB

end QG.Scalar.Measurements.Laboratory
