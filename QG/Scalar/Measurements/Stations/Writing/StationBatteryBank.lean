import QG.Scalar.Measurements.Stations.Writing.StationFlag

/-! One incoming stock and all programmed banks on the same equipment. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Witness QG.Spectral QG.Recognition

set_option autoImplicit false

private abbrev stationIdle : Hilbert := .mk ℂ

private abbrev stationIdleBasis : HilbertBasis Unit ℂ stationIdle.E :=
  (OrthonormalBasis.singleton Unit ℂ).toHilbertBasis

private abbrev stationIdleSpectrum : Spectrum stationIdle :=
  basisSpectrum stationIdleBasis (fun _ => 0)

private theorem stationIdle_wait (c : Constants) (t : ℝ) (z : stationIdle.E) :
    stationIdleSpectrum.bounded (forward c.hbar t) z = z := by
  have h := (basisDiagonal stationIdleBasis (fun _ => (0 : ℝ))).boundedAt (forwardBB c.hbar t) ()
  have h' : stationIdleSpectrum.bounded (forward c.hbar t) (1 : stationIdle.E) = 1 := by
    rw [OrthonormalBasis.coe_toHilbertBasis] at h
    simpa only [OrthonormalBasis.singleton_apply, forward, mul_zero, zero_div,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] using h
  rw [← show z • (1 : stationIdle.E) = z by simp, map_smul, h']

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]

private def stationSpectator (s : Group → Slot) : Iso stationIdle (Register (Group → Slot)) :=
  LinearIsometry.toSpanSingleton ℂ _ ((EuclideanSpace.basisFun (Group → Slot) ℂ).norm_eq_one s)

omit [Fintype ι] [Fintype Key] in
private theorem stationSpectator_apply (s : Group → Slot) (z : stationIdle.E) :
    stationSpectator s z = z • ket s := rfl

/-- The active bits choose between the nominal incoming slots and the
programme's chosen physical exits. -/
def stationSlotPattern (D : StationBatteryData Group Slot) (key : Group → Key)
    (out : Group → Slot) (y : Key → Bool) : Group → Slot :=
  fun i => if y (key i) then D.nominal i else out i

variable {c : Constants} (x : Realized c) (D : StationBatteryData Group Slot)
  (key : Group → Key) {L : ℝ} (hL : 0 < L)

/-- All programmes start with exactly the same all-true stock. -/
abbrev stationBatteryIncoming :
    FlagStock.Incoming (P := stationBatteryApparatus (ι := ι) x D key hL)
      (stationBatteryColumns x D key hL) where
  idle := stationIdle
  spectrum := stationIdleSpectrum
  embed := stationSpectator D.nominal

variable (hinj : Function.Injective key) (out : Group → Slot)

theorem stationBatteryBank_level (n : ι → ℕ) (y : Key → Bool) :
    stationEquipmentLevel D key ((n, y), stationSlotPattern D key out y) =
      FlagStock.levelEnergy (fun i => stationBatteryFlag (ι := ι) x D key hL hinj i)
        (fun i => stationBatteryExit x D key hL hinj i (out i)) y := by
  apply Finset.sum_congr rfl
  intro i _
  change D.level i (y (key i)) (stationSlotPattern D key out y i) =
    if y (key i) then D.level i true (D.nominal i) else D.level i false (out i)
  cases hy : y (key i) <;> simp [stationSlotPattern, hy]

/-- Form a bank with the literal bit and slot energies. Its identities hold
on all bit patterns, including those absent from the occupied bank. -/
def stationBatteryBank :
    FlagStock.Bank (stationBatteryIncoming (ι := ι) x D key hL) key
      (fun i => stationBatteryFlag x D key hL hinj i)
      (fun i => stationBatteryExit x D key hL hinj i (out i)) where
  distinct := hinj
  spectator y := stationSpectator (stationSlotPattern D key out y)
  incoming := by
    change stationSpectator _ = stationSpectator D.nominal
    congr
  occupied := by
    intro y _ n z i
    let p := ((n, y), stationSlotPattern D key out y)
    let op := (stationBatteryFlagSplit (ι := ι) (Slot := Slot) key i).left.pull
      (StationFlags.pointer (ket (y (key i), p.2 i)))
    have hvec :
        (if y (key i) then (stationBatteryFlag (ι := ι) x D key hL hinj i).incoming.vector
          else (stationBatteryExit x D key hL hinj i (out i)).level.vector) =
          ket (y (key i), p.2 i) := by
      change (if y (key i) then stationFlagBasis Slot (true, D.nominal i)
        else stationFlagBasis Slot (false, out i)) = _
      cases hy : y (key i) <;> simp only [p, stationSlotPattern, hy, Bool.false_eq_true,
        ite_false, ite_true] <;> exact stationRegisterBasis_ket _
    dsimp only
    rw [hvec, stationSpectator_apply, map_smul, stationEquipmentColumns_ket, map_smul]
    congr 1
    have hp := stationEquipmentFlag_pointer key i (y (key i), p.2 i) p
    exact hp.trans (ite_eq_left rfl)
  free := by
    intro y _ n z t
    change (stationEquipmentSpectrum (ι := ι) c D key L).bounded (forward c.hbar t)
        (stationEquipmentColumns ι Key Group Slot |>.V (n,y)
          (stationSpectator (stationSlotPattern D key out y) z)) = _
    rw [stationIdle_wait, stationSpectator_apply, map_smul, stationEquipmentColumns_ket,
      map_smul, stationEquipmentSpectrum_wait, stationBatteryBank_level x D key hL hinj out]
    exact smul_comm _ _ _

theorem stationBatteryBank_column (n : ι → ℕ) (y : Key → Bool) (z : stationIdle.E) :
    (stationBatteryBank x D key hL hinj out).column n y z =
      z • stationEquipmentBasis ι Key Group Slot ((n, y), stationSlotPattern D key out y) := by
  change (stationEquipmentColumns ι Key Group Slot).V (n,y) (stationSpectator _ z) = _
  rw [stationSpectator_apply, map_smul, stationEquipmentColumns_ket]

end QG.Scalar.Measurements.Stations
