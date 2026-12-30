import QG.Scalar.Measurements.Stations.Waves.StationWaveProbes

/-! A probe on a longer Fourier period reads the same early switch. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b t r a l C : ℝ} {D : Canonical.Null.Diamond e b z}
  {H : Harmonics} {I : Band} {X g : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}

/-- Restrict the probe field to the active interval and keep the full-period readout. -/
theorem StationWaveProbes.read_early (P : StationWaveProbes I X b t a l u v g)
    (V : Canonical.Null.Inverse H D true C) (hRead : StationOddReading V I P.trace)
    {d : ℝ} (ha : a < d) (hdl : d ≤ l) (ht : Icc a d ⊆ Ioo t (b-r)) (hr : 0 ≤ r)
    (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo a d) (hOne : (∫ s in a..d, g s) = 1)
    (hX : StrictMonoOn X (Icc I.A I.B)) (hd : ∀ s ∈ Icc I.A I.B, DifferentiableAt ℝ X s)
    (hA : 0 < X I.A) (hB : X I.B ≤ r)
    {Y : Profile} (hY : completed D.B Y)
    (hReg : ∀ m, ContDiff ℝ ∞ (Y m) ∧ tsupport (Y m) ⊆ I.range)
    (hOdd : ∀ m, m.type ≠ .odd → Y m = 0)
    {F : ℕ → Profile} {J : ModeIndex → ℝ × ℝ → ℝ}
    {U : ModeIndex → ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hTrace : ∀ m, ∀ s ∈ Icc I.A I.B, F 0 m (X s) = Y m s)
    (hFace : ∀ m, tsupport (F 0 m) ⊆ Ioo (X I.A) (X I.B))
    (hU : ∀ m, StationWavePaths b t r 9 u v m (J m) (fun i => F i m) (U m))
    (w : Label) :
    HasSum (fun m => ∫ s in a..l, ⟪P.path w m s,stationWaveSwitch g (U m) s⟫_ℝ)
      (2 * (pairAmp (amplitude c.hbar w) (V.f Y)).im) := by
  have hSub : Icc a d ⊆ Icc a l := Icc_subset_Icc le_rfl hdl
  let early : StationWaveProbes I X b t a d u v g :=
    { path := P.path
      trace := P.trace
      continuous := P.continuous
      odd := P.odd
      master := by
        intro label m hm
        obtain ⟨Z, k, W, hZ, hk, hW, hP, hRep⟩ := P.master label m hm
        exact ⟨Z, k, W, hZ, hk, hW.mono hSub, fun s hs' => hP s (hSub hs'), hRep⟩ }
  apply (early.read V hRead ha ht hr hg hs hOne hX hd hA hB hY hReg hOdd hTrace hFace hU w).congr_fun
  intro m
  change (∫ s in a..l, ⟪P.path w m s,stationWaveSwitch g (U m) s⟫_ℝ) =
    ∫ s in a..d, ⟪P.path w m s,stationWaveSwitch g (U m) s⟫_ℝ
  rw [intervalIntegral.integral_of_le (ha.le.trans hdl), intervalIntegral.integral_of_le ha.le]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right hdl)
  intro s hs'
  have hOff : s ∉ tsupport g := fun h => hs'.2 (Ioo_subset_Ioc_self (hs h))
  simp only [stationWaveSwitch, image_eq_zero_of_notMem_tsupport hOff,
    (HasDerivAt.of_notMem_tsupport hOff).deriv, mul_zero, zero_smul, add_zero, inner_zero_right]

end QG.Scalar.Measurements.Stations
