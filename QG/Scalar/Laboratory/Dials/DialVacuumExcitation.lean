import QG.Scalar.Laboratory.Dials.DialOccupationSlice
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry
import QG.Scalar.Fields.Occupation.FockSector

/-! A nonzero ordinary vacuum projection and the actual dial excitations. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.Timing

variable {c : Constants} {x : Realized c} {r : ℕ}

private def dialSectors (x : Realized c) : Sectors x.H :=
  ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

private theorem wave_vacuum_zeroSector (x : Realized c) :
    x.F.wave 0 x.F.o =ᵐ[volume] fun _ _ => 1 := by
  apply Eventually.of_forall
  intro k
  funext a
  rw [Subsingleton.elim k 0, Subsingleton.elim a default, vacuum_empty x.F]

private theorem vacuum_in_number_zero (x : Realized c) :
    x.F.number.P (Set.Iic (0 : ℝ)) x.F.o = x.F.o := by
  apply (dialSectors x).ext
  intro n
  change x.F.wave n (x.F.number.P (Set.Iic (0 : ℝ)) x.F.o) =ᵐ[volume] x.F.wave n x.F.o
  rcases n with _ | n
  · filter_upwards [x.F.count (Set.Iic (0 : ℝ)) measurableSet_Iic 0 x.F.o] with k hk
    simpa using hk
  · filter_upwards [x.F.count (Set.Iic (0 : ℝ)) measurableSet_Iic (n + 1) x.F.o,
      vacuum_positive x.F (Nat.succ_ne_zero n)] with k hk h
    simp [h] at hk ⊢
    exact hk

private theorem dial_wave_smul (x : Realized c) (n : ℕ) (a : ℂ) (v : x.H.E) :
    x.F.wave n (a • v) =ᵐ[volume] a • x.F.wave n v :=
  (dialSectors x).wave_smul n a v

private theorem wave_scalar_vacuum_zero (x : Realized c) (a : ℂ) :
    x.F.wave 0 (a • x.F.o) =ᵐ[volume] fun _ _ => a := by
  filter_upwards [dial_wave_smul x 0 a x.F.o, wave_vacuum_zeroSector x] with k hs hv
  funext i
  simp [hs, hv, Pi.smul_apply]

private theorem wave_scalar_vacuum_other (x : Realized c) (a : ℂ) {n : ℕ} (hn : n ≠ 0) :
    x.F.wave n (a • x.F.o) =ᵐ[volume] 0 := by
  filter_upwards [dial_wave_smul x n a x.F.o, vacuum_positive x.F hn] with k hs hv
  simp [hs, hv]

private theorem finitePacket_scalar_vacuum (x : Realized c) (a : ℂ) :
    finitePacket x (a • x.F.o) := by
  refine ⟨0, ?_, ?_⟩
  · simp [map_smul, vacuum_in_number_zero x]
  · intro n
    cases n with
    | zero =>
        refine ⟨fun _ _ => a, ?_, fun _ _ => contDiff_const, HasCompactSupport.of_compactSpace _, ?_⟩
        · exact wave_scalar_vacuum_zero x a
        · intro _ _ i
          exact Fin.elim0 i
    | succ n =>
        refine ⟨0, ?_, fun _ _ => contDiff_const, HasCompactSupport.zero, ?_⟩
        · exact wave_scalar_vacuum_other x a (Nat.succ_ne_zero n)
        · simp

private theorem oneParticle_exists (x : Realized c) {f : Amp} (hf : Amplitude f) :
    ∃ v : x.H.E, x.F.wave 1 v =ᵐ[volume] exponentialSector f 1 ∧
      ∀ n, n ≠ 1 → x.F.wave n v =ᵐ[volume] 0 :=
  Fields.single_sector (dialSectors x) (exponential_valid hf 1)

private def oneParticle (x : Realized c) {f : Amp} (hf : Amplitude f) : x.H.E :=
  (oneParticle_exists x hf).choose

private theorem oneParticle_wave (x : Realized c) {f : Amp} (hf : Amplitude f) :
    x.F.wave 1 (oneParticle x hf) =ᵐ[volume] exponentialSector f 1 :=
  (oneParticle_exists x hf).choose_spec.1

private theorem oneParticle_other (x : Realized c) {f : Amp} (hf : Amplitude f)
    {n : ℕ} (hn : n ≠ 1) : x.F.wave n (oneParticle x hf) =ᵐ[volume] 0 :=
  (oneParticle_exists x hf).choose_spec.2 n hn

private theorem wave_scaled_oneParticle_other (x : Realized c) {f : Amp}
    (hf : Amplitude f) (z : ℂ) {n : ℕ} (hn : n ≠ 1) :
    x.F.wave n (z • oneParticle x hf) =ᵐ[volume] 0 := by
  filter_upwards [dial_wave_smul x n z (oneParticle x hf), oneParticle_other x hf hn]
    with k hs hv
  simp [hs, hv]

private theorem oneParticle_pair (x : Realized c) {f g : Amp} (hf : Amplitude f)
    (hg : Amplitude g) : ⟪oneParticle x hf, oneParticle x hg⟫_ℂ = pairAmp f g := by
  have h := Fields.sector_only_pairing (dialSectors x)
    (fun _ hn => oneParticle_other x hg hn) (oneParticle x hf)
  change _ = sectorInner (x.F.wave 1 (oneParticle x hf)) (x.F.wave 1 (oneParticle x hg)) at h
  rw [h, sectorInner_congr (oneParticle_wave x hf) (oneParticle_wave x hg), exponential_inner]
  simp

private theorem oneParticle_unit (x : Realized c) {f : Amp} (hf : Amplitude f)
    (h : pairAmp f f = 1) : ‖oneParticle x hf‖ = 1 := by
  have hp := congrArg Complex.re ((oneParticle_pair x hf hf).trans h)
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at hp
  nlinarith [norm_nonneg (oneParticle x hf)]

private theorem vacuum_unit_norm (x : Realized c) : ‖x.F.o‖ = 1 := by
  have hp := congrArg Complex.re (vacuum_unit x.F)
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, Complex.one_re] at hp
  nlinarith [norm_nonneg x.F.o]

private theorem oneParticle_mate_pair (x : Realized c) {f g : Amp} (hf : Amplitude f)
    (hg : Amplitude g) (u v : ℂ) :
    ⟪u • oneParticle x hf, x.θ.boundary.symmetry.mate (v • oneParticle x hg)⟫_ℂ =
      conj u * conj v * pairAmp f (realMate g) := by
  let m := x.θ.boundary.symmetry.mate
  have hzero (n : ℕ) (hn : n ≠ 1) :
      x.F.wave n (m (v • oneParticle x hg)) =ᵐ[volume] 0 := by
    apply (QG.Scalar.Binding.vacancyFock_wave_mate x.F x.θ.boundary.symmetry _ _).trans
    apply (mateSector_congr (wave_scaled_oneParticle_other x hg v hn)).trans
    exact Eventually.of_forall fun k => funext fun a => by simp [mateSector]
  have hOne : x.F.wave 1 (m (v • oneParticle x hg)) =ᵐ[volume]
      conj v • exponentialSector (realMate g) 1 := by
    apply (QG.Scalar.Binding.vacancyFock_wave_mate x.F x.θ.boundary.symmetry _ _).trans
    apply (mateSector_congr ((dial_wave_smul x 1 v _).trans
      ((oneParticle_wave x hg).const_smul v))).trans
    exact Eventually.of_forall fun k => funext fun a => by
      simp [mateSector, exponentialSector, realMate]
  have hu : x.F.wave 1 (u • oneParticle x hf) =ᵐ[volume] u • exponentialSector f 1 :=
    (dial_wave_smul x 1 u _).trans ((oneParticle_wave x hf).const_smul u)
  have h := Fields.sector_only_pairing (dialSectors x) hzero (u • oneParticle x hf)
  change _ = sectorInner (x.F.wave 1 (u • oneParticle x hf))
    (x.F.wave 1 (m (v • oneParticle x hg))) at h
  rw [h, sectorInner_congr hu hOne, sector_smul_left, sector_smul_right, exponential_inner]
  simp [mul_assoc]

private theorem dropSlot_quasiMeasurePreserving (n : ℕ) (i : Fin (n+1)) :
    Measure.QuasiMeasurePreserving (fun k : Shell (n+1) => k ∘ i.succAbove) volume volume :=
  Measure.quasiMeasurePreserving_snd.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space3) i).quasiMeasurePreserving

private theorem excite_scalar_vacuum (x : Realized c) {f : Amp} (hf : Amplitude f)
    (z : ℂ) : excite x f (z • x.F.o) (z • oneParticle x hf) := by
  refine ⟨wave_scaled_oneParticle_other x hf z (by decide), ?_⟩
  intro n
  cases n with
  | zero =>
      have hv : ∀ᵐ k : Shell 1 ∂volume, ∀ i : Fin 1,
          x.F.wave 0 (z • x.F.o) (k ∘ i.succAbove) = fun _ => z := by
        apply ae_all_iff.mpr
        intro i
        exact (dropSlot_quasiMeasurePreserving 0 i).ae
          (p := fun k => x.F.wave 0 (z • x.F.o) k = fun _ => z) (wave_scalar_vacuum_zero x z)
      filter_upwards [dial_wave_smul x 1 z (oneParticle x hf), oneParticle_wave x hf, hv]
        with k hz hk hv a
      simp [hz, hk, exponentialSector, hv, Pi.smul_apply, mul_comm]
  | succ n =>
      have ha : n + 1 + 1 ≠ 1 := by omega
      have hv : ∀ᵐ k : Shell (n+1+1) ∂volume, ∀ i : Fin (n+1+1),
          x.F.wave (n+1) (z • x.F.o) (k ∘ i.succAbove) = 0 := by
        apply ae_all_iff.mpr
        intro i
        exact (dropSlot_quasiMeasurePreserving (n+1) i).ae
          (p := fun k => x.F.wave (n+1) (z • x.F.o) k = 0)
          (wave_scalar_vacuum_other x z (Nat.succ_ne_zero n))
      filter_upwards [wave_scaled_oneParticle_other x hf z ha, hv] with k hk hv a
      simp [hk, hv]

private abbrev ComplexLine : Hilbert := .mk ℂ

private def lineIso (v : x.H.E) (hv : ‖v‖ = 1) : Iso ComplexLine x.H where
  toFun z := z • v
  map_add' := fun z w => add_smul z w v
  map_smul' := fun c z => mul_smul c z v
  norm_map' := fun z => by simp [norm_smul, hv]

variable {w : Field x} {ι : Type} [Fintype ι] {G : OscFrame w ι}
  {U : Ordinary G} {m : ℕ} {F : Canonical.Spares.Frame U m}

private def vacuumSlice (M : InstalledDialModes F r) :
    DialOccupationSlice (x := x) M.f ComplexLine where
  empty := lineIso x.F.o (vacuum_unit_norm x)
  packet := finitePacket_scalar_vacuum x
  occupied i :=
    let hf := (M.smooth i.1 i.2).1.1
    lineIso (oneParticle x hf) (oneParticle_unit x hf (by simpa using
      (M.distinct i.1 i.2 i.1 i.2).1))
  one i := excite_scalar_vacuum x (M.smooth i.1 i.2).1.1
  separate := by
    intro i j hij u v
    change ⟪u • oneParticle x (M.smooth i.1 i.2).1.1,
      v • oneParticle x (M.smooth j.1 j.2).1.1⟫_ℂ = 0
    have hn : ¬(i.1 = j.1 ∧ i.2 = j.2) := fun h => hij (Prod.ext h.1 h.2)
    rw [inner_smul_left, inner_smul_right, oneParticle_pair,
      (M.distinct i.1 i.2 j.1 j.2).1]
    simp [hn]
  reflected := by
    intro i j u v
    change ⟪u • oneParticle x (M.smooth i.1 i.2).1.1,
      x.θ.boundary.symmetry.mate (v • oneParticle x (M.smooth j.1 j.2).1.1)⟫_ℂ = 0
    rw [oneParticle_mate_pair, (M.distinct i.1 i.2 j.1 j.2).2, mul_zero]

omit [Fintype ι] in
/-- The same Fourier bank gives a nonzero dial on the ordinary Fock
vacuum line. This is the zero nonclock occupation case. -/
theorem InstalledDialModes.vacuumDialBank (M : InstalledDialModes F r) :
    ∃ B : Canonical.Timing.DialBank x r, B.f = M.f ∧
      B.Q x.F.o = x.F.o ∧ B.Q ≠ 0 ∧ Canonical.Spares.disjointClock F B ∧
      ∀ s k z, z ∈ tsupport (B.f s k) → c.length * ‖z‖ ≤ Canonical.InstalledSupply.lowEdge x / 2 := by
  let A := vacuumSlice M
  let B := A.toDialBank M.smooth M.distinct
  have h : A.empty (1 : ComplexLine.E) = x.F.o := by
    change (1 : ℂ) • x.F.o = _
    exact one_smul _ _
  refine ⟨B, rfl, ?_, A.stockProjection_nonzero (v := (1 : ComplexLine.E)) one_ne_zero,
    M.forInstalledLowGram B rfl⟩
  exact h ▸ A.stockProjection_fixed (1 : ComplexLine.E)

/-- A vacuum dial with the installed low-support and working-plane bounds
exists at every finite Fourier cutoff. -/
theorem exists_vacuumDialBank (F : Canonical.Spares.Frame U m) (r : ℕ) :
    ∃ B : Canonical.Timing.DialBank x r,
      B.Q x.F.o = x.F.o ∧ B.Q ≠ 0 ∧ Canonical.Spares.disjointClock F B ∧
      ∀ s k z, z ∈ tsupport (B.f s k) → c.length * ‖z‖ ≤ Canonical.InstalledSupply.lowEdge x / 2 := by
  obtain ⟨M⟩ := exists_installedDialModes F r
  obtain ⟨B, _, hB⟩ := M.vacuumDialBank
  exact ⟨B, hB⟩

end QG.Scalar.Laboratory
