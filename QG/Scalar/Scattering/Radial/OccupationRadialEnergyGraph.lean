import QG.Scalar.Scattering.Radial.OccupationRadialAdjoint
import QG.Scalar.Scattering.Radial.RadialEnergyProductGraph
import QG.Spectral.Cuts

/-! Maximal energy graphs on the realized occupation radial carrier. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {H : Hilbert}

private def fockCoordinates {hbar : ℝ} (F : Fock H hbar) : Boson.Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

/-- The maximal energy graph gives componentwise multiplication on the Cartesian waves. -/
theorem fock_energy_graph_wave {hbar : ℝ} (F : Fock H hbar) {f : ℝ → ℂ}
    (hf : Measurable f) (v w : H.E) :
    Graph (F.energy.mult f) v w ↔ ∀ n : ℕ,
      ∀ᵐ k ∂volume, F.wave n w k = f (freeTotal hbar k).1 • F.wave n v k := by
  let S := fockCoordinates F
  let q (i : Boson.WaveIndex) (k : Shell i.1) := (freeTotal hbar k).1
  have hq (i : Boson.WaveIndex) : Measurable (q i) :=
    measurable_fst.comp ((Boson.ShellObservable.charge hbar).measurable i.1)
  have hp (B : Set ℝ) (hB : MeasurableSet B) (w : H.E) (i : Boson.WaveIndex) :
      ∀ᵐ k ∂Boson.waveMeasure i,
        S.coordinate i (F.energy.P B w) k = if q i k ∈ B then S.coordinate i w k else 0 := by
    rw [F.totalEnergy B hB]
    filter_upwards [F.particles (Prod.fst ⁻¹' B) (measurable_fst hB) i.1 w,
      S.coordinate_ae i (F.charge.P (Prod.fst ⁻¹' B) w), S.coordinate_ae i w] with k hk hu hv
    rw [hu]
    by_cases h : q i k ∈ B
    · rw [ite_eq_left h, hv]
      rw [ite_eq_left (show freeTotal hbar k ∈ Prod.fst ⁻¹' B from h)] at hk
      exact congrFun hk i.2
    · rw [ite_eq_right h]
      rw [ite_eq_right (show freeTotal hbar k ∉ Prod.fst ⁻¹' B from h)] at hk
      exact congrFun hk i.2
  rw [QG.Spectral.sectorGraph S.coordinate_sum hq hp hf v w]
  constructor
  · intro hw n
    refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun k hk => funext hk
    filter_upwards [hw ⟨n, i⟩, S.coordinate_ae ⟨n, i⟩ w, S.coordinate_ae ⟨n, i⟩ v]
      with k hk hu hv
    exact hu.symm.trans (hk.trans (congrArg (f (freeTotal hbar k).1 * ·) hv))
  · intro hw i
    filter_upwards [hw i.1, S.coordinate_ae i w, S.coordinate_ae i v] with k hk hu hv
    exact hu.trans ((congrFun hk i.2).trans (congrArg (f (freeTotal hbar k).1 * ·) hv.symm))

private theorem ae_occupationLogMassShell_cartesian (c : Constants) (ϑ : Cutoff) (n : ℕ)
    {P : Shell (2+n) → Prop} (h : ∀ᵐ k ∂volume, P k) :
    ∀ᵐ z ∂occupationLogMassProduct n,
      P (c.hbar⁻¹ • occupationLogMassShell ϑ z) := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    (inv_ne_zero c.quantum.ne')).ae h
  have hp := hs.filter_mono (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
    (fun p => ENNReal.ofReal (onShell p))).ae_le
  exact (quasiMeasurePreserving_occupationLogMassShell ϑ n).ae hp

private theorem restWave_of_shell_smul {n : ℕ} (ϑ : Cutoff) (P : Space3) (q : Shell n)
    (y : ℝ) (i : Spins n) {u v : Sector n} (a : ℂ)
    (h : u (shellAt q (massAt ϑ y) (momentumAt ϑ P y)) =
      a • v (shellAt q (massAt ϑ y) (momentumAt ϑ P y))) :
    restWave ϑ P q u y i = a * restWave ϑ P q v y i := by
  simp only [restWave, transport, h, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ a, ← Finset.mul_sum]

private theorem occupationFockRestLp_of_wave (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar)
    (n : ℕ) (i : Spins (2+n)) (f : ℝ → ℂ) (v w : H.E)
    (hw : ∀ᵐ k ∂volume, F.wave (2+n) w k = f (freeTotal c.hbar k).1 • F.wave (2+n) v k) :
    ∀ᵐ z ∂occupationLogMassProduct n, occupationFockRestLp c ϑ F n i w z =
      f (momentumAt ϑ z.1.1 z.2).1 * occupationFockRestLp c ϑ F n i v z := by
  filter_upwards [occupationFockRestLp_ae c ϑ F n i w,
    occupationFockRestLp_ae c ϑ F n i v,
    ae_occupationLogMassShell_cartesian c ϑ n hw,
    ae_occupationLogMassProduct_restTotal n] with z hw' hv hw hrest
  rw [hw', hv]
  have hT : total (occupationLogMassShell ϑ z) = momentumAt ϑ z.1.1 z.2 :=
    total_shellAt_momentumAt ϑ z.1.2 hrest z.1.1 z.2
  have he : freeTotal c.hbar (c.hbar⁻¹ • occupationLogMassShell ϑ z) =
      momentumAt ϑ z.1.1 z.2 := by
    rw [freeTotal_eq_total, smul_inv_smul₀ c.quantum.ne', hT]
  apply restWave_of_shell_smul
  funext j
  have hj := congrFun hw j
  change F.wave (2+n) w (c.hbar⁻¹ • occupationLogMassShell ϑ z) j = _ at hj
  rw [he] at hj
  unfold occupationLogMassShell at hj
  simp only [invariant, hj, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (f _)]

/-- The power symbol with a constant nonnegative energy shift. -/
def radialFockEnergySymbol (s a e : ℝ) : ℂ := ((s + e) ^ a : ℝ)

theorem radialFockEnergySymbol_measurable (s a : ℝ) : Measurable (radialFockEnergySymbol s a) := by
  unfold radialFockEnergySymbol
  fun_prop

/-- The exact maximal Fock power graph pulls back to the product energy graph. -/
theorem occupationFockRestLp_energy_graph (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar)
    (n : ℕ) (i : Spins (2+n)) (s a : ℝ) {v w : H.E}
    (hw : Graph (F.energy.mult (radialFockEnergySymbol s a)) v w) :
    RadialEnergyProductGraph ϑ Prod.fst (fun _ => s) a
      (occupationFockRestLp c ϑ F n i v) (occupationFockRestLp c ϑ F n i w) :=
  occupationFockRestLp_of_wave c ϑ F n i _ v w
    ((fock_energy_graph_wave F (radialFockEnergySymbol_measurable s a) v w).mp hw (2+n))


/-- Common bound for the weighted image over all valid widths and occupations. -/
def occupationRadialGraphBound (ϑ : Cutoff) (B a : ℝ) : ℝ :=
  occupationRadialBound ϑ + radialEnergyCommuteSchurBound none B a

theorem occupationRadialGraphBound_nonneg (ϑ : Cutoff) {B : ℝ} (hB : 0 ≤ B) (a : ℝ) :
    0 ≤ occupationRadialGraphBound ϑ B a :=
  add_nonneg (occupationRadialBound_nonneg ϑ) (radialEnergyCommuteSchurBound_nonneg (width := none) trivial hB a)

private theorem radialEnergyCommuteSchurBound_le_star {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (a : ℝ) :
    radialEnergyCommuteSchurBound width B a ≤ radialEnergyCommuteSchurBound none B a := by
  cases width with
  | none => exact le_rfl
  | some w =>
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw.2 (by norm_num)) (radialEnergyCommuteEntryBound_nonneg hB a)

variable {c : Constants} {x : Realized c} {ϑ : Cutoff} {width : ℕ → Option ℝ}

/-- The full realized Fock graph is preserved with a bound independent of the width policy. -/
theorem occupationRadial_energy_graph (T : Carrier x ϑ width)
    (hscreen : OccupationRadialRestScreen x ϑ width) {B : ℝ}
    (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {s : ℝ} (hs : 0 ≤ s) (a : ℝ)
    {v w : x.H.E} (hw : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) v w) :
    ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol s a)) (T.op v) y ∧
      ‖y‖ ≤ occupationRadialGraphBound ϑ B a * ‖w‖ := by
  let f := radialFockEnergySymbol s a
  have hf : Measurable f := radialFockEnergySymbol_measurable s a
  let C := occupationRadialGraphBound ϑ B a
  have hC : 0 ≤ C := occupationRadialGraphBound_nonneg ϑ hB a
  apply (QG.Spectral.sharpCutBound x.F.energy hf (T.op v) (C * ‖w‖)).mpr
  intro N
  let u := x.F.energy.bounded (Recognition.cut f N) (T.op v)
  change ‖u‖ ≤ C * ‖w‖
  have hsector (n : ℕ) :
      (sectorInner (x.F.wave n u) (x.F.wave n u)).re ≤
        C ^ 2 * (sectorInner (x.F.wave n w) (x.F.wave n w)).re := by
    have hcart := fock_energy_bounded_wave x.F (Recognition.cutBB hf N) n (T.op v)
    by_cases hn : 2 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [occupationFockRestLp_sector_diag c ϑ x.F m u,
        occupationFockRestLp_sector_diag c ϑ x.F m w, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      let μ := (volume : Measure Space3).prod (occupationRestMeasure m)
      let R := radialProductOperator μ (radialWidthOperator ϑ (width (2+m)))
      let D := radialEnergyProductCommute μ ϑ (T.widthValid (2+m)) hB hcut
        measurable_fst (measurable_const (a := s)) (fun _ => hs) a
      let V := occupationFockRestLp c ϑ x.F m i
      have hp := radialEnergyProduct_graph ϑ (T.widthValid (2+m)) hB hcut
        measurable_fst (measurable_const (a := s)) (fun _ => hs) a
        (occupationFockRestLp_energy_graph c ϑ x.F m i s a hw)
      have hT := occupationFockRestLp_carrier T hscreen m i v
      change V (T.op v) = R (V v) at hT
      have hgraph : (R + D) (V w) =ᵐ[occupationLogMassProduct m]
          fun z => f (momentumAt ϑ z.1.1 z.2).1 * V (T.op v) z := by
        rw [hT]
        exact hp
      have hcutwave := occupationFockRestLp_of_wave c ϑ x.F m i
        (Recognition.cut f N) (T.op v) u hcart
      have hnorm : ‖V u‖ ≤ ‖(R + D) (V w)‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hgraph, hcutwave] with z hz hz'
        change ‖V u z‖ ≤ ‖((R + D) (V w)) z‖
        rw [hz', hz]
        by_cases h : (momentumAt ϑ z.1.1 z.2).1 ∈ Recognition.band f N
        · simp [Recognition.cut, h, V]
        · simpa [Recognition.cut, h] using
            (norm_nonneg (f (momentumAt ϑ z.1.1 z.2).1 * V (T.op v) z))
      refine hnorm.trans ((R + D).le_of_opNorm_le ?_ (V w))
      exact (norm_radialEnergyProduct_graphOperator_le μ ϑ (T.widthValid (2+m)) hB hcut
        measurable_fst (measurable_const (a := s)) (fun _ => hs) a).trans
        (add_le_add (radialWidthOperator_norm_le ϑ _) (radialEnergyCommuteSchurBound_le_star
          (T.widthValid (2+m)) hB a))
    · have hz : x.F.wave n u =ᵐ[volume] 0 := by
        filter_upwards [hcart, T.wave_small (Nat.lt_of_not_ge hn) v] with k hk hk'
        change x.F.wave n u k = 0
        rw [hk, hk', Pi.zero_apply, smul_zero]
      rw [Boson.sectorInner_congr hz hz]
      have hz' : (sectorInner (0 : Sector n) 0).re = 0 := by simp [sectorInner]
      rw [hz']
      exact mul_nonneg (sq_nonneg _) (sectorInner_diag_nonneg _)
  have hu := fock_sector_diagonal_hasSum x.F u
  have hy := (fock_sector_diagonal_hasSum x.F w).mul_left (C ^ 2)
  have hsq := hu.summable.tsum_le_tsum hsector hy.summable
  rw [hu.tsum_eq, hy.tsum_eq, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

/-- The fixed and star realized radial operators preserve all shifted or homogeneous energy powers. -/
theorem occupationRadialCarrier_energy_graph (x : Realized c) (ϑ : Cutoff) (width : ℕ → Option ℝ)
    (hwidth : ∀ n, WidthValid (width n)) {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B)
    {s : ℝ} (hs : 0 ≤ s) (a : ℝ) {v w : x.H.E}
    (hw : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) v w) :
    ∃ y, Graph (x.F.energy.mult (radialFockEnergySymbol s a))
      ((occupationRadialCarrier x ϑ width hwidth).op v) y ∧
        ‖y‖ ≤ occupationRadialGraphBound ϑ B a * ‖w‖ :=
  occupationRadial_energy_graph (occupationRadialCarrier x ϑ width hwidth)
    (occupationRadialCarrier_restScreen x ϑ width) hB hcut hs a hw


/-- The relative commutator has the uniform Schur bound on every maximal graph pair. -/
theorem occupationRadial_energy_commutator_le (T : Carrier x ϑ width)
    (hscreen : OccupationRadialRestScreen x ϑ width) {B : ℝ}
    (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {s : ℝ} (hs : 0 ≤ s) (a : ℝ)
    {v w y : x.H.E} (hw : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) v w)
    (hy : Graph (x.F.energy.mult (radialFockEnergySymbol s a)) (T.op v) y) :
    ‖y - T.op w‖ ≤ radialEnergyCommuteSchurBound none B a * ‖w‖ := by
  let C := radialEnergyCommuteSchurBound none B a
  let u := y - T.op w
  have hsector (n : ℕ) :
      (sectorInner (x.F.wave n u) (x.F.wave n u)).re ≤
        C ^ 2 * (sectorInner (x.F.wave n w) (x.F.wave n w)).re := by
    by_cases hn : 2 ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [occupationFockRestLp_sector_diag c ϑ x.F m u,
        occupationFockRestLp_sector_diag c ϑ x.F m w, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      let μ := (volume : Measure Space3).prod (occupationRestMeasure m)
      let R := radialProductOperator μ (radialWidthOperator ϑ (width (2+m)))
      let D := radialEnergyProductCommute μ ϑ (T.widthValid (2+m)) hB hcut
        measurable_fst (measurable_const (a := s)) (fun _ => hs) a
      let V := occupationFockRestLp c ϑ x.F m i
      have hT (z : x.H.E) : V (T.op z) = R (V z) :=
        occupationFockRestLp_carrier T hscreen m i z
      have hp : RadialEnergyProductGraph ϑ Prod.fst (fun _ => s) a
          (R (V v)) ((R + D) (V w)) :=
        radialEnergyProduct_graph ϑ (T.widthValid (2+m)) hB hcut
          measurable_fst (measurable_const (a := s)) (fun _ => hs) a
          (occupationFockRestLp_energy_graph c ϑ x.F m i s a hw)
      have hpy : RadialEnergyProductGraph ϑ Prod.fst (fun _ => s) a (V (T.op v)) (V y) :=
        occupationFockRestLp_energy_graph c ϑ x.F m i s a hy
      rw [hT] at hpy
      have he : V y = (R + D) (V w) := Lp.ext (hpy.trans hp.symm)
      change ‖V u‖ ≤ C * ‖V w‖
      rw [show V u = D (V w) by
        simp [u, he, hT]]
      exact D.le_of_opNorm_le ((norm_radialEnergyProductCommute_le μ ϑ
        (T.widthValid (2+m)) hB hcut measurable_fst (measurable_const (a := s))
        (fun _ => hs) a).trans (radialEnergyCommuteSchurBound_le_star (T.widthValid (2+m)) hB a)) _
    · let S := fockCoordinates x.F
      have hwave := (fock_energy_graph_wave x.F (radialFockEnergySymbol_measurable s a) _ _).mp hy n
      have hneg := S.wave_smul n (-1 : ℂ) (T.op w)
      rw [neg_one_smul] at hneg
      have hz : x.F.wave n u =ᵐ[volume] 0 := by
        filter_upwards [hwave, T.wave_small (Nat.lt_of_not_ge hn) v,
          T.wave_small (Nat.lt_of_not_ge hn) w, S.wave_add n y (-T.op w), hneg]
          with k hwave hv hw hadd hneg
        change x.F.wave n (y - T.op w) k = 0
        dsimp [S, fockCoordinates] at hadd hneg
        rw [sub_eq_add_neg, hadd, hwave, hv, hneg, hw]
        simp
      rw [Boson.sectorInner_congr hz hz]
      have hz' : (sectorInner (0 : Sector n) 0).re = 0 := by simp [sectorInner]
      rw [hz']
      exact mul_nonneg (sq_nonneg _) (sectorInner_diag_nonneg _)
  have hu := fock_sector_diagonal_hasSum x.F u
  have hz := (fock_sector_diagonal_hasSum x.F w).mul_left (C ^ 2)
  have hsq := hu.summable.tsum_le_tsum hsector hz.summable
  rw [hu.tsum_eq, hz.tsum_eq, ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (radialEnergyCommuteSchurBound_nonneg (width := none) trivial hB a) (norm_nonneg _))).mp hsq

end QG.Scalar.Scattering
