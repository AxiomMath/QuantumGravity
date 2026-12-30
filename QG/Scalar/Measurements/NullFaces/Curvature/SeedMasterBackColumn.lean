import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularFamily
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTiltedOrbit
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackPolar
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReduced

/-! Recover the physical polar column from the normalized annular solutions,
including the exceptional dipole on a curved diamond. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleD from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarM seedHighPolarB seedHighPolarX
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
open private polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarB₁_eq from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarGaugeJets
open private seedHighPolarK from QG.Scalar.Measurements.NullFaces.Flux.SeedHighPolarReducedGauge
open private seedMasterReduced_pair_mixed seedMasterReduced_pair_principal
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterReduced
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b s : ℝ} {χ : Test} {θ : Param} {positive : Bool}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z}
  {O : Set QuotientPoint} {Y : ModeIndex → QuotientPoint → ℝ}

/-- The tensor and scalar entries in the units of the gauge momenta. -/
def seedMasterBackColumn (c : Constants) (j : ModeIndex)
    (Y : ModeIndex → QuotientPoint → ℝ) (p : QuotientPoint) : Duo :=
  Real.sqrt c.hbar • ![if 2 ≤ j.degree then Y (seedMasterMate j) p else 0,Y j p]

private def columnEquation (P : SeedDiamondRawInputs e z τ b) (a : ℝ)
    (W : QuotientPoint → Duo) (p : QuotientPoint) : Prop :=
  (2:ℝ) • (radialSliceDeriv (angularSliceDeriv W) p +
    seedMasterPolarConnection P a p *ᵥ radialSliceDeriv W p) =
    radialSliceDeriv (fun q => monopoleD P q • radialSliceDeriv W q) p +
      seedMasterPolarPotential P a p *ᵥ W p

private theorem columnEquation.scale {a : ℝ} {W : QuotientPoint → Duo}
    {p : QuotientPoint} (h : columnEquation P a W p) (k : ℝ) :
    columnEquation P a (fun q => k • W q) p := by
  have hR (f : QuotientPoint → Duo) (q : QuotientPoint) :
      radialSliceDeriv (fun t => k • f t) q = k • radialSliceDeriv f q :=
    deriv_fun_const_smul_field k (fun r => f (q.1,r))
  have hU : angularSliceDeriv (fun q => k • W q) = fun q => k • angularSliceDeriv W q := by
    funext q
    exact deriv_fun_const_smul_field k (fun u => W (u,q.2))
  have hFlux : (fun q => monopoleD P q • radialSliceDeriv (fun t => k • W t) q) =
      fun q => k • (monopoleD P q • radialSliceDeriv W q) := by
    funext q
    rw [hR,smul_comm]
  unfold columnEquation at *
  rw [hFlux,hU,hR,hR,hR,mulVec_smul,mulVec_smul,← smul_add,smul_comm,h,smul_add]

private theorem columnEquation.dipole {p : QuotientPoint}
    (hp : p ∈ (P.realize hχ hz).patch) (hM : IsUnit (seedHighPolarM P 2 p).det)
    {f : QuotientPoint → ℝ} (hf : ContDiffAt ℝ 2 f p)
    (h : 2*radialSliceDeriv (angularSliceDeriv f) p =
      radialSliceDeriv (fun q => monopoleD P q*radialSliceDeriv f q) p +
        seedMasterPolarPotential P 2 p 1 1 * f p) :
    columnEquation P 2 (fun q => ![0,f q]) p := by
  have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  obtain ⟨hO,hA⟩ := P.seedMaster_dipoleConnection hp' hM
  have hZ : seedMasterPolarPotential P 2 p 0 1 = 0 := by
    unfold seedMasterPolarPotential
    rw [hO,transpose_one,one_mul,seedHighPolarB₁_eq P 2 hp']
    have h₀ : (![0,0] : Duo) = 0 := by
      funext i
      fin_cases i <;> rfl
    simp [seedHighPolarK,seedHighPolarX,polarA,h₀]
  have hd := ((seedMasterMixedOdd P hχ hz 2).1.contDiffAt
    ((P.realize hχ hz).chart.1.mem_nhds hp)).differentiableAt (by simp)
  have h₀ : ContDiffAt ℝ 2 (fun _ : QuotientPoint => (0:ℝ)) p := contDiffAt_const
  unfold columnEquation
  rw [hA,zero_mulVec,add_zero,seedMasterReduced_pair_mixed h₀ hf,
    seedMasterReduced_pair_principal hd h₀ hf]
  funext i
  fin_cases i
  · simp [hZ,angularSliceDeriv,radialSliceDeriv]
  · simpa [mulVec,dotProduct,Fin.sum_univ_two] using h

private theorem backColumn_wave (A : SeedMasterAnnularChart P hχ hz positive s O)
    (M : SeedMasterAnnularModes P positive s O Y)
    {j : ModeIndex} (hj : j.type = .scalar) (hl : 0 < j.degree)
    (hv : positive = false → 2 ≤ j.degree) :
    2 ≤ angular j ∧ (∀ p ∈ O, IsUnit (seedHighPolarM P (angular j) p).det) ∧
      ∀ r ∈ Ioo 0 P.rim, ∀ᶠ p in 𝓝 (s*(P.rim-r),r),
        columnEquation P (angular j) (seedMasterBackColumn c j Y) p := by
  by_cases hh : 2 ≤ j.degree
  · have ha : 2 < angular j := lt_of_lt_of_le (by norm_num) (seedMasterEven_angular_ge hh)
    refine ⟨ha.le,fun _ hp => isUnit_iff_ne_zero.mpr
      (P.seedMaster_det_pos hχ hz ha (A.patch hp)).ne',?_⟩
    intro r hr
    let W (q : QuotientPoint) : Duo := fun i => Y (seedMasterHighPair hh j.component i) q
    have hW : seedMasterBackColumn c j Y = fun q => Real.sqrt c.hbar • W q := by
      have h₁ : seedMasterHighPair hh j.component 1 = j := by
        cases j with
        | mk type l m h => cases type <;> first | rfl | cases hj
      funext q
      unfold seedMasterBackColumn
      rw [ite_eq_left hh,seedMasterMate_scalar_high hj hh]
      congr 1
      funext i
      fin_cases i
      · rfl
      · exact congrArg (fun k => Y k q) h₁.symm
    rw [hW]
    exact (M.pair hh j.component r hr).mono fun p hp =>
      columnEquation.scale (W := W) (P := P) (p := p) (a := angular j) hp _
  have hd : j.degree = 1 := by omega
  have ha : angular j = 2 := by norm_num [angular,hd]
  have hPos : positive = true := by
    cases positive
    · exact (hh (hv rfl)).elim
    · rfl
  obtain ⟨L,hL⟩ := A.curved hPos
  rw [ha]
  refine ⟨le_rfl,fun _ hp => L.det_unit (hL hp),?_⟩
  intro r hr
  have hW : seedMasterBackColumn c j Y =
      fun q => Real.sqrt c.hbar • ![0,Y j q] := by
    funext q
    rw [seedMasterBackColumn,ite_eq_right hh]
  rw [hW]
  filter_upwards [A.isOpen.mem_nhds (A.graph r hr).1, M.single j (.inr (by omega)) r hr]
    with p hp hw
  apply columnEquation.scale (W := fun q => ![0,Y j q])
  apply columnEquation.dipole (A.patch hp) (L.det_unit (hL hp))
    ((M.regular j).1.contDiffAt.of_le (by simp))
  simpa [seedMasterSinglePotential,hj,hPos,hd] using hw

/-- A single pair of unnormalized physical fields serves the two members
of each high even harmonic. At degree one its first component vanishes. -/
theorem seedMaster_backColumn (A : SeedMasterAnnularChart P hχ hz positive s O)
    (M : SeedMasterAnnularModes P positive s O Y)
    {j : ModeIndex} (hj : j.type = .scalar) (hl : 0 < j.degree)
    (hv : positive = false → 2 ≤ j.degree) :
    let a := angular j
    let T := seedMasterBackColumn c j Y
    let H := seedMasterTiltedOrbitShape P a s P.rim T
    let n := seedMasterTiltedOrbitMomentum P a s P.rim T
    let R₀ := seedMasterTiltedOrbitRead P a s P.rim T
    2 ≤ a ∧ (∀ p ∈ O, IsUnit (seedHighPolarM P a p).det) ∧
    (a = 2 → ∀ p, H p 0 = 0) ∧
    ∀ r ∈ Ioo 0 P.rim, ∃ V : Set QuotientPoint,
      IsOpen V ∧ (s*(P.rim-r),r) ∈ V ∧ V ⊆ O ∧
      ContDiffOn ℝ ∞ H V ∧ ContDiffOn ℝ ∞ n V ∧ ContDiffOn ℝ ∞ R₀ V ∧
      (∀ p ∈ V, seedMasterPolarAt P a H n R₀ p ∧ seedMasterReducedAt P a H n R₀ p ∧
        seedMasterTransform P a H n p = T p) ∧
      (Y j =ᶠ[𝓝 (s*(P.rim-r),r)] 0 → Y (seedMasterMate j) =ᶠ[𝓝 (s*(P.rim-r),r)] 0 →
        H =ᶠ[𝓝 (s*(P.rim-r),r)] 0 ∧ n =ᶠ[𝓝 (s*(P.rim-r),r)] 0 ∧
        R₀ =ᶠ[𝓝 (s*(P.rim-r),r)] 0) := by
  intro a T H n R₀
  obtain ⟨ha,hDet,hWave⟩ := backColumn_wave A M hj hl hv
  have hT : ContDiff ℝ ∞ T := by
    let F (p : QuotientPoint) : Duo := ![if 2 ≤ j.degree then Y (seedMasterMate j) p else 0,Y j p]
    refine ContDiff.const_smul (f := F) (Real.sqrt c.hbar) ?_
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun q => if 2 ≤ j.degree then Y (seedMasterMate j) q else 0)
      by_cases h : 2 ≤ j.degree
      · simp only [h,ite_true]
        exact (M.regular _).1
      · simp only [h,ite_false]
        exact contDiff_const
    · exact (M.regular j).1
  refine ⟨ha,hDet,?_,?_⟩
  · intro h₂ p
    have hh : ¬ 2 ≤ j.degree := fun hd =>
      (show (6:ℝ) ≤ 2 from (seedMasterEven_angular_ge hd).trans_eq h₂).not_gt (by norm_num)
    dsimp only [H,seedMasterTiltedOrbitShape,T,seedMasterBackColumn]
    rw [Pi.add_apply,Pi.smul_apply,ite_eq_right hh]
    simp [seedHighPolarB,polarColumns,seedHighPolarX,h₂,polarA,mulVec,dotProduct,Fin.sum_univ_two]
  intro r hr
  let p₀ : QuotientPoint := (s*(P.rim-r),r)
  obtain ⟨W,hW,h₀,hWO,_,hH,hn,hR,_,hRead,hPolar⟩ :=
    seedMasterTiltedOrbit_local P hχ hz a A.isOpen A.patch hDet A.slope (A.graph r hr).1 hT
  obtain ⟨V,hVW,hV,hV₀⟩ := mem_nhds_iff.mp
    (show {p | p ∈ W ∧ columnEquation P a T p} ∈ 𝓝 p₀ from
      (show ∀ᶠ p in 𝓝 p₀, p ∈ W from hW.mem_nhds h₀).and (hWave r hr))
  have hSub : V ⊆ W := fun _ hp => (hVW hp).1
  have hRows (p : QuotientPoint) (hp : p ∈ V) : seedMasterPolarAt P a H n R₀ p :=
    hPolar p (hSub hp) (hVW hp).2
  have hRed := P.seedMaster_backPolar hχ hz ha hV (hSub.trans (hWO.trans A.patch))
    (fun _ hp => hDet _ (hWO (hSub hp))) H n R₀ (hH.mono hSub) (hn.mono hSub) (hR.mono hSub) hRows
  refine ⟨V,hV,hV₀,hSub.trans hWO,hH.mono hSub,hn.mono hSub,hR.mono hSub,
    fun p hp => ⟨hRows p hp,(hRed p hp).1,(hRead p (hSub hp)).2⟩,?_⟩
  intro h₁ h₂
  apply seedMasterTiltedOrbit_zeroGerm P a A.slope
  filter_upwards [h₁,h₂] with q hq₁ hq₂
  funext i
  fin_cases i <;> simp [T,seedMasterBackColumn,show Y j q = 0 from hq₁,
    show Y (seedMasterMate j) q = 0 from hq₂]

end QG.Scalar.Measurements.Stations
