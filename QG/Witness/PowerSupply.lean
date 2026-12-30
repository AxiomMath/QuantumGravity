import QG.Boson.GraphCore
import QG.Cutoffs.Mixed
import QG.Spectral.Powers
import QG.Witness.Continuum

/-! The cut power core on the chosen carrier. On the commuting labels
compare the two actual Wick limits. For general labels, successive
energy letters supply every power domain. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Witness
open ScalarModel Construction Boson

variable {c : Constants} {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar}
    {Z : Cutoffs.Values H}

theorem powerFromSteps {A : Spectrum H} (ha : A.nonnegative) {ι : Type} (f : ι → H.E)
    (next : ι → ι) (step : ∀ i, Graph A.operator (f i) (f (next i))) (i : ι) (p : ℝ) :
    f i ∈ (A.power p).domain := by
  obtain ⟨k,hk⟩ := exists_nat_ge p
  apply Spectral.powerDomainAnti ha hk
  clear hk
  induction k generalizing i with
  | zero =>
    rw [Nat.cast_zero]
    exact ((Spectral.powerZero A _ _).mpr (rfl : f i = _)).choose
  | succ k ih =>
    have hm := (A.power k).domain.add_mem (ih (next i)) (ih i)
    obtain ⟨y,hy⟩ := Spectral.graphExists.mp hm
    rw [Nat.cast_succ, add_comm _ (1 : ℝ)]
    exact ((Spectral.powerProduct ha ((Spectral.powerOne _ _ _).mpr (step i)) k y).mp hy).choose

theorem runPower (h : Cutoffs.Runs D Z) {n : ℕ} (z : Cutoffs.Sample n)
    (w : Cutoffs.Mixed n) (p : ℝ) : Z n w z ∈ (D.energy.power p).domain :=
  powerFromSteps D.positive (fun t => Z n t z) (.energy :: ·)
    (fun t => h.step n .energy t z) w p

theorem displacedPower (h : Cutoffs.Runs D Z) (f : Label) (p : ℝ) :
    D.displaced f ∈ (D.energy.power p).domain := by
  let z : Cutoffs.Sample 1 := (fun _ => (f,0,⟨0,le_rfl⟩),0)
  have he : Cutoffs.labelAt z 0 = f := by simp [z,Cutoffs.labelAt]
  have hv := runPower h z [.disp 0] p
  rw [h.disp,h.start,he] at hv
  exact hv

variable {F : Fock H c.hbar} (W : CutField c H F)

/-- The two spectral multipliers agree at every finite rank, before
passing to either of the strong limits. -/
theorem commutingVacuum (hz : W.W 0 F.o = F.o) {z : Label} (hs : commutingShift z = 0) :
    W.W z F.o = F.D (amplitude c.hbar z) F.o := by
  have he : (F.D (amplitude c.hbar 0)).symm F.o = F.o := by
    rw [LinearIsometryEquiv.symm_apply_eq, amplitude_zero_label, Fock.o,
      F.ordinary _ _ zero_amplitude zero_amplitude]
    simp [pairAmp]
  have hv := ((F.D (amplitude c.hbar 0)).symm.continuous.tendsto _).comp (W.action 0 F.o)
  rw [hz,he] at hv
  apply tendsto_nhds_unique (W.action z F.o)
  apply (((F.D (amplitude c.hbar z)).continuous.tendsto _).comp hv).congr
  intro n
  simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply, wickDifference,
    hs, commutingShift_zero_label]

private def sectorsOf (F : Fock H hbar) : Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

private theorem samePower (F : Fock H hbar) (p : ℝ) :
    ((sectorsOf F).fock hbar).energy.power p = F.energy.power p := by
  let S := sectorsOf F
  have he : Transported (S.fock hbar).energy F.energy (LinearIsometryEquiv.refl ℂ H.E) := by
    intro s hs v
    rw [(S.fock hbar).totalEnergy s hs, F.totalEnergy s hs]
    apply S.ext
    intro n
    filter_upwards [(S.fock hbar).particles _ (measurable_fst hs) n v,
      F.particles _ (measurable_fst hs) n v] with k hk ht
    exact hk.trans ht.symm
  exact Recognition.graphExt (Spectral.transportGraph he (Spectral.powerMeas p))

theorem annularCutSpan (hz : W.W 0 F.o = F.o) :
    (sectorsOf F).annularSpan c.hbar ≤
      Submodule.span ℂ (Set.range (fun z => W.W z F.o)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz',rfl⟩
  have ha := amplitude_valid c.quantum z
  have he : (sectorsOf F).expVec (amplitude c.hbar z) = F.expVec (amplitude c.hbar z) :=
    (sectorsOf F).ext fun n =>
      ((sectorsOf F).exponential ha n).trans (F.exponential _ ha n).symm
  have hv : W.W z F.o ∈ Submodule.span ℂ (Set.range (fun z => W.W z F.o)) :=
    Submodule.subset_span (Set.mem_range_self z)
  rw [commutingVacuum W hz hz'.1,Fock.o,F.ordinary _ _ ha zero_amplitude,add_zero] at hv
  dsimp only
  rw [he]
  exact (Submodule.smul_mem_iff _ (Complex.exp_ne_zero _)).mp hv

/-- Only the cut translates on the original boundary occur in this
claim. The relative unitary and both of its graph estimates come later. -/
theorem cutPowerCore {b : ElementaryBoundary c} {X : Cutoffs.Values b.H}
    (h : Cutoffs.Runs b.continuum.D X) : CutPowerCore b := by
  intro p hp
  let F := b.boundary.fock
  have hc := (sectorsOf F).energy_power_core c.quantum hp
  rw [samePower] at hc
  refine ⟨fun f => displacedPower h f p, fun v ε hε => ?_⟩
  obtain ⟨w,hw,he⟩ := hc.2 v ε hε
  exact ⟨w,annularCutSpan b.boundary.cut (b.laws.zero _) hw,
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt he)⟩

end QG.Witness
