import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedMarks
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleReadings
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleTangent

/-! `sp:II:dy:fit`, `sp:II:dy:moving` and `sp:II:qu:calibration`. The regular comparison at
an exit is reused for the terminal reading. The shear, both changes of coordinates, and the
inverse tangent test are derived here. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (TangentBound tangentComp tangentInv xNorm_eq_of_ae)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {f : Factors x}
    {A : Shear c} {B : WhiteBasis} {w : Field x} {e : Canonical.Background x}
    {T : History → Tangent} {U : Set History}

def RegularCut (f : Factors x) (A : Shear c) (S : Sectors x.H)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (y p : ℕ → Amp) (R : ℕ → Tangent) : Prop :=
  CutExpansion S c.hbar L (fun n => regularChange f A S (hl n) (y n) (p n)) R ∧
    ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (R n)

/-- Both final readings use the particle centre of the last
regular comparison, including a mark strictly inside a wait. -/
def OrbitReading (f : Factors x) (S : Sectors x.H) (L : ℕ → ℝ) (p z : ℕ → Amp)
    (energy : ℕ → ℝ) : Prop :=
  ∃ (r grad : ℕ → Amp) (a : ℕ → ℝ),
    FittedCentre c L p ∧ FittedCentre c L r ∧ CalibrationApprox f S L p r ∧
    (∀ᶠ n in atTop, X 2 (grad n)) ∧ subpower atTop L (fun n => xNorm 2 (grad n)) 0 ∧
    (∃ k, ∀ᶠ n in atTop, BroadTimeBand f S (L n) 1 (p n) (grad n) (a n) k) ∧
    Tendsto (fun n => a n - energy n) atTop (𝓝 0) ∧
    Tendsto (fun n => normAmp (r n - z n)) atTop (𝓝 0)

def RegularTrack (e : Canonical.Background x) (T : History → Tangent) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) (N : ℕ) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    (h : ℕ → History)
    (reading : (ℕ → Amp) → Prop := fun p =>
      OrbitReading f S L p (fun n => Canonical.follow e (h n))
        (fun n => e.E (Canonical.follow e (h n)))) : Prop :=
  ∃ (y p q : ℕ → ℕ → Amp) (R V W : ℕ → ℕ → Tangent),
    (∀ n, y 0 n = 0) ∧
    (∀ i ≤ N, FittedCentre c L (y i) ∧
      Tendsto (fun n => xNorm 6 (y i n - Canonical.follow e ((h n).take i))) atTop (𝓝 0) ∧
      RegularCut f A S hl (y i) (p i) (V i)) ∧
    (∀ i < N,
      let a := fun n => y i n + energyData c ((h n)[i]?.getD (0,0)).1
      RegularCut f A S hl a (q i) (R i) ∧
      CutExpansion S c.hbar L
        (fun n => particleFlight f S (L n) (waitTime (h n) i) (q i n) (p (i+1) n)) (W i) ∧
      (∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W i n)) ∧
      ParticleDirections c T h i (particleTangent A hl a (R i)) (W i)
        (particleTangent A hl (y (i+1)) (V (i+1)))) ∧
    reading (p N)

/-- The regular displaced map, the particle clock and the calibration
on a good family. The raw time band concerns only the final particle
point. All signed wait comparisons use the same sequence of centres. -/
def RegularOrbits (e : Canonical.Background x) (T : History → Tangent) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) (U : Set History) : Prop :=
  ∀ N, (∀ d ∈ U, d.length = N) →
  ∀ (L : ℕ → ℝ) (d h : ℕ → History), Tendsto L atTop atTop →
    ∀ hl : ∀ n, 0 < L n, (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) →
    RegularTrack e T f A S N hl h

/-- At zero only the two limiting centres and the fitted particle
column are needed. At positive energy the reading is calibrated. -/
def TerminalOrbit (e : Canonical.Background x) (f : Factors x) (S : Sectors x.H)
    (L : ℕ → ℝ) (h : ℕ → History) (p : ℕ → Amp) : Prop :=
  let z := fun n => Canonical.follow e (h n)
  OrbitReading f S L p z (fun n => e.E (z n)) ∨
    (FittedCentre c L p ∧ Tendsto (fun n => normAmp (p n)) atTop (𝓝 0) ∧
      Tendsto (fun n => normAmp (z n)) atTop (𝓝 0))

/-- The finite set of incoming energies may be split after a
subsequence has been chosen for the moving experiment. -/
def ExtractedOrbits (e : Canonical.Background x) (T : History → Tangent) (f : Factors x)
    (A : Shear c) (S : Sectors x.H) (U : Set History) : Prop :=
  ∀ N, (∀ d ∈ U, d.length = N) →
  ∀ (L : ℕ → ℝ) (d h : ℕ → History), Tendsto L atTop atTop →
    ∀ hl : ∀ n, 0 < L n, (∀ n, d n ∈ U) → (∀ n, Mark (d n) (h n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      RegularTrack e T f A S N (L := L ∘ φ) (fun n => hl (φ n)) (h ∘ φ)
        (TerminalOrbit e f S (L ∘ φ) (h ∘ φ))

theorem RegularOrbits.extract (h : RegularOrbits e T f A S U) :
    ExtractedOrbits e T f A S U := by
  intro N hN L d k hL hl hd hm
  obtain ⟨y,p,q,R,V,W,hZero,hy,hStep,hRead⟩ := h N hN L d k hL hl hd hm
  exact ⟨id,strictMono_id,y,p,q,R,V,W,hZero,hy,hStep,Or.inl hRead⟩

/-- The physical cut tests for the trajectory comparison from the regular and clock
problems. No inverse expansion or independent spatial reading is required. -/
private theorem RegularTrack.toFitted {N : ℕ} {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d k : ℕ → History}
    {input output : (ℕ → Amp) → Prop}
    (h : RegularTrack e T f A S N hl k input)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (hf : Assigned x f)
    (hU : Canonical.GoodFamily e U)
    (hL : Tendsto L atTop atTop) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (k n)) :
    (∀ {y p R}, FittedCentre c L y → RegularCut f A S hl y p R → input p → output y) →
    FittedTrack w e T f S N L k output := by
  intro read
  obtain ⟨y,p,q,R,V,W,hZero,hy,hStep,hRead⟩ := h
  let z (i n : ℕ) := y i n + energyData c ((k n)[i]?.getD (0,0)).1
  let start (i : ℕ) := particleTangent A hl (z i) (R i)
  let finish (i : ℕ) := particleTangent A hl (y (i+1)) (V (i+1))
  let P (i n : ℕ) := tangentComp (tangentComp (start i n) (W i n)) (tangentInv (finish i n))
  have hz (i : ℕ) (hi : i < N) : FittedCentre c L (z i) :=
    (hy i hi.le).1.kick hU hL hd hm i
  refine ⟨y,P,hZero,fun i hi => ⟨(hy i hi).1,(hy i hi).2.1⟩,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hR,_,hW,hDir⟩ := hStep i hi
    obtain ⟨hb,hEnd,hV⟩ := hy (i+1) hi
    choose j hj he using fun n => marked_restart e (regular_of_goodFamily e hU (hd n)) (hm n) i
    have hStart : Tendsto (fun n => xNorm 6 (z i n - Canonical.follow e (j n))) atTop (𝓝 0) := by
      apply (hy i hi.le).2.1.congr
      intro n
      dsimp only [z]
      rw [xNorm_eq_of_ae 6 (Filter.EventuallyEq.rfl.sub (he n)), Canonical.restart,
        add_sub_add_right_eq_sub]
    exact hDir.pull (particle_tangent_bound A hl hU hd hj (hz i hi) hStart hR.2) hW
      (particle_tangent_bound A hl hU hd (fun n => marked_take (hm n) (i+1)) hb hEnd hV.2)
  · exact read (hy N le_rfl).1 (hy N le_rfl).2.2 hRead
  · intro i hi
    obtain ⟨hR,hW,_⟩ := hStep i hi
    obtain ⟨hb,_,hV⟩ := hy (i+1) hi
    exact particle_changes_wait hL
      (particle_change_expansion w hf hx hF hL hl (hz i hi) hR.1) hW
      (particle_change_expansion w hf hx hF hL hl hb hV.1)

theorem OrbitReading.frame {L : ℕ → ℝ} {hl : ∀ n, 0 < L n}
    {y p z : ℕ → Amp} {R : ℕ → Tangent} {a : ℕ → ℝ} (h : OrbitReading f S L p z a)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) (hReg : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.regular)
    (hP : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.particle) (hL : Tendsto L atTop atTop)
    (hy : FittedCentre c L y) (cut : RegularCut f A S hl y p R) :
    FrameReadings w f S L y z a := by
  obtain ⟨r,grad,b,hp,hr,hCal,hGrad,hSize,hBand,ha,hClose⟩ := h
  exact particle_readings hx hF hf hReg hP hL hl hy hp hr cut.1 hCal hGrad hSize hBand ha hClose

theorem RegularTrack.marks {N : ℕ} {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d k : ℕ → History}
    (h : RegularTrack e T f A S N hl k)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) (hReg : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.regular)
    (hP : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.particle)
    (hU : Canonical.GoodFamily e U)
    (hL : Tendsto L atTop atTop) (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (k n)) :
    FittedTrack w e T f S N L k :=
  h.toFitted hx hF hf hU hL hd hm fun hy cut read => read.frame hx hF hf hReg hP hL hy cut

theorem TerminalOrbit.frame {L : ℕ → ℝ} {hl : ∀ n, 0 < L n}
    {k : ℕ → History} {y p : ℕ → Amp} {R : ℕ → Tangent} (h : TerminalOrbit e f S L k p)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) (hReg : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.regular)
    (hP : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.particle)
    (hParticle : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle Set.univ 1 1)
    (hMap : QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap Set.univ 1 1)
    (hL : Tendsto L atTop atTop)
    (hy : FittedCentre c L y) (cut : RegularCut f A S hl y p R) :
    TerminalFrame w e f S L k y := by
  rcases h with h | ⟨hp,hZero,hz⟩
  · exact Or.inl (h.frame hx hF hf hReg hP hL hy cut)
  refine Or.inr ⟨hz,hMap,fun v hv hu => ?_⟩
  have hColumn := particle_change_joint hx hF hf hReg hL hy hp
    (particle_change_expansion w hf hx hF hL hl hy cut.1) hv
  exact vanishing_particle_graph hF hf hParticle hL hl hp hZero
    (fun n => ((unplacedFrame w f (L n) (y n)).norm_map (v n)).trans (hu n)) hColumn

theorem RegularOrbits.marks (h : RegularOrbits e T f A S U)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) (hReg : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.regular)
    (hP : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.particle)
    (hU : Canonical.GoodFamily e U) : FittedMarks w e T f S U := by
  intro N hN L d k hL hl hd hm
  exact (h N hN L d k hL hl hd hm).marks hx hF hf hReg hP hU hL hd hm

theorem ExtractedOrbits.marks (h : ExtractedOrbits e T f A S U)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) (hReg : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.regular)
    (hP : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.particle)
    (hParticle : QG.Scalar.Integration.PowerOrderOn x.F.energy f.particle Set.univ 1 1)
    (hMap : QG.Scalar.Integration.PowerOrderOn x.F.energy x.energyMap Set.univ 1 1)
    (hU : Canonical.GoodFamily e U) : ExtractedMarks w e T f S U := by
  intro N hN L d k hL hl hd hm
  obtain ⟨φ,hφ,hTrack⟩ := h N hN L d k hL hl hd hm
  have hL' := hL.comp hφ.tendsto_atTop
  refine ⟨φ,hφ,hTrack.toFitted hx hF hf hU (d := d ∘ φ) hL'
    (fun n => hd (φ n)) (fun n => hm (φ n)) ?_⟩
  intro y p R hy cut read
  exact read.frame hx hF hf hReg hP hParticle hMap hL' hy cut

end QG.Scalar.Dynamics.Einstein
