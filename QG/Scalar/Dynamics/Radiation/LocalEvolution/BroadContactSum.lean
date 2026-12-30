import QG.Scalar.Dynamics.Radiation.Profiles.BroadFarSum
import QG.Scalar.Dynamics.Radiation.Profiles.BroadCubicPrice
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadLimitPair

/-! The finite comparison polynomial from the two retained ranges. The
inclusive lower edge of the physical colour is used on both. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    (Y : NewtonRows Z visible Ec δ a)

variable {L R D : ℕ → ℝ} {y : ℕ → Amp} {j i : ℕ → ℕ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy


/-- The ordered Taylor contacts and the low-frequency insertions, prior
to multiplying by a signed time or by an outer partition weight. -/
def BroadContactSum (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) {l : ℝ} (hl : 1 ≤ l)
    {f : Amp} (hf : Amplitude f) (P : Module.End ℂ EnergyCore) : Prop :=
  ∃ I : Finset ℕ, (∀ i, i ∈ I ↔ newtonRawKeep w.d b j i ∧ r (w.d+i) ≤ l^32) ∧
    let K := I.filter fun i => r (w.d+i) < l^(102/100:ℝ)
    let M := K.filter fun i => l^(98/100:ℝ) ≤ r (w.d+i)
    let N' := I.filter fun i => l^(102/100:ℝ) ≤ r (w.d+i)
    ∃ T Q : ℕ → Module.End ℂ EnergyCore,
      (∀ i ∈ M, BroadTaylorRow C w i δ a (r j) hl hf (T i)) ∧
      (∀ i ∈ N', BroadLowRow C w i hl hf (Q i)) ∧
      P = (∑ i ∈ M, T i) + ∑ i ∈ N', Q i

theorem broad_contact_sum (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) {l : ℝ} (hl : 1 ≤ l)
    {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) :
    ∃ P, BroadContactSum C w δ a j b hl hf P := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hr.eventually_gt_atTop (l^32))
  let I := (Finset.range m).filter fun i => newtonRawKeep w.d b j i ∧ r (w.d+i) ≤ l^32
  have hI (i : ℕ) : i ∈ I ↔ newtonRawKeep w.d b j i ∧ r (w.d+i) ≤ l^32 := by
    rw [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun hi => ⟨lt_of_not_ge fun h => hi.2.not_gt (hm (w.d+i) (by omega)),hi⟩⟩
  choose T hT using fun i => broad_taylor_row C w i δ a (r j) hl hy hf
  choose Q hQ using fun i => broad_low_row C w i hl hy hf
  exact ⟨_,I,hI,T,Q,fun i _ => hT i,fun i _ => hQ i,rfl⟩

private theorem broad_newton_split (l E : ℝ) (j : ℕ) (I : Finset ℕ) (t : Bool) :
    let K := I.filter fun i => r (Z.window.d+i) < l^(102/100:ℝ)
    let J := K.filter fun i => r (Z.window.d+i) < l^(98/100:ℝ)
    let M := K.filter fun i => l^(98/100:ℝ) ≤ r (Z.window.d+i)
    let N' := I.filter fun i => l^(102/100:ℝ) ≤ r (Z.window.d+i)
    let A := broadNewtonSum Y E j t
    A I = A K + A N' ∧ A K = A J + A M := by
  let S (i : ℕ) := Z.window.datedShell completedSectors (Y.U E) i
  let B (i : ℕ) : Op completedHilbert := if t then Y.mask j i else 1
  exact broad_cut_sum (fun i => B i*S i*B i) (fun i => r (Z.window.d+i))
    (l^(98/100:ℝ)) (l^(102/100:ℝ)) I

theorem BroadInputs.contact {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y)
    (hw : ∀ᶠ n in atTop, BroadInfrared (L n) (toAmp c (y n)))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (b : Bool) (I : Finset ℕ),
      (∀ i, i ∈ I ↔ newtonRawKeep Z.window.d b (j n) i ∧ r (Z.window.d+i) ≤ L n^32) →
      ∀ P, BroadContactSum cube Z.window δ a (j n) b hl hf P →
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := completedSectors.scaling (L n)
      let A := fun t => broadNewtonSum Y (2*L n^(201/200:ℝ)) (j n) t I
      ‖(A true (U (v n).1)-U (S.symm (A false (S (v n).1))))-U (P (v n)).1‖ ≤
        2*(L n^(-96/100:ℝ)*R n^(3/2:ℝ)*D n)+2*(L n^(-9305/10000:ℝ)*R n^(3/2:ℝ)*D n) := by
  filter_upwards [BroadInputs.incident Y hL h, BroadInputs.missed Y hL hy.centre h,
    BroadInputs.nearSum Y (v := v) hL hj hδ ha hy hI h,
    BroadInputs.farSum Y (v := v) hL hδ ha hy hI hw h] with n inc miss near far
  intro hl hf b I hKeep P hp U S A
  obtain ⟨I',hI',hP⟩ := hp
  have he : I' = I := Finset.ext fun i => (hI' i).trans (hKeep i).symm
  subst I'
  obtain ⟨T,Q,hT,hQ,rfl⟩ := hP
  let K := I.filter fun i => r (Z.window.d+i) < L n^(102/100:ℝ)
  let J := K.filter fun i => r (Z.window.d+i) < L n^(98/100:ℝ)
  let M := K.filter fun i => L n^(98/100:ℝ) ≤ r (Z.window.d+i)
  let N' := I.filter fun i => L n^(102/100:ℝ) ≤ r (Z.window.d+i)
  let E := 2*L n^(201/200:ℝ)
  have hE : 0 ≤ E := by unfold E; positivity
  have hK (i) (hi : i ∈ K) := (Finset.mem_filter.mp hi).2.le
  have hJ (i) (hi : i ∈ J) := (Finset.mem_filter.mp hi).2.le
  have hM (i) (hi : i ∈ M) :
      L n^(98/100:ℝ) ≤ r (Z.window.d+i) ∧ r (Z.window.d+i) ≤ L n^(102/100:ℝ) ∧
        r (j n)^(2/3:ℝ) ≤ r (Z.window.d+i) := by
    obtain ⟨h,hs⟩ := Finset.mem_filter.mp hi
    exact ⟨hs,hK i h,((hKeep i).mp (Finset.mem_filter.mp h).1).1.2⟩
  have hN (i) (hi : i ∈ N') : L n^(102/100:ℝ) ≤ r (Z.window.d+i) ∧ r (Z.window.d+i) ≤ L n^32 :=
    ⟨(Finset.mem_filter.mp hi).2,((hKeep i).mp (Finset.mem_filter.mp hi).1).2⟩
  have ha := near hl hf M hM T hT
  have hb := far hl hf (j n) N' hN Q hQ
  let F := broadNewtonSum Y E (j n)
  have hTrue : A true = F true J + F true M + F true N' := by
    obtain ⟨h₁,h₂⟩ := broad_newton_split Y (L n) E (j n) I true
    rw [h₂] at h₁
    exact h₁
  have hFalse : A false = F false K + F false N' :=
    (broad_newton_split Y (L n) E (j n) I false).1
  simp only [LinearMap.add_apply,LinearMap.sum_apply,Submodule.coe_add,Submodule.coe_sum]
  refine broad_three_part S U _ _ _ _ _ _ _ _ (miss hE (j n) true J hJ)
    (inc hE (j n) false K hK) ha hb ?_
  rw [hTrue,hFalse]
  simp only [add_apply]
  rfl

end QG.Scalar.Dynamics.Radiation
