import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlat
import QG.Scalar.Dynamics.Radiation.Profiles.BroadNearSum
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadFlatReference

/-! Unmasked physical comparison on the retained middle range of the lower clock. -/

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

private theorem broad_flat_gain {α β : ℝ} (h : α < β) :
    ∀ᶠ l : ℝ in atTop, ∀ d : ℝ, 0 ≤ d → l^α*d ≤ l^β*(d/2) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop (2:ℝ)] with l hl he
  intro d hd
  calc
    _ = l^α * 2 * (d/2) := by ring
    _ ≤ l^α * l^(β-α) * (d/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hl,show α + (β-α) = β by ring]

private theorem BroadInputs.flatNear {T : ℕ → Module.End ℂ EnergyCore} {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y) (hFlat : BroadFlat c W₀ L y)
    (hT : @BroadContacts c N cube Z.window δ a L y (fun n => r (j n)) i T)
    (hi : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ r (Z.window.d+i n))
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop,
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) (i n)
      ‖S (U (v n).1) - U (T n (v n)).1‖ ≤ L n^(-931/1000:ℝ)*R n^(3/2:ℝ)*D n := by
  obtain ⟨M,_,hM⟩ := hy.bounded
  have out := BroadInputs.taylor (c := c) (v := v) (R := R) hL hδ ha hy hT h
  have scaled := BroadInputs.scaled (c := c) (L := L) (R := R) (D := D) (v := v) hL h 93
    (by norm_num : (0:ℝ) < 1/4000)
  unfold BroadContacts at hT
  filter_upwards [h.1,hy.smooth,hy.size,hM,hT,hi,
    hL.eventually (broad_restore_shell cube Z.window hδ ha M),
    hFlat.contacts cube Z.scheduled hL hδ ha,scaled,
    h.cut completedSectors rfl hL hy.centre 13 (by norm_num),
    out.cut completedSectors rfl hL hy.centre 17 (by norm_num),
    BroadInputs.flatReference Y hδ ha hL hj hy hI hFlat.square h (by norm_num : (0:ℝ) < 2),
    hL.eventually (broad_flat_gain (by norm_num : (1/4000:ℝ) < 1/2000)),
    hL.eventually (broad_flat_gain (by norm_num : (-13:ℝ) < -12)),
    hL.eventually (broad_flat_gain (by norm_num : (-(2:ℝ)) < -931/1000))]
    with n hR hSmooth hSize hBound hRow hKeep restore contact price cut₁ cut₂ uncut grow tail cost
  obtain ⟨hs,hs',hl,hf,hTaylor⟩ := hRow
  obtain ⟨b,hb,_,_,hEb⟩ := cut₁
  obtain ⟨q,hq,_,_,hEq⟩ := cut₂
  have hl₀ := zero_lt_one.trans_le hl
  have hd := (norm_nonneg _).trans hR.2.2
  have hD : 0 ≤ 2*L n^(201/200:ℝ) := by positivity
  have ht := contact hl (i n) hs' hSmooth.1 hf
  have h₀ := (ht 0 (T n)).mpr ((ht _ _).mp hTaylor)
  have hTail : L n^(-17:ℝ)*(L n^4*D n) = L n^(-13:ℝ)*D n := by
    rw [← mul_assoc,← Real.rpow_natCast,← Real.rpow_add hl₀]
    norm_num
  rw [hTail] at hq
  have hP (z : completedHilbert.E) : ‖(1 : Op completedHilbert) z-z‖ ≤ L n^(-12:ℝ)*(D n/2) := by
    change ‖z-z‖ ≤ _
    rw [sub_self,norm_zero]
    positivity
  have hError := restore hl (R := R n) hR.1 hR.2.1 (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2))
    (i n) hs hs' 0 (y := y n) hSmooth.1 hBound hf hSize (Y := T n) h₀ (v n)
    ((price _ (le_max_left ..)).trans (grow _ hd)) hD 1 (NewtonColourMask.one c) (hP _) (hP _)
    b q hEb hEq (hb.trans (tail _ hd)) (hq.trans (tail _ hd))
  have hu : 1 < Z.window.J (i n) := lt_of_lt_of_le (by norm_num : (1:ℝ) < 3)
    (Z.window.stage (i n)).1
  rw [broad_smooth_zero c hδ ha _ _ hu,one_mul,one_mul,mul_one,mul_one] at hError
  intro U S
  refine (norm_sub_le_norm_sub_add_norm_sub _ (broadReference cube Z.window hD (i n)
    (U (v n).1)) _).trans ((add_le_add (uncut (i n) hs hs' hKeep hD) hError).trans ?_)
  have hAdd := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (Real.rpow_nonneg hl₀.le (-931/1000))
      (Real.one_le_rpow hR.1 (by norm_num : (0:ℝ) ≤ 3/2))) (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2))
  exact (add_le_add ((cost _ hd).trans hAdd) le_rfl).trans_eq (by ring)

private theorem broad_flat_near_uniform {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y) (hFlat : BroadFlat c W₀ L y)
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ p : ℕ × Module.End ℂ EnergyCore,
      (L n^(98/100:ℝ) ≤ r (Z.window.d+p.1) ∧ r (Z.window.d+p.1) ≤ L n^(102/100:ℝ) ∧
        r (j n)^(2/3:ℝ) ≤ r (Z.window.d+p.1) ∧
        ∃ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))),
          BroadTaylorRow cube Z.window p.1 δ a (r (j n)) hl hf p.2) →
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := Z.window.datedShell completedSectors (Y.U (2*L n^(201/200:ℝ))) p.1
      ‖S (U (v n).1) - U (p.2 (v n)).1‖ ≤ L n^(-931/1000:ℝ)*R n^(3/2:ℝ)*D n := by
  apply broad_uniform
  intro φ hφ p hp
  have hT : @BroadContacts c N cube Z.window δ a (L ∘ φ) (y ∘ φ)
      (fun n => r (j (φ n))) (fun n => (p n).1) (fun n => (p n).2) :=
    Eventually.of_forall fun n => ⟨(hp n).1,(hp n).2.1,(hp n).2.2.2⟩
  exact BroadInputs.flatNear Y (v := v ∘ φ) (R := R ∘ φ) (D := D ∘ φ)
    (hL.comp hφ) (hj.comp hφ) hδ ha (hy.comp hφ) (hI.comp hφ) (hFlat.comp hφ) hT
    (Eventually.of_forall fun n => (hp n).2.2.1) (h.comp hφ)

/-- Comparison on any retained near subset, keeping the meeting index for the
Taylor polynomial and taking the actual shells from the complete local colour. -/
theorem BroadInputs.flatNearSum {v : ℕ → EnergyCore}
    (hL : Tendsto L atTop atTop) (hj : Tendsto j atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hy : BroadLabels c L y) (hI : BroadIntervals c W₀ L y) (hFlat : BroadFlat c W₀ L y)
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ (hl : 1 ≤ L n) (hf : Amplitude (toAmp c (y n))) (I : Finset ℕ),
      (∀ i ∈ I, L n^(98/100:ℝ) ≤ r (Z.window.d+i) ∧ r (Z.window.d+i) ≤ L n^(102/100:ℝ) ∧
        r (j n)^(2/3:ℝ) ≤ r (Z.window.d+i)) →
      ∀ T : ℕ → Module.End ℂ EnergyCore,
        (∀ i ∈ I, BroadTaylorRow cube Z.window i δ a (r (j n)) hl hf (T i)) →
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let S := broadNewtonSum Y (2*L n^(201/200:ℝ)) 0 false I
      ‖S (U (v n).1) - U (∑ i ∈ I, (T i (v n)).1)‖ ≤
        L n^(-9305/10000:ℝ)*R n^(3/2:ℝ)*D n := by
  filter_upwards [broad_flat_near_uniform Y (v := v) (R := R) (D := D) hL hj hδ ha hy hI hFlat h,
    hL.eventually (broad_sum_price (H := completedHilbert)), h.1] with n price sum hR
  intro hl hf I hi T hT U S
  have hMax := Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (102/100:ℝ) ≤ 32)
  rw [show (32:ℝ) = ((32:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hMax
  simp only [S,broadNewtonSum,Bool.false_eq_true,ite_false,one_mul,mul_one,sum_apply,map_sum]
  refine sum Z.window.d I (fun i h => (hi i h).2.1.trans hMax) _ _
    hR.1 ((norm_nonneg _).trans hR.2.2) ?_
  intro i hii
  obtain ⟨hs,hs',hkeep⟩ := hi i hii
  exact price (i,T i) ⟨hs,hs',hkeep,hl,hf,hT i hii⟩

end QG.Scalar.Dynamics.Radiation
