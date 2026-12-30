import QG.Scalar.Scattering.Radial.SoftRadialInterior
import QG.Scalar.Scattering.Radial.SoftAngularEntry
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandWindows

/-! In the moving chart the two hard legs and the observed leg
undergo the very same radial step. The two scalings cancel separately. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private softLeg softLeg_pos softDilation softDilation_apply
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
open private restShape_perm from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

variable {w a : ℝ} {n : ℕ}

def softRadialPair (s : ℝ) (x : Shell 2) : Shell 2 :=
  fun i => softRadialStep (total x) s (x i)

def softRadialImage (a s : ℝ) (k : Shell 3) : Shell 3 :=
  fun i => softRadialStep (total (softRecoilShell a k)) s (k i)

theorem SoftRadialReach.permute {p q : Shell n} (h : SoftRadialReach w p q)
    (σ : Equiv.Perm (Fin n)) : SoftRadialReach w (p ∘ σ) (q ∘ σ) := by
  obtain ⟨hp,hq,hP,hr,hw⟩ := h
  simp only [SoftRadialReach,massShell_perm,total_perm,restShape_perm,hr]
  exact ⟨hp,hq,hP,trivial,hw⟩

theorem SoftRadialReach.refl {p : Shell n} (h : massShell p) (hw : 0 ≤ w) :
    SoftRadialReach w p p := by
  exact ⟨h,h,rfl,rfl,by simpa [div_self h.2.ne'] using hw⟩

theorem SoftRadialReach.pair {p x : Shell 2} (ha : 0 < a) (h : SoftRadialReach w p (a • x)) :
    ∃ s, |s| ≤ w ∧ p = a • softRadialPair s x := by
  have hX := future_total_of_massShell ((massShell_dilate a ha x).mp h.2.1)
  obtain ⟨s,hs,he⟩ := h.step
  refine ⟨s,hs,funext fun i => ?_⟩
  rw [he,total_smul a ha.le,Pi.smul_apply,softRadialStep_smul hX ha ha]
  rfl

theorem SoftRadialReach.triple {q k : Shell 3} (ha : 0 < a)
    (h : SoftRadialReach w q ![a • k 0,a • k 1,a^6 • k 2]) :
    ∃ s, |s| ≤ w ∧ let z := softRadialImage a s k
      q = ![a • z 0,a • z 1,a^6 • z 2] := by
  obtain ⟨s,hs,he⟩ := h.step
  rw [← softRecoilShell_scale] at h
  have hX := future_total_of_massShell ((massShell_dilate a ha _).mp h.2.1)
  have hP : total ![a • k 0,a • k 1,a^6 • k 2] = a • total (softRecoilShell a k) := by
    rw [← softRecoilShell_scale,total_smul a ha.le]
  refine ⟨s,hs,?_⟩
  dsimp only
  rw [← softDilation_apply ha]
  funext i
  rw [he,hP,← softDilation_apply ha k]
  exact softRadialStep_smul hX ha (softLeg_pos ha i) s (k i)

theorem continuousAt_softRadialPair {x : Shell 2} (hx : total x ∈ futureCone) (s : ℝ) :
    ContinuousAt (fun z : ℝ × Shell 2 => softRadialPair z.1 z.2) (s,x) := by
  apply continuousAt_pi.mpr
  intro i
  have ht : Continuous (fun z : ℝ × Shell 2 => (total z.2,z.1,z.2 i)) := by
    unfold total nullVec
    fun_prop
  change ContinuousAt (fun z : ℝ × Shell 2 => softRadialStep (total z.2) z.1 (z.2 i)) (s,x)
  have h := (continuousAt_softRadialStep hx s (x i)).tendsto.comp
    (ht.tendsto (s,x))
  exact h

theorem continuousAt_softRadialImage {k : Shell 3} (hk : total (firstTwo k) ∈ futureCone)
    (a s : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ × Shell 3 => softRadialImage z.1 z.2.1 z.2.2) (a,s,k) := by
  have ht : Continuous (fun z : ℝ × ℝ × Shell 3 => total (softRecoilShell z.1 z.2.2)) := by
    simp_rw [softRecoilShell,total_shell_snoc]
    unfold firstTwo total nullVec
    fun_prop
  apply continuousAt_pi.mpr
  intro i
  have hargs := ht.prodMk (continuous_snd.fst.prodMk ((continuous_apply i).comp continuous_snd.snd))
  change ContinuousAt (fun z : ℝ × ℝ × Shell 3 =>
    softRadialStep (total (softRecoilShell z.1 z.2.2)) z.2.1 (z.2.2 i)) (a,s,k)
  have h := (continuousAt_softRadialStep (softRecoilShell_future hk a) s (k i)).tendsto.comp
    (hargs.tendsto (a,s,k))
  exact h

theorem softRadialPair_zero {x : Shell 2} (hx : total x ∈ futureCone) : softRadialPair 0 x = x :=
  funext fun i => softRadialStep_zero hx (x i)

theorem softRadialImage_zero {k : Shell 3} (hk : total (firstTwo k) ∈ futureCone) (a : ℝ) :
    softRadialImage a 0 k = k :=
  funext fun i => softRadialStep_zero (softRecoilShell_future hk a) (k i)

theorem firstTwo_softRadialImage_zero (k : Shell 3) (s : ℝ) :
    firstTwo (softRadialImage 0 s k) = softRadialPair s (firstTwo k) := by
  have h : total (softRecoilShell 0 k) = total (firstTwo k) := by
    simp only [softRecoilShell,total_shell_snoc,zero_pow (by decide : 5 ≠ 0),zero_smul,
      show nullVec 0 = 0 by simp [nullVec],add_zero]
  unfold softRadialImage
  rw [h]
  funext i
  fin_cases i <;> rfl

end QG.Scalar.Scattering
