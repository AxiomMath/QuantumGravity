import QG.Scalar.Dynamics.Einstein.Transport.OrbitFaces
import QG.Scalar.Dynamics.Einstein.Transport.OrbitExactExit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitExactEnergy
import QG.Scalar.Dynamics.Einstein.Transport.OrbitPositiveDirections
import QG.Scalar.Dynamics.Einstein.Transport.OrbitReadingLimit

/-! The signed positive restart. Only the order-two physical
exit estimate, fixed annular derivative and two readings at the
limiting physical targets enter the comparison with the marked word. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (TangentBound regularMark xNorm_eq_of_ae xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_zero_eq_normAmp xNorm_sub_le_add amplitude_norm_of_order)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {X : Realized c} {e : Canonical.Background X} {U : Set History}
    {f : Factors X} {A : Shear c} {S : Sectors X.H} {T : History → Tangent}
    {L : ℕ → ℝ} {hl : ∀ n, 0 < L n} {d h : ℕ → History} {i : ℕ}
    {a q p x : ℕ → Amp} {R V W : ℕ → Tangent}
variable {u v : Amp} {t : ℝ} {w : Windows}

theorem orbit_positive_step (w : Windows) (hL : Tendsto L atTop atTop)
    (transport : OrbitTransport e T) (hU : Canonical.GoodFamily e U)
    (b : OrbitRestart e U L d h i a u t) (hu : 0 < xNorm 6 u)
    (start : OrbitStart f A S hl a q R) (finish : OrbitReturn f A S hl p x V)
    (hFlight : CutExpansion S c.hbar L (fun n => particleFlight f S (L n) (waitTime (h n) i)
      (toEnergy c (q n)) (toEnergy c (p n))) W)
    (hW : ∃ K : ℝ, ∀ᶠ n in atTop, TangentBound K (W n))
    (hAnnular : OrbitAnnular A hl W u (e.flow u t) t)
    (hExit : Tendsto (fun n => xNorm 2 (toEnergy c (responseUndo A (L n) (p n)) -
      e.flow u t)) atTop (𝓝 0))
    (hRead : OrbitReading f S L (fun n => toEnergy c (p n)) (fun _ => e.flow u t)
      (fun _ => e.E u)) :
    OrbitSuccessor e T f A S hl h i a
      (fun n => toEnergy c (responseUndo A (L n) (x n))) := by
  let z n := toEnergy c (responseUndo A (L n) (x n))
  let y n := Canonical.follow e ((h n).take (i+1))
  have hSmooth := b.exit hu
  have hy (n : ℕ) : SmoothEnergy (y n) :=
    (mark_bound e hU (b.member n) (marked_take (b.marked n) (i+1))).1
  have hExact := orbit_exact_exit transport.stable hU b.member b.marked i b.live b.smooth hu
    b.size b.time b.exactLimit b.date
  have hEnergy := orbit_exact_energy hU b.member b.marked i b.live b.smooth b.size (b.exactLimit 2)
  have hClose := orbit_exit_fit A hL hl finish.entry finish.input finish.fit hSmooth hExit
  have hUndo := orbit_bounded_undo A hL hl finish.entry
  have hz : FittedCentre c L z := (orbit_entry_labels w hL hUndo).1
  have hDir := particle_directions_positive transport hU hL b hu start.input
    (orbit_entry_energy hUndo) hz hSmooth (hClose 2) start.limit finish.limit hW hAnnular
  refine ⟨⟨hz,fun m => ?_⟩,_,V,finish.cut,⟨_,R,W,start.cut,hFlight,hW,hDir⟩,
    Or.inl (hRead.limit hSmooth hy (hExact 0) hEnergy)⟩
  have hSum := (hClose m).add (hExact m)
  rw [add_zero] at hSum
  refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) hSum
  simpa only [sub_sub_sub_cancel_right] using xNorm_sub_le_add
    (x_sub (hz.smooth n m) (hSmooth m)) (x_sub (hy n m) (hSmooth m))

end QG.Scalar.Dynamics.Einstein
