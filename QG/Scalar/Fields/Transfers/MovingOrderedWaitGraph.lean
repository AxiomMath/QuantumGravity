import QG.Scalar.Fields.Transfers.MovingOrderedWaitShell
import QG.Scalar.Fields.Transfers.MovingDistinguishedGraphFlow
import QG.Scalar.Scattering.Collision.Generators.BoundedInteraction
import QG.Spectral.Translations

/-! The ordered trial on a shifted free-energy graph. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition QG.Spectral

/-- The free spectral phase on the same carrier. In physical time units
its positive Stone parameter is the negative wait time divided by ℏ. -/
def movingOrderedFreeGroup {H : Hilbert} (E : Spectrum H) :
    Scattering.BoundedInteraction.Group H where
  U t := unitaryPhase E (waveBB t) (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  add s t v := by
    change E.bounded (wave s) (E.bounded (wave t) v) = E.bounded (wave (s+t)) v
    rw [boundedMul E (waveBB s) (waveBB t), waveAdd]
  continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine boundedTendsto E waveBB (waveBB t) v (C := 1) ?_ ?_
    · exact Eventually.of_forall fun s => ae_of_all _ fun e => (waveNorm s e).le
    · exact ae_of_all _ fun e => (show Continuous fun s => wave s e by unfold wave; fun_prop).tendsto t

theorem movingOrderedFreeGroup_stone {H : Hilbert} (E : Spectrum H) :
    Stone E (movingOrderedFreeGroup E).U :=
  stoneOfGroup E (fun _ _ => rfl)

theorem movingOrderedFreeGroup_physical {H : Hilbert} {h : ℝ} (hh : 0 < h)
    (F : Fock H h) (t : ℝ) (v : H.E) :
    (movingOrderedFreeGroup F.energy).U t v = F.free (-t*h) v := by
  change F.energy.bounded (wave t) v = F.energy.bounded (forward h (-t*h)) v
  rw [waveForward hh]

namespace MovingOrderedWaitShell

variable {H : Hilbert}

/-- Retain all measured gates while replacing the four interior columns
by their free-graph conjugates. -/
private def replaceColumns (A : MovingOrderedWaitShell H) (S B C V : Op H) :
    MovingOrderedWaitShell H :=
  { A with soft := S, upper := B, intermediate := C, collision := V }

private theorem pullback_sandwich {G L R X Y : Op H}
    (hL : Commute L G) (hR : Commute R G) (hX : X * G = G * Y) :
    (L * X * R) * G = G * (L * Y * R) := by
  rw [mul_assoc (L * X), hR.eq, ← mul_assoc (L * X), mul_assoc L, hX,
    ← mul_assoc L, hL.eq]
  noncomm_ring

private theorem interaction_pullback (A : MovingOrderedWaitShell H) (r : ℝ)
    (G S B C V : Op H)
    (hu : Commute A.strongGuard G) (hd : Commute A.massGate G)
    (ha : Commute A.upperGuard G) (hi : Commute A.intermediateGuard G)
    (hx : Commute A.intermediateAngle G) (hp : Commute A.hardProjection G)
    (hf : Commute A.ordinaryWindow G)
    (hS : A.soft * G = G * S) (hB : A.upper * G = G * B)
    (hC : A.intermediate * G = G * C) (hV : A.collision * G = G * V) :
    A.interaction r * G = G * ((A.replaceColumns S B C V).interaction r) := by
  have hord : A.ordinary r * G = G * ((A.replaceColumns S B C V).ordinary r) := by
    unfold ordinary replaceColumns
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hS]
    rw [pullback_sandwich ha ha hB, pullback_sandwich (hx.mul_left hi) (hi.mul_left hx) hC]
  unfold interaction
  simp only [add_mul,mul_add]
  rw [pullback_sandwich (hu.mul_left hd) (hd.mul_left hu) hord,
    pullback_sandwich (hp.mul_left hf) (hf.mul_left hp) hV]
  rfl

private theorem interaction_sub (A : MovingOrderedWaitShell H) (r : ℝ) (S B C V : Op H) :
    (A.replaceColumns S B C V).interaction r - A.interaction r =
      (A.replaceColumns (S-A.soft) (B-A.upper) (C-A.intermediate) (V-A.collision)).interaction r := by
  simp only [interaction, ordinary, replaceColumns, smul_sub]
  noncomm_ring

/-- The signed ordered trial has a Stone generator on the original free
domain. Its growth on the order-(m) shifted energy graph costs the sum
of the four column defects, with the original endpoint gates squared.
The two one-body defects can use the annular transfer price. -/
theorem exists_signed_graph (A : MovingOrderedWaitShell H) {r : ℝ} (hr : 0 ≤ r)
    {E : Spectrum H} (hE : E.nonnegative) (F : Scattering.BoundedInteraction.Group H) (hF : Stone E F.U)
    (hA : IsSelfAdjoint (A.interaction r)) {m : ℕ} (hm : 0 < m)
    (S B C V : Op H)
    (hu : Commute A.strongGuard (graphInverse E m))
    (hd : Commute A.massGate (graphInverse E m))
    (ha : Commute A.upperGuard (graphInverse E m))
    (hi : Commute A.intermediateGuard (graphInverse E m))
    (hx : Commute A.intermediateAngle (graphInverse E m))
    (hp : Commute A.hardProjection (graphInverse E m))
    (hf : Commute A.ordinaryWindow (graphInverse E m))
    (hS : ∀ v, Graph (E.power m) (A.soft (graphInverse E m v)) (S v))
    (hB : ∀ v, Graph (E.power m) (A.upper (graphInverse E m v)) (B v))
    (hC : ∀ v, Graph (E.power m) (A.intermediate (graphInverse E m v)) (C v))
    (hV : ∀ v, Graph (E.power m) (A.collision (graphInverse E m v)) (V v)) :
    let U := (F.perturb (A.interaction r) hA).U
    let K := (‖A.strongGuard‖*‖A.massGate‖)^2 *
      (r*‖S-A.soft‖ + ‖A.upperGuard‖^2*‖B-A.upper‖ +
        (‖A.intermediateAngle‖*‖A.intermediateGuard‖)^2*‖C-A.intermediate‖) +
      (‖A.hardProjection‖*‖A.ordinaryWindow‖)^2*‖V-A.collision‖
    ∃ X : Spectrum H, Stone X U ∧
      (∀ v w, Graph X.operator v w ↔ Graph E.operator v (w - A.interaction r v)) ∧
      ∀ t v z, Graph (E.power m) v z → ∃ w, Graph (E.power m) (U t v) w ∧
        ‖w‖ ≤ Real.exp (K * |t|) * ‖z‖ := by
  intro U K
  let I := A.interaction r
  let Iₘ := (A.replaceColumns S B C V).interaction r
  obtain ⟨X,hX,hDom⟩ := F.exists_perturbedSpectrum hF hA
  have hPull (L M : Op H) (h : ∀ v, Graph (E.power m) (L (graphInverse E m v)) (M v)) :
      L * graphInverse E m = graphInverse E m * M := by
    ext v
    exact (graphInverse_iff hE m _ _).mp (h v)
  have hI : I * graphInverse E m = graphInverse E m * Iₘ :=
    A.interaction_pullback r _ S B C V hu hd ha hi hx hp hf
      (hPull _ _ hS) (hPull _ _ hB) (hPull _ _ hC) (hPull _ _ hV)
  have hGraph (v : H.E) : Graph (E.power m) (I (graphInverse E m v)) (Iₘ v) :=
    (graphInverse_iff hE m _ _).mpr (DFunLike.congr_fun hI v)
  have hK : ‖Iₘ-I‖ ≤ K := by
    rw [show Iₘ-I = _ from A.interaction_sub r S B C V]
    exact (A.replaceColumns _ _ _ _).interaction_norm hr
  refine ⟨X,hX,hDom,fun t v z hz => ?_⟩
  rw [(graphInverse_iff hE m _ _).mp hz]
  obtain ⟨w,hw,hBound⟩ := moving_distinguished_graph_flow hE hX
    (F.perturb I hA).add hm I Iₘ hGraph
    (fun u a h => (hDom _ _).mpr (by simpa only [I,add_sub_cancel_right] using h)) t z
  exact ⟨w,hw,hBound.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK (abs_nonneg t))) (norm_nonneg z))⟩

end MovingOrderedWaitShell

end QG.Scalar.Fields
