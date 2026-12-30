import QG.Witness.JoinedInstrument
import QG.Witness.TensorRecords

/-! The same adaptive composition works for every idle system.
On a finite partition the identity follows from the first operation.
Pass to arbitrary product events using normality on the two splits. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {H K L R P Q T : Hilbert} {S Y Z : Type}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace S] [StandardBorelSpace Y] [StandardBorelSpace Z]
    {I : Instrument H K S Y} {J : Instrument K L (S × Y) Z}
    {V : Instrument P Q S Y} {W : Instrument Q T (S × Y) Z}
    {A : Split H R P} {B : Split K R Q} {C : Split L R T}

theorem retainSample (hv : Transport.retains A B I V) (a : SimpleFunc (S × Y) (S × Y))
    (X : S × Y → Op K) (U : Op R) (s : S) :
    sampled V a (fun p => B.left.pull (X p) * B.right.pull U) s =
      A.left.pull (sampled I a X s) * A.right.pull U := by
  rw [sampled,sampled,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ =>
    hv s _ (measurable_prodMk_left (a.measurableSet_fiber p)) (X p) U

theorem retainJoined (hv : Transport.retains A B I V) (hw : Transport.retains B C J W) :
    Transport.retains A C (joined I J) (joined V W) := by
  intro s D hd X U
  let F (p) := (nextEvent J D p).pull X
  let G (p) := (nextEvent W D p).pull (C.left.pull X * C.right.pull U)
  have eq (p) : G p = B.left.pull (F p) * B.right.pull U :=
    hw p _ (measurable_prodMk_left hd) X U
  have hb (p) : ‖F p‖ ≤ ‖X‖ := pullNorm _ _
  have hb' (p) : ‖G p‖ ≤ ‖C.left.pull X * C.right.pull U‖ := pullNorm _ _
  obtain ⟨a,ha⟩ := fieldSamples (fun _ : Unit => F) (fun _ => nextMeasurable J hd X)
    (fun _ => ‖X‖) (fun _ => hb)
  have he (p) : EntryLimit (fun n => G (a n p)) (G p) := by
    simp only [eq]
    exact ((ha () p).pull (fun _ => hb _) B.left.toOperation).mul _
  have hl := ((joinedField I J hd X).limit hb (a := a) (ha ()) s).pull
    (fun n => sampledBound I (a n) F (norm_nonneg _) hb s) A.left.toOperation
  have hr := (joinedField V W hd _).limit hb' (a := a) he s
  have ha' (n) : sampled V (a n) G s =
      A.left.pull (sampled I (a n) F s) * A.right.pull U := by
    rw [← retainSample hv]
    exact congrArg (fun Z => sampled V (a n) Z s) (funext eq)
  apply operatorDiag
  intro x
  exact tendsto_nhds_unique ((hr x x).congr fun n => by
    change ⟪x,sampled V (a n) G s x⟫_ℂ = _
    rw [ha' n]) ((hl.mul (A.right.pull U)) x x)

/-- Volumes I and V · Joining is a normal instrument even for a nonatomic first law. For
every choice of idle splits the two extended instruments can themselves be joined with the
required action. -/
theorem feedback (H : Hilbert) : Transport.adaptive H := by
  intro K L S Y Z _ _ _ _ _ _ I J
  refine ⟨joined I J,joinedLaw I J,fun s ρ => ⟨_,_,disintegration _ s ρ⟩,?_⟩
  intro R P Q T A B C
  obtain ⟨V,hv⟩ := retainsInstrument A B I
  obtain ⟨W,hw⟩ := retainsInstrument B C J
  exact ⟨V,W,joined V W,hv,hw,retainJoined hv hw,joinedLaw V W⟩

end QG.Witness
