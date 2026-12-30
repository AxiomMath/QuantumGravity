import QG.Approximation.GramKernels.ReflectedProbe

/-! A mirrored pair retains the original differentiation order. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson


theorem samplePair_encode {n : ℕ} (G : FormPair) (a b : Label) (w : List Pulse)
    (f : Fin n → Pulse) (h : w.length = n) (he : ∀ i, w.get (Fin.cast h.symm i) = f i) :
    samplePair G a b w =
      shared G a b * Script.test (List.ofFn fun i => ((f i).diff,i))
        (readings G (fun i => (f i).label) a b) := by
  subst n
  have hx : f = w.get := funext fun i => (he i).symm
  subst f
  rfl

namespace Mirror

variable {ι : Type} {H : Hilbert} {h : ℝ} {D : Dynamics H h} {S : Sectors H}
    {L : LabelLists} {j : ℕ} {K : Set Label} {s t : ℂ} {x y : H.E}

variable (m : Mirror)

theorem sample_relabel (G : FormPair) (a b : Label) (w : List Pulse) :
    samplePair G a b (m.change w) =
      shared G a b * Script.test (asScript w) (readings G (m.act ∘ inputs w) a b) := by
  let f (i : Fin w.length) := (w.get i).relabel m.act
  have hl : (m.change w).length = w.length := List.length_map _
  have he (i) : (m.change w).get (Fin.cast hl.symm i) = f i := by
    simp [change,f]
    rfl
  have hd (i) : (f i).diff = (w.get i).diff := by
    unfold f
    cases w.get i <;> rfl
  have hv : (fun i => (f i).label) = m.act ∘ inputs w := by
    funext i
    simp only [f,Function.comp_apply,inputs]
    cases w.get i <;> rfl
  rw [samplePair_encode G a b _ f hl he,hv,asScript]
  simp_rw [hd]

theorem sample (a b : Label) (w : List Pulse) :
    samplePair (fullForm h) (m.act a) (m.act b) w =
      m.weight w * m.val (samplePair (fullForm h) a b (m.change w)) := by
  rw [m.sample_relabel,samplePair,m.pair_scores,m.scalar_test _ (inputs w),script_play,
    m.overlap,map_mul]
  ring

end Mirror
end QG.Approximation
