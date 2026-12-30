import QG.Scalar.Scattering.Products.OrderedRemoval
import QG.Scalar.Scattering.Products.OrderedTensor

/-! Linearity of the ordered removal and merge operators in their incident legs. -/

noncomputable section

open UniformSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

private theorem orderedInsert_add {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (a b : E) :
    orderedInsert (F := F) (a + b) = orderedInsert a + orderedInsert b := by
  simp only [orderedInsert, map_add, ContinuousLinearMap.comp_add]

private theorem orderedInsert_smul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (c : ℂ) (a : E) :
    orderedInsert (F := F) (c • a) = c • orderedInsert a := by
  simp only [orderedInsert, map_smul, ContinuousLinearMap.comp_smul]

variable {H : Hilbert}

theorem orderedRemoval_add (S : Sectors H) (T : Op H) (N : ℕ) (h : realFrameSpace)
    (a r b s : H.E) :
    orderedRemoval S T N h (a + b) (r + s) =
      orderedRemoval S T N h a r + orderedRemoval S T N h b s := by
  simp only [orderedRemoval, orderedInsert_add, ContinuousLinearMap.comp_add, smul_add]
  abel

theorem orderedRemoval_smul (S : Sectors H) (T : Op H) (N : ℕ) (h : realFrameSpace)
    (c : ℂ) (a r : H.E) :
    orderedRemoval S T N h (c • a) (c • r) = c • orderedRemoval S T N h a r := by
  simp only [orderedRemoval, orderedInsert_smul, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_smul, smul_add, smul_smul, mul_comm Complex.I c]

theorem orderedMerge_add_left (S : Sectors H) (T : Op H) (h : realFrameSpace) (a b r : H.E) :
    orderedMerge S T h (a + b) r = orderedMerge S T h a r + orderedMerge S T h b r := by
  simp only [orderedMerge, orderedPure, TensorProduct.add_tmul, Completion.coe_add, map_add,
    neg_add, orderedInsert_add, ContinuousLinearMap.comp_add]

theorem orderedMerge_add_right (S : Sectors H) (T : Op H) (h : realFrameSpace) (r a b : H.E) :
    orderedMerge S T h r (a + b) = orderedMerge S T h r a + orderedMerge S T h r b := by
  simp only [orderedMerge, orderedPure, TensorProduct.tmul_add, Completion.coe_add, map_add,
    neg_add, orderedInsert_add, ContinuousLinearMap.comp_add]

theorem orderedMerge_smul_left (S : Sectors H) (T : Op H) (h : realFrameSpace)
    (c : ℂ) (a r : H.E) :
    orderedMerge S T h (c • a) r = c • orderedMerge S T h a r := by
  simp only [orderedMerge, orderedPure, ← TensorProduct.smul_tmul', Completion.coe_smul,
    map_smul, ← smul_neg, orderedInsert_smul, ContinuousLinearMap.comp_smul]

theorem orderedMerge_smul_right (S : Sectors H) (T : Op H) (h : realFrameSpace)
    (c : ℂ) (r a : H.E) :
    orderedMerge S T h r (c • a) = c • orderedMerge S T h r a := by
  simp only [orderedMerge, orderedPure, TensorProduct.tmul_smul, Completion.coe_smul,
    map_smul, ← smul_neg, orderedInsert_smul, ContinuousLinearMap.comp_smul]

end QG.Scalar.Scattering
