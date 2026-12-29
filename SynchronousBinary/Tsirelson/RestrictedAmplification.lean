import SynchronousBinary.Tsirelson.RestrictedMaps

/-! Amplifying the tracial ultraproduct. Lift each of the finitely many
entries, apply the coordinate representations, and descend using equality
of the normalized traces. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Restricted
open Filter
open Amplify (Block onEntries)
open scoped ComplexOrder Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000

variable (X : ℕ → Space) (U : Ultrafilter ℕ) (k : ℕ) (hk : 0 < k)

private def ampEval (n : ℕ) : Block k (Sections X) →⋆ₐ[ℂ] ((X n).amp k hk).Alg :=
  ((X n).matrixEquiv k hk).toStarAlgHom.comp (onEntries (eval X n))

private theorem amp_bound (a : Block k (Sections X)) (n : ℕ) :
    ‖ampEval X k hk n a‖ ≤ ‖CStarMatrix.ofMatrixStarAlgEquiv a‖ := by
  let E : Block k (Sections X) ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) (Sections X) :=
    CStarMatrix.ofMatrixStarAlgEquiv
  have h := NonUnitalStarAlgHom.norm_apply_le
    ((ampEval X k hk n).comp E.symm.toStarAlgHom) (E a)
  change ‖ampEval X k hk n (E.symm (E a))‖ ≤ _ at h
  rwa [E.symm_apply_apply] at h

private def ampSections : Block k (Sections X) →⋆ₐ[ℂ] Sections (fun n => (X n).amp k hk) where
  toFun a := bounded _ (fun n => ampEval X k hk n a) _ (amp_bound X k hk a)
  map_zero' := ext _ _ _ (fun n => map_zero (ampEval X k hk n))
  map_one' := ext _ _ _ (fun n => map_one (ampEval X k hk n))
  map_add' a b := ext _ _ _ (fun n => map_add (ampEval X k hk n) a b)
  map_mul' a b := ext _ _ _ (fun n => map_mul (ampEval X k hk n) a b)
  map_star' a := ext _ _ _ (fun n => map_star (ampEval X k hk n) a)
  commutes' z := ext _ _ _ (fun n => (ampEval X k hk n).commutes z)

theorem amp_product (hU : (U : Filter ℕ) ≤ atTop) :
    Maps ((product X U).amp k hk) (product (fun n => (X n).amp k hk) U) := by
  let E := (product X U).matrixEquiv k hk
  let Y := fun n => (X n).amp k hk
  apply Maps.descend (E.toStarAlgHom.comp (onEntries (mk X U)))
    ((mk Y U).comp (ampSections X k hk)) _ (faithful Y U)
  · intro a
    change (product Y U).tr (mk Y U (ampSections X k hk a)) =
      ((product X U).amp k hk).tr ((product X U).matrixEquiv k hk (onEntries (mk X U) a))
    rw [Space.matrix_trace]
    apply tendsto_nhds_unique (trace_tendsto Y U (ampSections X k hk a))
    have t := (tendsto_finsetSum Finset.univ
      (fun i _ => trace_tendsto X U (a i i))).div_const (k : ℂ)
    exact t.congr (fun n => ((X n).matrix_trace k hk (onEntries (eval X n) a)).symm)
  · intro a
    choose t ht using fun i j => surjective X U hU (E.symm a i j)
    refine ⟨Matrix.of t,?_⟩
    change E (onEntries (mk X U) (Matrix.of t)) = a
    exact E.toEquiv.eq_symm_apply.mp (Matrix.ext ht)

end SynchronousBinary.Tsirelson.Restricted
