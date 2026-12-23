import SynchronousBinary.Six.Analysis.SixTestedClock
import SynchronousBinary.Shared.Analysis.CStarContractiveLift
import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.CStarAlgebra.lpSpace

/-! Flatten a sequence of tracial matrix ultraproducts into one matrix
ultraproduct indexed by ℕ. The ordered ultrafilter product, not the diagonal
subsequence (n,n), is essential. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 70000
noncomputable section
namespace SynchronousBinary.Six.Front.DoubleLimit
open Filter MatrixAnalysis
open scoped ENNReal Topology

abbrev U := hyperfilter ℕ
def paired : Ultrafilter (ℕ × ℕ) := U.bind (fun n => U.map (Prod.mk n))
def flatU : Ultrafilter ℕ := paired.map Nat.pairEquiv

lemma iterated {X : Type*} [TopologicalSpace X] {f : ℕ × ℕ → X} {g : ℕ → X} {z : X}
    (inner : ∀ i,Tendsto (fun j => f (i,j)) (U : Filter ℕ) (𝓝 (g i))) (outer : Tendsto g (U : Filter ℕ) (𝓝 z)) :
    Tendsto f (paired : Filter (ℕ × ℕ)) (𝓝 z) := by
  intro s hs; obtain ⟨v,vs,ov,zv⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ i in (U : Filter ℕ), ∀ᶠ j in (U : Filter ℕ), f (i,j)∈s
  filter_upwards [outer.eventually (ov.mem_nhds zv)] with i hi
  exact ((inner i).eventually (ov.mem_nhds hi)).mono (fun _ hj => vs hj)

lemma reindex_limit {X : Type*} {l : Filter X} {f : ℕ × ℕ → X} (hf : Tendsto f (paired : Filter (ℕ × ℕ)) l) :
    Tendsto (fun i => f (Nat.unpair i)) (flatU : Filter ℕ) l := by
  change map _ (map Nat.pairEquiv (paired : Filter (ℕ × ℕ))) ≤ _
  change map f (paired : Filter _)≤l at hf
  rw [map_map]; simpa only [Function.comp_def,show ∀ p, Nat.unpair (Nat.pairEquiv p)=p from Nat.pairEquiv.symm_apply_apply] using hf

lemma flatU_atTop : (flatU : Filter ℕ)≤atTop := by
  change Tendsto id (flatU : Filter ℕ) atTop
  refine tendsto_atTop.mpr (fun k => ?_)
  change ∀ᶠ i in (U : Filter ℕ), ∀ᶠ j in (U : Filter ℕ), k≤Nat.pair i j
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop k)] with i hi
  exact .of_forall (fun j=>hi.trans (Nat.left_le_pair i j))

variable {γ r d α : ℝ} (C : ℕ → MatrixClock γ r d α)
abbrev Fib (i : ℕ) : Type := (C i).M.toStarSubalgebra
abbrev dims (ij : ℕ × ℕ) := (C ij.1).dims ij.2
abbrev flatDims (n : ℕ) := dims C (Nat.unpair n)
lemma flatPos (n : ℕ) : 0<flatDims C n := (C _).hd _

instance fibNontrivial (i : ℕ) : Nontrivial (Fib C i) := ⟨⟨1,0,fun h => one_ne_zero ((C i).unit.symm.trans ((congrArg (C i).τ h).trans (map_zero _)))⟩⟩

/-- The natural bounded product of the represented operator algebras. -/
abbrev Sections : Type := lp (Fib C) ∞
scoped instance sectionCStar : CStarAlgebra (Sections C) := {}

def row (X : BoundedMatrixSequence (dims C)) (i : ℕ) : BoundedMatrixSequence (C i).dims :=
  ⟨fun j=>X.val (i,j),by obtain ⟨k,p,b⟩ := X.property; exact ⟨k,p,fun j=>b (i,j)⟩⟩

def reindex (X : BoundedMatrixSequence (dims C)) : BoundedMatrixSequence (flatDims C) :=
  ⟨fun k=>X.val (Nat.unpair k),by obtain ⟨k,p,b⟩ := X.property; exact ⟨k,p,fun n=>b _⟩⟩

def rowImage (i : ℕ) := (C i).quotient.toStarAlgHom.comp (matrixQuotientStarAlgHom (C i).dims (U : Filter ℕ))

def joined (X : BoundedMatrixSequence (dims C)) := matrixQuotientMk (flatDims C) (flatU : Filter ℕ) (reindex C X)

def Represents (X : BoundedMatrixSequence (dims C)) (a : Sections C) := ∀ i,rowImage C i (row C X i)=a i

lemma row_lift (i : ℕ) (x : Fib C i) : ∃ X : BoundedMatrixSequence (C i).dims, rowImage C i X=x ∧ ∀ j,matrixOpNorm (X.val j)≤‖x‖ := by
  let F := (rowImage C i).comp (matrixOperatorProductEquiv (C i).dims (C i).hd).toStarAlgHom
  obtain ⟨p,hp⟩ := matrixQuotientMk_surjective (C i).dims (U : Filter ℕ) ((C i).quotient.symm x)
  let b := (matrixOperatorProductEquiv (C i).dims (C i).hd).symm p
  have eq : F b=x := by change (C i).quotient (matrixQuotientMk _ _ ((matrixOperatorProductEquiv _ _ ) b))=x; rw [show (matrixOperatorProductEquiv _ _) b=p from (matrixOperatorProductEquiv (C i).dims (C i).hd).apply_symm_apply p,hp,StarAlgEquiv.apply_symm_apply]
  obtain ⟨c,bound,he⟩ := exists_cstar_exact_norm_lift F b ‖x‖ (norm_nonneg _) (by rw [eq])
  exact ⟨matrixOperatorProductEquiv _ _ c,he.trans eq,fun j => (matrixOperatorProduct_apply_norm_le _ _ c j).trans bound⟩

lemma has_lift (a : Sections C) : ∃ X : BoundedMatrixSequence (dims C), Represents C X a := by
  choose p eq bd using fun i => row_lift C i (a i)
  let X : BoundedMatrixSequence (dims C) := ⟨fun ij => (p ij.1).val ij.2,‖a‖,norm_nonneg _,fun ij => (bd ij.1 ij.2).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero a ij.1)⟩
  exact ⟨X,eq⟩

lemma unique {X Y : BoundedMatrixSequence (dims C)} (h : ∀ i,rowImage C i (row C X i)=rowImage C i (row C Y i)) : joined C X=joined C Y := by
  apply (matrixQuotientMk_eq_iff (flatDims C) (flatU : Filter ℕ) (reindex C X) (reindex C Y)).mpr
  let f (p : ℕ × ℕ) := hsNorm (X.val p-Y.val p)
  have inn (i : ℕ) : Tendsto (fun j=>f (i,j)) (U : Filter ℕ) (𝓝 0) := by
    have e := (C i).quotient.injective (h i)
    exact (matrixQuotientMk_eq_iff (C i).dims (U : Filter ℕ) (row C X i) (row C Y i)).mp e
  exact reindex_limit (f := f) (iterated (f := f) (g := fun _=>0) inn tendsto_const_nhds)

def lift (a : Sections C) := (has_lift C a).choose
lemma lift_rep (a : Sections C) : Represents C (lift C a) a := (has_lift C a).choose_spec

/-- The *-homomorphism into the flattened matrix quotient. -/
def joinMap : Sections C →⋆ₐ[ℂ] MatrixTracialQuotient (flatDims C) (flatU : Filter ℕ) where
  toFun a := joined C (lift C a)
  map_zero' := unique C (X := lift C 0) (Y := 0) (fun i => (lift_rep C 0 i).trans (map_zero (rowImage C i)).symm)
  map_one' := by
    change joined C (lift C (1 : Sections C))=joined C (1 : BoundedMatrixSequence (dims C))
    apply unique C; intro i; rw [lift_rep C (1 : Sections C) i]; exact (map_one (rowImage C i)).symm
  map_mul' a b := unique C (X := lift C (a*b)) (Y := lift C a*lift C b) (fun i => by change _=rowImage C i (row C (lift C a) i*row C (lift C b) i); rw [map_mul,lift_rep C a i,lift_rep C b i,lift_rep C (a*b) i]; rfl)
  map_add' a b := unique C (X := lift C (a+b)) (Y := lift C a+lift C b) (fun i => by change _=rowImage C i (row C (lift C a) i+row C (lift C b) i); rw [map_add,lift_rep C a i,lift_rep C b i,lift_rep C (a+b) i]; rfl)
  map_star' a := unique C (X := lift C (star a)) (Y := star (lift C a)) (fun i => by change _=rowImage C i (star (row C (lift C a) i)); rw [map_star,lift_rep C a i,lift_rep C (star a) i]; rfl)
  commutes' s := unique C (X := lift C (algebraMap ℂ (Sections C) s)) (Y := algebraMap ℂ _ s) (fun i => (lift_rep C _ i).trans ((rowImage C i).commutes s).symm)

lemma join_trace (a : Sections C) : Tendsto (fun i => (C i).τ (a i)) (U : Filter ℕ)
    (𝓝 (matrixUltratrace (flatDims C) (flatPos C) flatU (joinMap C a))) := by
  let X := lift C a; let g (i : ℕ) := (C i).τ (a i)
  have bounded (i : ℕ) : g i∈Metric.closedBall (0:ℂ) ‖a‖ := by
    rw [Metric.mem_closedBall,dist_zero_right]; exact ((TracialUltrapower.norm_trace_le_traceTwoNorm (C i).τ (C i).unit _).trans (TracialUltrapower.traceTwoNorm_le (C i).τ (C i).unit _)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0:ℂ) ‖a‖).ultrafilter_le_nhds (U.map g) (le_principal_iff.mpr (by change ∀ᶠ i in (U : Filter ℕ), g i∈Metric.closedBall 0 ‖a‖; exact Eventually.of_forall bounded))
  change Tendsto g (U : Filter ℕ) (𝓝 z) at hz
  have inn (i : ℕ) : Tendsto (fun j => normalizedTrace (X.val (i,j))) (U : Filter ℕ) (𝓝 (g i)) := by
    change Tendsto _ _ (𝓝 ((C i).τ (a i)))
    rw [←lift_rep C a i]; change Tendsto _ _ (𝓝 ((C i).τ ((C i).quotient (matrixQuotientMk _ _ (row C X i)))))
    rw [(C i).preserves,matrixUltratrace_mk]; exact matrixSequenceUltratrace_tendsto (C i).dims (C i).hd U (row C X i)
  have flat := reindex_limit (iterated (f := fun p => normalizedTrace (X.val p)) inn hz)
  have endp := matrixSequenceUltratrace_tendsto (flatDims C) (flatPos C) flatU (reindex C X)
  change Tendsto g (U : Filter ℕ) (𝓝 (matrixSequenceUltratrace (flatDims C) flatU (reindex C X)))
  rwa [←tendsto_nhds_unique flat endp]

end SynchronousBinary.Six.Front.DoubleLimit
