import SynchronousBinary.Shared.Hyperfinite.HyperfiniteStageEmbedding
import SynchronousBinary.Matrix.Ultraproducts.MatrixUltraproductVonNeumann
import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder

/-! The concrete double commutant of the increasing full-matrix union, its faithful normal trace, and finite-stage vector approximation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.HyperfiniteConstruction
open Matrix MatrixAnalysis Filter
open scoped Topology ComplexOrder Kronecker Matrix.Norms.L2Operator
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
include hU

abbrev TowerHilbert := MatrixTraceHilbert dims dims_pos U

def stageOperators (n : ℕ) : StageMatrix n →⋆ₐ[ℂ] (TowerHilbert U →L[ℂ] TowerHilbert U) :=
  (matrixOperatorAlgebra dims dims_pos U).subtype.comp
    ((matrixFiniteEmbedding dims dims_pos U).comp (stageEmbedding U hU n))

theorem stageOperators_compatible {n m : ℕ} (h : n ≤ m) (a : StageMatrix n) :
    stageOperators U hU n a=stageOperators U hU m (embed h a) :=
  congrArg (fun x => ((matrixFiniteEmbedding dims dims_pos U x).val))
    (stageEmbedding_compatible U hU h a)

def finiteStageUnion : StarSubalgebra ℂ (TowerHilbert U →L[ℂ] TowerHilbert U) where
  carrier x := ∃ n a, stageOperators U hU n a=x
  zero_mem' := ⟨0,0,map_zero _⟩
  one_mem' := ⟨0,1,map_one _⟩
  add_mem' := by
    rintro x y ⟨n,a,rfl⟩ ⟨m,b,rfl⟩
    refine ⟨max n m,embed (Nat.le_max_left n m) a+embed (Nat.le_max_right n m) b,?_⟩
    rw [map_add,← stageOperators_compatible U hU,← stageOperators_compatible U hU]
  mul_mem' := by
    rintro x y ⟨n,a,rfl⟩ ⟨m,b,rfl⟩
    refine ⟨max n m,embed (Nat.le_max_left n m) a*embed (Nat.le_max_right n m) b,?_⟩
    rw [map_mul,← stageOperators_compatible U hU,← stageOperators_compatible U hU]
  algebraMap_mem' z := ⟨0,algebraMap ℂ (StageMatrix 0) z,(stageOperators U hU 0).commutes z⟩
  star_mem' := by
    rintro x ⟨n,a,rfl⟩
    exact ⟨n,star a,map_star _ _⟩

def towerVonNeumann : VonNeumannAlgebra (TowerHilbert U) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    ((StarSubalgebra.centralizer ℂ (finiteStageUnion U hU : Set (TowerHilbert U →L[ℂ] TowerHilbert U))) :
      Set (TowerHilbert U →L[ℂ] TowerHilbert U))
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

theorem towerVonNeumann_coe : (towerVonNeumann U hU : Set (TowerHilbert U →L[ℂ] TowerHilbert U))=
    Set.centralizer (Set.centralizer (finiteStageUnion U hU : Set _)) := by
  change (StarSubalgebra.centralizer ℂ
    ((StarSubalgebra.centralizer ℂ (finiteStageUnion U hU : Set (TowerHilbert U →L[ℂ] TowerHilbert U))) :
      Set (TowerHilbert U →L[ℂ] TowerHilbert U)) : Set (TowerHilbert U →L[ℂ] TowerHilbert U))=_
  rw [StarSubalgebra.coe_centralizer_centralizer,StarMemClass.star_coe_eq,Set.union_self]

theorem finiteStageUnion_le_tower : finiteStageUnion U hU ≤ (towerVonNeumann U hU).toStarSubalgebra := by
  intro x hx
  change x∈(towerVonNeumann U hU : Set (TowerHilbert U →L[ℂ] TowerHilbert U))
  rw [towerVonNeumann_coe]
  exact Set.subset_centralizer_centralizer hx

theorem finiteStageUnion_le_ambient : finiteStageUnion U hU ≤ matrixOperatorAlgebra dims dims_pos U := by
  rintro x ⟨n,a,rfl⟩
  exact (matrixFiniteEmbedding dims dims_pos U (stageEmbedding U hU n a)).property

theorem tower_le_ambient : (towerVonNeumann U hU).toStarSubalgebra ≤ matrixOperatorAlgebra dims dims_pos U := by
  intro x hx
  change x∈matrixVonNeumannAlgebra dims dims_pos U
  rw [← SetLike.mem_coe,← (matrixVonNeumannAlgebra dims dims_pos U).centralizer_centralizer]
  change x∈(towerVonNeumann U hU : Set (TowerHilbert U →L[ℂ] TowerHilbert U)) at hx
  rw [towerVonNeumann_coe] at hx
  intro y hy
  exact hx y (fun z hz => hy z (finiteStageUnion_le_ambient U hU hz))

def intoAmbient : (towerVonNeumann U hU).toStarSubalgebra →⋆ₐ[ℂ]
    MatrixFiniteOperatorAlgebra dims dims_pos U := StarSubalgebra.inclusion (tower_le_ambient U hU)

def towerTrace : (towerVonNeumann U hU).toStarSubalgebra →ₚ[ℂ] ℂ :=
  VonNeumannProjection.vectorTrace (towerVonNeumann U hU) (matrixHilbertEmbedding dims dims_pos U 1)

theorem towerTrace_ambient (x : (towerVonNeumann U hU).toStarSubalgebra) :
    towerTrace U hU x=matrixFiniteTrace dims dims_pos U (intoAmbient U hU x) := rfl

theorem towerTrace_one : towerTrace U hU 1=1 := by
  rw [towerTrace_ambient,map_one,matrixFiniteTrace_one]

theorem towerTrace_cyclic (a b : (towerVonNeumann U hU).toStarSubalgebra) :
    towerTrace U hU (a*b)=towerTrace U hU (b*a) := by
  rw [towerTrace_ambient,towerTrace_ambient,map_mul (intoAmbient U hU),map_mul (intoAmbient U hU),matrixFiniteTrace_mul_comm]

theorem towerTrace_faithful (a : (towerVonNeumann U hU).toStarSubalgebra)
    (ha : towerTrace U hU (star a*a)=0) : a=0 := by
  rw [towerTrace_ambient,map_mul (intoAmbient U hU),map_star (intoAmbient U hU)] at ha
  have h := (matrixFiniteTrace_faithful dims dims_pos U (intoAmbient U hU a)).mp ha
  have hv : a.val=0 := congrArg (fun x : MatrixFiniteOperatorAlgebra dims dims_pos U => x.val) h
  exact Subtype.ext hv

theorem towerTrace_normal : VonNeumannProjection.NormalOnPositive (towerVonNeumann U hU)
    (towerTrace U hU) := VonNeumannProjection.vectorTrace_normal_positive _ _

def intoTower (n : ℕ) : StageMatrix n →⋆ₐ[ℂ] (towerVonNeumann U hU).toStarSubalgebra :=
  (stageOperators U hU n).codRestrict _ (fun a => finiteStageUnion_le_tower U hU ⟨n,a,rfl⟩)

theorem intoTower_trace (n : ℕ) (a : StageMatrix n) : towerTrace U hU (intoTower U hU n a)=stageTrace a :=
  (matrixFiniteTrace_embedding dims dims_pos U _).trans (stageEmbedding_trace U hU n a)

theorem finiteStage_strong_approximation
    (T : (towerVonNeumann U hU).toStarSubalgebra) (v : TowerHilbert U) (ε : ℝ) (hε : 0<ε) :
    ∃ (n : ℕ) (a : StageMatrix n), ‖(intoTower U hU n a).val v-T.val v‖<ε := by
  have hT : T.val∈Set.centralizer (Set.centralizer (finiteStageUnion U hU : Set _)) := by
    rw [← towerVonNeumann_coe U hU]
    exact T.property
  let w : HilbertMatrix.Space Unit (TowerHilbert U) := WithLp.toLp 2 (fun _ => v)
  obtain ⟨b,hb⟩ := Bicommutant.finite_vector_approximation (finiteStageUnion U hU) T.val hT w ε hε
  obtain ⟨n,a,ha⟩ := b.property
  refine ⟨n,a,?_⟩
  have h := hb ()
  change ‖b.val v-T.val v‖<ε at h
  change ‖stageOperators U hU n a v-T.val v‖<ε
  rwa [ha]



end SynchronousBinary.HyperfiniteConstruction
