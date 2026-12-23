import SynchronousBinary.Shared.Projections.OperatorCornerMaps
import SynchronousBinary.Shared.Traces.VonNeumannCStarOrder

/-! The operators on a closed subspace whose zero extensions belong to M form
an actual double-commutant von Neumann algebra whenever its projection is in M. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.OperatorCorner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M : VonNeumannAlgebra H) (K : Submodule ℂ H) [CompleteSpace K]

def cornerStarSubalgebra (hK : K.starProjection∈M) : StarSubalgebra ℂ (K →L[ℂ] K) where
  carrier := {T | extend K T∈M}
  zero_mem' := by change extend K 0∈M; rw [extend_zero]; exact M.zero_mem
  add_mem' := by intro S T hS hT; change extend K (S+T)∈M; rw [extend_add]; exact M.add_mem hS hT
  mul_mem' := by intro S T hS hT; change extend K (S*T)∈M; rw [extend_mul]; exact M.mul_mem hS hT
  algebraMap_mem' := by
    intro c
    change extend K (algebraMap ℂ (K →L[ℂ] K) c)∈M
    rw [Algebra.algebraMap_eq_smul_one,extend_smul,extend_one]
    exact M.smul_mem hK c
  star_mem' := by intro T hT; change extend K (star T)∈M; rw [extend_star]; exact star_mem hT

theorem corner_double_commutant (hK : K.starProjection∈M) :
    Set.centralizer (Set.centralizer (cornerStarSubalgebra M K hK : Set (K →L[ℂ] K)))=
      (cornerStarSubalgebra M K hK : Set (K →L[ℂ] K)) := by
  apply Set.Subset.antisymm _ Set.subset_centralizer_centralizer
  intro T hT
  change extend K T∈(M : Set (H →L[ℂ] H))
  rw [←M.centralizer_centralizer]
  intro b hb
  have hPb : Commute K.starProjection b := hb _ hK
  have hbc : compress K b∈Set.centralizer (cornerStarSubalgebra M K hK : Set (K →L[ℂ] K)) := by
    intro a ha
    apply extend_injective K
    rw [extend_mul,extend_mul,extend_compress_commuting K b hPb]
    calc
      extend K a*(b*K.starProjection)=extend K a*b := by
        rw [←hPb.eq,←mul_assoc,extend_projection]
      _=b*extend K a := hb _ ha
      _=(b*K.starProjection)*extend K a := by rw [mul_assoc,projection_extend]
  have he := congrArg (extend K) (hT (compress K b) hbc)
  rw [extend_mul,extend_mul,extend_compress_commuting K b hPb] at he
  calc
    b*extend K T=(b*K.starProjection)*extend K T := by rw [mul_assoc,projection_extend]
    _=extend K T*(b*K.starProjection) := he
    _=extend K T*b := by rw [←hPb.eq,←mul_assoc,extend_projection]

def algebra (hK : K.starProjection∈M) : VonNeumannAlgebra K where
  toStarSubalgebra := cornerStarSubalgebra M K hK
  centralizer_centralizer' := corner_double_commutant M K hK

@[simp] lemma mem_algebra (hK : K.starProjection∈M) (T : K →L[ℂ] K) :
    T∈algebra M K hK ↔ extend K T∈M := Iff.rfl

end SynchronousBinary.OperatorCorner
