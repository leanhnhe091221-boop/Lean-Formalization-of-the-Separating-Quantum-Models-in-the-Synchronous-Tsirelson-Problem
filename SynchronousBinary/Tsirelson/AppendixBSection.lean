import SynchronousBinary.Tsirelson.AppendixBGap
import Mathlib.Analysis.Matrix.Spectrum

/-! Finite sections of the two-sided band operator. The spectral theorem on
each section provides a unit vector at distance at most the residual bound
from the target spectral parameter. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.AppendixB.Lattice
open Band
open scoped RealInnerProductSpace
set_option maxHeartbeats 800000

theorem finite_near {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    {s δ : ℝ} (hδ : 0 ≤ δ) {v : E} (hv : ‖T v - s • v‖ ^ 2 < δ^2 * ‖v‖^2) :
    ∃ (ω : ℝ) (u : E), |ω-s| < δ ∧ ‖u‖ = 1 ∧ T u = ω • u := by
  let b := hT.eigenvectorBasis rfl
  let w := hT.eigenvalues rfl
  have eig (i) : T (b i) = w i • b i := by
    simp [b,w]
  by_contra! he
  apply hv.not_ge
  rw [← b.sum_sq_norm_inner_right v,← b.sum_sq_norm_inner_right (T v - s • v),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hwi : δ ≤ |w i - s| := by
    by_contra! h
    exact he _ _ h (b.orthonormal.1 i) (eig i)
  rw [inner_sub_right,←hT,eig,real_inner_smul_left,real_inner_smul_right,
    ←sub_mul,norm_mul,mul_pow,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by
    rw [abs_of_nonneg hδ,Real.norm_eq_abs,abs_abs]
    exact hwi)) (sq_nonneg _)

abbrev Slice (S : Finset ℤ) := EuclideanSpace ℝ ↥S

variable {S : Finset ℤ}

def include0 (x : Slice S) (i : ℤ) : ℝ := if h : i ∈ S then x ⟨i,h⟩ else 0
def restrict (S : Finset ℤ) (x : Vec) : Slice S := WithLp.toLp 2 (fun i => x i)

theorem include_domain (x : Slice S) : Domain (include0 x) :=
  domain_finite S (fun _ h => by simp [include0,h])

theorem include_restrict {x : Vec} (hx : ∀ i ∉ S, x i = 0) :
    include0 (restrict S x) = x := by
  ext i
  unfold include0
  split
  · rfl
  · exact (hx _ ‹_›).symm

theorem restrict_norm (S : Finset ℤ) (x : Vec) :
    ‖restrict S x‖ ^ 2 = ∑ i ∈ S, x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [restrict,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]
  exact Finset.sum_coe_sort S (fun i => x i ^ 2)

theorem include_inner (x : Slice S) (y : Vec) :
    ⟪x,restrict S y⟫ = dot (include0 x) y := by
  rw [dot,tsum_eq_sum (s := S),←Finset.sum_coe_sort,PiLp.inner_apply]
  · apply Finset.sum_congr rfl
    intro i _
    simp [include0,i.property,restrict,mul_comm]
  · intro i hi
    simp [include0,hi]

theorem include_norm (x : Slice S) : len (include0 x) = ‖x‖ ^ 2 := by
  rw [←dot_self,←include_inner,show restrict S (include0 x) = x by
    ext i; simp [restrict,include0]]
  exact real_inner_self_eq_norm_sq _

def sectionMap (S : Finset ℤ) : Slice S →ₗ[ℝ] Slice S where
  toFun x := restrict S (infinite (include0 x))
  map_add' x y := by
    have he : include0 (x+y) = include0 x + include0 y := by
      ext i; simp only [include0,Pi.add_apply]; split <;> simp
    rw [he]
    ext i
    simp [restrict,infinite]
    ring
  map_smul' r x := by
    have he : include0 (r • x) = r • include0 x := by
      ext i; simp only [include0,Pi.smul_apply]; split <;> simp
    rw [he]
    ext i
    simp [restrict,infinite]
    ring

theorem section_symmetric (S : Finset ℤ) : (sectionMap S).IsSymmetric := by
  intro x y
  rw [real_inner_comm]
  change ⟪y,restrict S (infinite (include0 x))⟫ =
    ⟪x,restrict S (infinite (include0 y))⟫
  rw [include_inner,include_inner]
  simpa [act] using symmetric (include_domain y) (include_domain x) 0

theorem section_near {s δ : ℝ} (hδ : 0 ≤ δ) {v : Vec} (hv : ∀ i ∉ S, v i = 0)
    (hr : len (act s v) < δ^2 * len v) :
    ∃ (ω : ℝ) (x : Vec), |ω-s| < δ ∧ Sq x ∧ len x = 1 ∧
      (∀ i ∉ S, x i = 0) ∧ (∀ i ∈ S, infinite x i = ω*x i) := by
  have hid := include_restrict hv
  have hnorm : ‖restrict S v‖^2 = len v := by rw [←include_norm,hid]
  have hu : sectionMap S (restrict S v) - s • restrict S v = restrict S (act s v) := by
    change restrict S (infinite _) - _ = _
    rw [hid]
    rfl
  have he : ‖sectionMap S (restrict S v) - s • restrict S v‖ ^ 2 < δ^2 * ‖restrict S v‖^2 := by
    rw [hu,hnorm,restrict_norm]
    exact (((domain_finite S hv).act_sq s).summable.sum_le_tsum S
      (fun _ _ => sq_nonneg _)).trans_lt hr
  obtain ⟨ω,u,hw,hn,he⟩ := finite_near (section_symmetric S) hδ he
  refine ⟨ω,include0 u,hw,(include_domain u).1,by rw [include_norm,hn,one_pow],
    fun i hi => by simp [include0,hi],?_⟩
  intro i hi
  have hg := congrArg (fun z : Slice S => z ⟨i,hi⟩) he
  simpa [sectionMap,restrict,include0,hi] using hg
end SynchronousBinary.Tsirelson.AppendixB.Lattice
