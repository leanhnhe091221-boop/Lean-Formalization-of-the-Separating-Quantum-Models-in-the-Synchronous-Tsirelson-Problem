import SynchronousBinary.Tsirelson.SplitMixture
import SynchronousBinary.UnitaryPerturbationTaylor
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Rescaling the unitary trial paths. The limit is obtained by differentiating
the tuple once and cancelling the constant tuple in the kernel. -/
noncomputable section
namespace SynchronousBinary.Tsirelson.Split
open Matrix Filter UnitaryConjugation
open scoped Topology

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {s x y : ι → ℝ}

section Ring
variable {A : Type*} [Ring A] [Algebra ℂ A] {τ : A →ₗ[ℂ] ℂ}

theorem bil_kernel {U : ι → A} (h : combine M U = 0) (V : ι → A) :
    bil τ M V U = 0 := by
  unfold bil
  apply Finset.sum_eq_zero
  intro i _
  have hz := congrFun h i
  have hh := congrArg (fun u => (τ (V i * u)).re) hz
  simpa only [combine,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,
    Complex.re_sum,Complex.re_ofReal_mul,Pi.zero_apply,mul_zero,map_zero,Complex.zero_re] using hh

theorem score_translate (hm : M.PosSemidef) (ht : ∀ a b, τ (a*b) = τ (b*a))
    {U : ι → A} (h : combine M U = 0) (V : ι → A) :
    score τ M (V - U) = score τ M V := by
  have hs := hm.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at hs
  have hv : bil τ M U V = 0 := by rw [bil_swap ht,hs,bil_kernel h]
  have hsub (W : ι → A) : bil τ M W (V-U) = bil τ M W V - bil τ M W U := by
    simp [bil,mul_sub,Finset.sum_sub_distrib]
  have he : bil τ M (V-U) V = bil τ M V V - bil τ M U V := by
    simp [bil,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [score,hsub,bil_kernel h,he,hv,sub_zero,sub_zero,score]

theorem score_smul (τ : A →ₗ[ℂ] ℂ) (M : Matrix ι ι ℝ) (V : ι → A) (t : ℝ) :
    score τ M ((t:ℂ) • V) = t^2 * score τ M V := by
  simp only [score,bil,Pi.smul_apply,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul,
    Complex.re_ofReal_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Frame.carrier_kernel (h : Frame M s x y) :
    combine M (fun i => carrier (A:=A) (s i) (x i) (y i)) = 0 := by
  funext i
  have hx := congrFun h.columns.1 i
  have hy := congrFun h.columns.2 i
  simp only [mulVec,dotProduct,Pi.mul_apply,Pi.zero_apply] at hx hy
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [combine,Matrix.sum_apply,carrier,rotateDiag,smul_smul,← Finset.sum_smul,hx,hy]

end Ring

section Analytic
variable {A : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}

def trial (K U V : A) (t : ℝ) := orbit K (U + t • V) t

theorem trial_deriv (K U V : A) : HasDerivAt (trial K U V) (V + (K*U-U*K)) 0 := by
  have h := (orbit_derivative K U 0).add ((hasDerivAt_id (0:ℝ)).smul (orbit_derivative K V 0))
  change HasDerivAt (fun t => orbit K (U + t • V) t) _ _
  simp only [orbit_add,orbit_smul,add_comm V]
  simpa only [orbit_zero,zero_smul,one_smul,zero_add,id_eq] using! h

theorem trial_laws (ht : ∀ a b, τ (a*b) = τ (b*a)) (K U V : A) (hk : star K = -K)
    (t : ℝ) (n : ℕ) : τ ((trial K U V t)^n) = τ ((U + t • V)^n) := by
  let u : unitary A := ⟨NormedSpace.exp (t • K),exp_unitary K hk t⟩
  have hu : trial K U V t = Unitary.conjStarAlgAut ℂ A u (U+t • V) := by
    change _ = (NormedSpace.exp (t • K)) * (U+t • V) * star (NormedSpace.exp (t • K))
    rw [trial,orbit,NormedSpace.star_exp,star_smul,star_trivial,hk]
  rw [hu,← map_pow,Unitary.conjStarAlgAut_apply,ht,← mul_assoc,u.property.1,one_mul]

theorem score_limit (hm : M.PosSemidef) (ht : ∀ a b, τ (a*b) = τ (b*a))
    (hcont : Continuous τ) (K U V : ι → A) (hu : combine M U = 0) :
    Tendsto (fun t : ℝ => score τ M (fun i => trial (K i) (U i) (V i) t) / t^2)
      (𝓝[≠] 0) (𝓝 (score τ M (fun i => V i + (K i*U i-U i*K i)))) := by
  let f (t : ℝ) (i : ι) := trial (K i) (U i) (V i) t
  let v (t : ℝ) := ((t⁻¹:ℝ):ℂ) • (f t - U)
  have hv (i) : Tendsto (fun t => v t i) (𝓝[≠] 0) (𝓝 (V i + (K i*U i-U i*K i))) := by
    have hh := (trial_deriv (K i) (U i) (V i)).tendsto_slope
    refine hh.congr' (Eventually.of_forall fun t => ?_)
    simp [v,f,slope_def_module,trial,orbit_zero,Complex.coe_smul,-Complex.ofReal_inv]
  have hs : Tendsto (fun t => score τ M (v t)) (𝓝[≠] 0)
      (𝓝 (score τ M (fun i => V i + (K i*U i-U i*K i)))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_const_nhds.mul ((Complex.continuous_re.comp hcont).continuousAt.tendsto.comp
      ((hv i).mul (hv j)))
  refine hs.congr' (Eventually.of_forall fun t => ?_)
  change score τ M ((↑(t⁻¹):ℂ) • (f t - U)) = score τ M (f t) / t^2
  rw [score_smul,score_translate hm ht hu,inv_pow,div_eq_mul_inv,mul_comm]

end Analytic
end SynchronousBinary.Tsirelson.Split
