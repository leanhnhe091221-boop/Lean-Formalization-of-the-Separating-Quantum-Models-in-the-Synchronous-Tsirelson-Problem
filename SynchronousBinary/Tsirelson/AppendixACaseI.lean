import SynchronousBinary.Tsirelson.AppendixAPhysical
import SynchronousBinary.Tsirelson.GapIndependentPermutation
import SynchronousBinary.Tsirelson.RigidGeneric

/-! Case I, with all eight free parameters. In every sufficiently large
odd dimension one can choose the physical parameters arbitrarily close
to the equal weights and any five field coefficients. The rigid block
is admissible, and eight spectral gaps are algebraically independent.
Whenever the root action is full, this holds for every choice of labels. -/
noncomputable section
set_option maxHeartbeats 700000
namespace SynchronousBinary.Tsirelson.AppendixA
open Filter Topology

def weightIndex (i : Fin 3) : Fin 8 := ⟨i.val,by omega⟩
def weightsOf (x : Fin 8 → ℝ) : Rigid.Params := x ∘ weightIndex

theorem weights_independent {x : Fin 8 → ℝ} (hx : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent ℚ (weightsOf x) := by
  apply hx.comp weightIndex
  intro i j e
  exact Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) e)

theorem frequent_parameters (n : ℕ) (x₀ : Fin 8 → ℝ)
    (h₀ : weightsOf x₀ = 1) :
    ∃ᶠ x in 𝓝 x₀, AlgebraicIndependent ℚ x ∧
      ∃ q : Rigid.Weights n, Matches q (pad8 x) ∧ Rigid.Admissible q := by
  have hp : ∀ᶠ t : Rigid.Params in 𝓝 1, ∀ i, 0 < t i := by
    apply Filter.eventually_all.mpr
    intro i
    exact continuousAt_const.eventually_lt (continuous_apply i).continuousAt (by simp)
  have hb : ∀ᶠ t : Rigid.Params in 𝓝 1, 0 < Rigid.slope n t := by
    apply continuousAt_const.eventually_lt (Rigid.slope_continuous n).continuousAt
    rw [Rigid.slope_one]
    exact div_pos (by norm_num) (Rigid.size_pos n)
  have hc : Tendsto weightsOf (𝓝 x₀) (𝓝 1) := by
    rw [← h₀]
    exact (continuous_pi fun i => continuous_apply (weightIndex i)).continuousAt
  have hf : ∃ᶠ x in 𝓝 x₀, AlgebraicIndependent ℚ x :=
    mem_closure_iff_frequently.mp (FourGraded.algebraically_independent_real_dense 8 x₀)
  apply (hf.and_eventually (hc.eventually (hp.and (hb.and (Rigid.nearby_interior n))))).mono
  rintro x ⟨hx,ht,hb',hin⟩
  let t := weightsOf x
  have he : Rigid.size n * Rigid.slope n t = 1+t 0+t 1+(-1)*t 2 := by
    rw [Rigid.slope,mul_div_cancel₀ _ (Rigid.size_pos n).ne']; ring
  let q : Rigid.Weights n :=
    ⟨1,t 0,t 1,t 2,Rigid.slope n t,-1,one_pos,ht 0,ht 1,ht 2,hb',by norm_num,he,hin⟩
  have hi := weights_independent hx
  have hd : t 1 ≠ t 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hi.injective h)
  exact ⟨hx,q,⟨rfl,rfl,rfl,rfl,rfl,hd,rfl,rfl⟩,Rigid.generic_nonresonant hi n⟩

def eigen {n : ℕ} (q : Rigid.Weights n) (x : Fin 8 → ℝ) : Rigid.Site n → ℝ :=
  (physicalK_hermitian q (pad8 x)).eigenvalues

def gaps {n : ℕ} (q : Rigid.Weights n) (x : Fin 8 → ℝ)
    (f : Option (Fin 8) → Rigid.Site n) : Fin 8 → ℝ :=
  fun j => eigen q x (f (some j)) - eigen q x (f none)

theorem Matches.charpoly_eigen {n : ℕ} {q : Rigid.Weights n} {x : Fin 8 → ℝ}
    (h : Matches q (pad8 x)) :
    (fieldK (Fin.val : Rigid.Site n → ℕ) (dim n) (pad8 x)).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (eigen q x i)) := by
  rw [h.charpoly,(physicalK_hermitian q (pad8 x)).charpoly_eq]
  simp [eigen]

theorem eventual_physical_gaps :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin 8 → ℝ, AlgebraicIndependent ℚ x →
      ∀ q : Rigid.Weights n, Matches q (pad8 x) →
      ∃ f : Option (Fin 8) → Rigid.Site n,
        Function.Injective f ∧ AlgebraicIndependent ℚ (gaps q x f) := by
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => n) ?_ tendsto_id
    intro n
    omega
  filter_upwards [ht.eventually eventual_independent_gaps] with n hn
  intro x hx q hq
  exact hn x hx (eigen q x) hq.power_sums

theorem eventual_physical_all :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin 8 → ℝ, AlgebraicIndependent ℚ x →
      ∀ q : Rigid.Weights n, Matches q (pad8 x) → Permute.RealFull (eigen q x) →
      ∀ f : Option (Fin 8) → Rigid.Site n,
        Function.Injective f → AlgebraicIndependent ℚ (gaps q x f) := by
  filter_upwards [eventual_physical_gaps] with n hn
  intro x hx q hq hp f hf
  obtain ⟨g,hg,h⟩ := hn x hx q hq
  exact hp.gaps hg hf h

theorem eventual_generic_caseI :
    ∀ᶠ n : ℕ in atTop, ∀ x₀ : Fin 8 → ℝ, weightsOf x₀ = 1 →
      ∃ᶠ x in 𝓝 x₀, AlgebraicIndependent ℚ x ∧ ∃ q : Rigid.Weights n,
        Matches q (pad8 x) ∧ Rigid.Admissible q ∧ ∃ f : Option (Fin 8) → Rigid.Site n,
          Function.Injective f ∧ AlgebraicIndependent ℚ (gaps q x f) := by
  filter_upwards [eventual_physical_gaps] with n hn
  intro x₀ h₀
  apply (frequent_parameters n x₀ h₀).mono
  rintro x ⟨hx,q,hq,had⟩
  exact ⟨hx,q,hq,had,hn x hx q hq⟩

end SynchronousBinary.Tsirelson.AppendixA
