import SynchronousBinary.Shared.Traces.FiniteTracialMomentDefinitions
import Mathlib.Analysis.Convex.Basic

/-! Arbitrary real convex combinations of finite tracial moments are realized in
the finite product C-star algebra, with the corresponding weighted positive trace. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary
open scoped ComplexOrder

theorem finiteTracialRealizable_convex {ι : Type*} :
    Convex ℝ {m : Moments ι | FiniteTracialRealizable m} := by
  rintro x ⟨A,hA,hAO,hAS,hAD,τ,P,h1,htr,hP,hx⟩
    y ⟨B,hB,hBO,hBS,hBD,ν,Q,k1,ktr,hQ,hy⟩ a b ha hb hab
  let L : (A × B) →ₗ[ℂ] ℂ :=
    (a:ℂ) • (τ.toLinearMap.comp (LinearMap.fst ℂ A B))+
    (b:ℂ) • (ν.toLinearMap.comp (LinearMap.snd ℂ A B))
  let σ : (A × B) →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ L (by
    intro z hz
    change 0≤(a:ℂ)*τ z.1+(b:ℂ)*ν z.2
    exact add_nonneg
      (mul_nonneg (Complex.nonneg_iff.mpr ⟨ha,rfl⟩) (τ.map_nonneg hz.1))
      (mul_nonneg (Complex.nonneg_iff.mpr ⟨hb,rfl⟩) (ν.map_nonneg hz.2)))
  refine ⟨A × B,inferInstance,inferInstance,inferInstance,inferInstance,σ,
    (fun i => (P i,Q i)),?_,?_,?_,?_⟩
  · change (a:ℂ)*τ 1+(b:ℂ)*ν 1=1
    rw [h1,k1,mul_one,mul_one,←Complex.ofReal_add,hab,Complex.ofReal_one]
  · intro z w
    change (a:ℂ)*τ (z.1*w.1)+(b:ℂ)*ν (z.2*w.2)=
      (a:ℂ)*τ (w.1*z.1)+(b:ℂ)*ν (w.2*z.2)
    rw [htr,ktr]
  · intro i
    constructor
    · exact Prod.ext (hP i).isIdempotentElem.eq (hQ i).isIdempotentElem.eq
    · exact Prod.ext (hP i).isSelfAdjoint.star_eq (hQ i).isSelfAdjoint.star_eq
  · intro i j
    change a*x i j+b*y i j=((a:ℂ)*τ (P i*P j)+(b:ℂ)*ν (Q i*Q j)).re
    rw [Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,hx,hy]

end SynchronousBinary
