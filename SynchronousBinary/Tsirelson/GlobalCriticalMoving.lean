import SynchronousBinary.Tsirelson.GlobalCriticalOrbit

/-! Lemma 12.2. Apply linear repair to the transported tuple and absorb
the cost of transporting the global unitary back to the moving orbit. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Tsirelson.GlobalCritical
open scoped ComplexOrder CStarAlgebra
open Rigid Rigid.LinearRepair TracialGNS TracialUltrapower
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  (τ : B →ₚ[ℂ] ℂ)

lemma transported_distance (P R A : Fin 4 → B) (u : unitary B) :
    dist₁ τ P (rotate u R) ≤ dist₁ τ (P-R+A) (rotate u A) +
      dist₁ τ (R-A) (rotate u (R-A)) := by
  unfold dist₁
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,rotate,act_sub]
  refine le_trans (le_of_eq ?_) (two_add τ _ _)
  apply congrArg (two τ)
  abel

lemma transported_norm (P R A T : Fin 4 → B) {z : ℝ} (hz : (∑ i, A i) = z • (1:B)) :
    two τ ((∑ i, T i) - z • (1:B)) ≤
      two τ ((∑ i, P i) - ∑ i, R i) + dist₁ τ (P-R+A) T := by
  have h := two_sum τ (fun i => (P-R+A) i - T i)
  simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,hz] at h
  apply le_trans _ (add_le_add (le_refl _) h)
  refine le_trans (le_of_eq ?_) (two_sub τ _ _)
  apply congrArg (two τ)
  abel

theorem move_orbit [Nontrivial B] (hτ : Repairable τ)
    {P R A : Fin 4 → B} (hp : Projections P) (hr : Projections R) (ha : Projections A)
    {z C δ : ℝ} (hz : (∑ i, A i) = z • (1:B))
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hfix : FixedBound τ A z C) (hmove : SmallMotion τ A R δ) :
    ∃ u : unitary B, dist₁ τ P (rotate u R) ≤ 2*C*two τ ((∑ i, P i) - ∑ i, R i) +
      (101 + 100*C)*δ*dist₁ τ P R := by
  choose T ht hb using fun i => translate_round τ hτ (hp i) (hr i) (ha i) (hmove.1 i)
  let X := P-R+A
  let e := two τ ((∑ i, P i) - ∑ i, R i)
  let D := dist₁ τ P R
  have hX : dist₁ τ X T ≤ 50*δ*D := by
    unfold D dist₁
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hb i
  obtain ⟨u,hu⟩ := hfix T ht
  have hY : dist₁ τ X (rotate u A) ≤ 50*δ*D + C*(e + 50*δ*D) := by
    apply (dist₁_tri τ X T _).trans
    exact add_le_add hX (hu.trans (mul_le_mul_of_nonneg_left
      ((transported_norm τ P R A T hz).trans (add_le_add le_rfl hX)) hC))
  have hAX : dist₁ τ A X = D := by
    rw [dist₁_symm]
    simp only [dist₁,X,D,Pi.add_apply,Pi.sub_apply,add_sub_cancel_right]
  have hA : dist₁ τ A (rotate u A) ≤ D + dist₁ τ X (rotate u A) := by
    simpa only [hAX] using dist₁_tri τ A X (rotate u A)
  have hs := (hmove.2 u).trans (mul_le_mul_of_nonneg_left hA hδ)
  have ht' := (transported_distance τ P R A u).trans (add_le_add le_rfl hs)
  have hsmall := mul_le_of_le_one_left (dist₁_nonneg τ X (rotate u A)) hδ'
  refine ⟨u,?_⟩
  change dist₁ τ P (rotate u R) ≤ 2*C*e + (101+100*C)*δ*D
  change dist₁ τ P (rotate u R) ≤ dist₁ τ X (rotate u A) +
    δ*(D + dist₁ τ X (rotate u A)) at ht'
  linarith only [ht',hsmall,hY]

end SynchronousBinary.Tsirelson.GlobalCritical
