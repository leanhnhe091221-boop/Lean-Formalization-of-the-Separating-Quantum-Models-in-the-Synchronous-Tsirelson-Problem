import SynchronousBinary.Tsirelson.LocalChartExpansion
import SynchronousBinary.Tsirelson.ContrastInverse

/-! §16.3. The two uniform physical charts required for spectral transfer.
Both the source and the target use the same tracially amplified quadratic form. -/

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Dual.Clusters
open scoped ComplexOrder CStarAlgebra
open AppendixB SynchronousBinary.Tsirelson.Physical

variable {V : Type} [CStarAlgebra V] {E : Ix → Ix → V}

open Matrix

theorem physical_charts (K : Moments (Fin 4)) (hK : ∀ i j, K i j = K j i)
    (p : Rank) (κ : Ix → ℝ) (U : Mat5) (hU : Uᵀ * U = 1)
    (hs : ∀ i, Commute (chartResidual K (fun j => Uᵀ * Band.sPhys 2 j * U)
      (diagonal (fun i => κ (p i))) i) (Uᵀ * Band.sPhys 2 i * U)) :
    Charts K p κ (chartForm K (fun j => Uᵀ * Band.sPhys 2 j * U)
      (diagonal (fun i => κ (p i))) (velR (n:=2) U hU)) := by
  intro R hR
  obtain ⟨H₁,ε₁,hH₁,hε₁,hf⟩ := chart_forward U hU
  obtain ⟨H₂,ε₂,hH₂,hε₂,hg⟩ := chart_inverse U hU
  obtain ⟨c,C,he⟩ := chart_expansion K hK p κ U hU hs R (max H₁ H₂) hR
    (hH₁.trans_le (le_max_left _ _))
  refine ⟨c,C,min 1 (min ε₁ ε₂ / R), by positivity,?_⟩
  intro B _ _ _ θ hθ cyc _faith t ht hε
  let : Nontrivial B := ⟨1,0,fun e => one_ne_zero (α := ℂ)
    (hθ.symm.trans ((congrArg θ e).trans (map_zero θ)))⟩
  have ht₁ := (lt_min_iff.mp hε).1.le
  have hr : t * R < min ε₁ ε₂ := (lt_div_iff₀ hR).mp (lt_min_iff.mp hε).2
  constructor
  · intro E hE X hx hX h0
    obtain ⟨d⟩ := Coords.exists_of_units hE
    have hsmall : t * ‖X‖ < ε₁ :=
      (mul_le_mul_of_nonneg_left hX ht.le).trans_lt (lt_min_iff.mp hr).1
    obtain ⟨S,hS,hSum,hv⟩ := hf d X hx h0 t ht hsmall
    refine ⟨S,hS,hSum,he d θ hθ cyc S X t ht ht₁ hX hS hSum ?_⟩
    exact fun i => (hv i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro S hS Y hy hY hSum
    have hsmall : t * ‖Y‖ < ε₂ :=
      (mul_le_mul_of_nonneg_left hY ht.le).trans_lt (lt_min_iff.mp hr).2
    obtain ⟨E,d,X,T,hx,hX,h0,hm,ho,hT,hSum',hv⟩ := hg θ cyc S hS Y hy t ht hsmall hSum
    refine ⟨E,X,d.hE,hx,h0,hm,?_⟩
    unfold Expansion
    rw [ho K]
    apply he d θ hθ cyc T X t ht ht₁ (hX.trans hY) hT hSum'
    exact fun i => (hv i).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

end SynchronousBinary.Tsirelson.Dual.Clusters
