import SynchronousBinary.Tsirelson.EmbeddingOrientation
import SynchronousBinary.Tsirelson.EmbeddingCompression

/-! §17. Compress the complex trace representation to its support. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

namespace SynchronousBinary.Tsirelson
open Filter MatrixAnalysis Corners SpectralTest
open _root_.SynchronousBinary.Tsirelson.Orientation

theorem Compression.Model.lift_unitaries {d : ℕ → ℕ} {hd : ∀ n, 0 < d n}
    {U : Ultrafilter ℕ} {P : MQ d U} (C : Compression.Model d hd U P)
    {Γ : Type*} [Monoid Γ] (V : Γ → MQ d U) (h1 : V 1 = P)
    (harr : ∀ u, Arrow P P (V u)) (hm : ∀ u v, V (u*v) = V u * V v) :
    ∃ W : Γ →* unitary (MQ C.ranks U), ∀ u, C.incl (W u).val = V u := by
  choose w hw using fun u => C.onto (V u) (by rw [(harr u).left,(harr u).right])
  have hw' (u : Γ) : w u ∈ unitary (MQ C.ranks U) := by
    constructor
    · apply C.inj
      rw [map_mul,map_star,hw,(harr u).initial,C.unit]
    · apply C.inj
      rw [map_mul,map_star,hw,(harr u).range,C.unit]
  let W : Γ →* unitary (MQ C.ranks U) := {
    toFun := fun u => ⟨w u,hw' u⟩
    map_one' := Subtype.ext (show w 1 = 1 by
      apply C.inj
      rw [hw,h1,C.unit])
    map_mul' := fun u v => Subtype.ext (show w (u*v) = w u * w v by
      apply C.inj
      rw [map_mul,hw,hw,hw,hm]) }
  exact ⟨W,hw⟩

/-- On a countable group of unitaries containing the scalar i, recover
the exact complex trace as the character of a unital representation. -/
theorem triple_unitary_representation {A Γ : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] [Monoid Γ] [Countable Γ]
    (ρ : Γ →* unitary A) (z : Γ) (hz : ∀ u, z*u=u*z)
    (hρ : (ρ z).val = Complex.I • (1 : A))
    (τ : A →ₗ[ℂ] ℂ) (hτ : τ 1 = 1) (hs : ∀ x, τ (star x) = star (τ x))
    (ha : ∀ (n : ℕ) (P : Fin n → M3 A), (∀ i, IsStarProjection (P i)) →
      MatrixApproximable (fun i j => ((∑ l, τ ((P i * P j) l l)) / 3).re)) :
    ∃ (d : ℕ → ℕ) (hd : ∀ n, 0 < d n) (W : Γ →* unitary (MQ d (hyperfilter ℕ))),
      ∀ u, matrixUltratrace d hd (hyperfilter ℕ) (W u).val = τ (ρ u).val := by
  obtain ⟨d,hd,P,V,hp,ht,h1,harr,hm,hv⟩ :=
    triple_complex_representation ρ z hz hρ τ hτ hs ha
  obtain ⟨C⟩ := Compression.corner_model hd hp (by rw [ht]; norm_num)
  obtain ⟨W,hw⟩ := C.lift_unitaries V h1 harr hm
  refine ⟨C.ranks,C.positive,W,fun u => ?_⟩
  rw [←hv u,←hw,C.trace,ht]
  ring

end SynchronousBinary.Tsirelson
