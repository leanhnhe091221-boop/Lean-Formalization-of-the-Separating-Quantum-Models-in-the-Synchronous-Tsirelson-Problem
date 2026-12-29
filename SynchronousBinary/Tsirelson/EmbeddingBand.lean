import SynchronousBinary.Tsirelson.EmbeddingRestriction
import SynchronousBinary.Tsirelson.BandInterface
import SynchronousBinary.Tsirelson.DualReflection

/-! §15 for the restricted class. The central, cut and filler projections
all lie in the source algebra. The output is constructed in one matrix
limit, retaining the scalar-sum constraint. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace SynchronousBinary.Tsirelson.Restricted
open Band Response Topology MatrixAnalysis
open Filter (hyperfilter)
open scoped ComplexOrder CStarAlgebra

theorem face_rules : Band.FaceRules (fun _ => FaceTransfers) where
  congr := fun h => h.congr
  restrict {_ _} e {_} h := face_pull e h
  scale := fun h hc => face_scale h hc
  limit := fun h hl => face_limit h hl

variable {n m : ℕ}

theorem face_transfer_step (C : Moments (Fin 4)) (γ L η : ℝ) (b : Fin 4 → ℝ)
    (f : Fin n → ℝ) (t : System) (U : Fin n → t.2.algebra.toStarSubalgebra)
    (V : Fin m → t.2.algebra.toStarSubalgebra)
    (hu : ∀ i, IsStarProjection (U i)) (hv : ∀ i, IsStarProjection (V i))
    (hs : sumOp t + ∑ i, U i + ∑ i, V i = η • (1:t.2.algebra.toStarSubalgebra))
    (ht : FaceTransfers (block n m C γ L))
    (hfac : VonNeumannFactor.IsFactor t.2.algebra) (hta : AmplificationTest t.2.trace 5) :
    ∃ w ∈ matrixLimits, ∃ (U' : Fin n → w.2.algebra.toStarSubalgebra)
        (V' : Fin m → w.2.algebra.toStarSubalgebra),
      (∀ i, IsStarProjection (U' i)) ∧ (∀ i, IsStarProjection (V' i)) ∧
      sumOp w + ∑ i, U' i + ∑ i, V' i = η • (1:w.2.algebra.toStarSubalgebra) ∧
      interaction C b γ L f w U' ≤ interaction C b γ L f t U := by
  let r : NormalTracialRealization (momentsOf t U V) := {
    Hilbert := t.2.Hilbert
    algebra := t.2.algebra
    trace := t.2.trace
    normalized := t.2.normalized
    cyclic := t.2.cyclic
    faithful := t.2.faithful
    normal := t.2.normal
    finite := t.2.finite
    projections := join t.2.projections U V
    isProjection := join_proj t.2.isProjection hu hv
    moments := fun _ _ => rfl }
  have hsum : ScalarSum η (momentsOf t U V) := by
    refine ⟨r,?_⟩
    change ∑ i, join t.2.projections U V i = (η:ℂ) • (1:t.2.algebra.toStarSubalgebra)
    rw [join_sum,Complex.coe_smul]
    exact hs
  let l := join b f (fun _ : Fin m => 0)
  obtain ⟨p,hp,hscalar,hcost⟩ := ht η l _ hsum ⟨r,hfac,.inl hta⟩
  obtain ⟨d,hd,N,τ,F,Q,h₁,htr,hf,hn,hF,hQ,hp'⟩ :=
    matrixApproximable_normal_ultraproduct_realization p hp
  obtain ⟨P,U',V',rfl⟩ := join_surjective (n := n) (m := m) Q
  have hP (i : Fin 4) : IsStarProjection (P i) := by
    simpa only [join,Fin.append_left] using hQ (Fin.castAdd (n+m) i)
  have hU (j : Fin n) : IsStarProjection (U' j) := by
    simpa only [join,Fin.append_right,Fin.append_left] using
      hQ (Fin.natAdd 4 (Fin.castAdd m j))
  have hV (k : Fin m) : IsStarProjection (V' k) := by
    simpa only [join,Fin.append_right] using hQ (Fin.natAdd 4 (Fin.natAdd n k))
  let ρ : NormalTracialRealization p :=
    { Hilbert := MatrixTraceHilbert d hd (hyperfilter ℕ)
      algebra := N
      trace := τ
      normalized := h₁
      cyclic := htr
      faithful := hf
      normal := hn
      finite := mul_star_eq_one_of_faithful_trace τ.toLinearMap.toAddMonoidHom htr hf
      projections := join P U' V'
      isProjection := hQ
      moments := fun i j => (hp' i j).symm }
  let w : System := ⟨fun i j => (τ (P i * P j)).re,
    { Hilbert := MatrixTraceHilbert d hd (hyperfilter ℕ)
      algebra := N
      trace := τ
      normalized := h₁
      cyclic := htr
      faithful := hf
      normal := hn
      finite := ρ.finite
      projections := P
      isProjection := hP
      moments := fun _ _ => rfl }⟩
  refine ⟨w,⟨d,hd,F,hF⟩,U',V',hU,hV,?_,?_⟩
  · have heq : ∑ i, join P U' V' i = (η:ℂ) • (1:N.toStarSubalgebra) := hscalar.realization ρ
    rw [join_sum,Complex.coe_smul] at heq
    exact heq
  · rw [← block_score C γ L b f t U V hu,← block_score C γ L b f w U' V' hU]
    have heq : momentsOf w U' V' = p := funext fun i => funext fun j => hp' i j
    rw [heq]
    exact hcost

/-- The central four-by-four block is accompanied by two groups of arbitrary
finite sizes. No projection variables or laws occur in the hypothesis
outside the scalar-face transfers introduced in §13. -/
def BlockTransfers (C : Moments (Fin 4)) : Prop :=
  ∀ n m : ℕ, 0 < n → 0 < m → ∀ γ L : ℝ, 0 < γ → γ < 1 → 20 < L →
    FaceTransfers (block n m C γ L)

theorem scalar_of_block_transfers {C : Moments (Fin 4)} (h : BlockTransfers C)
    (b : Fin 4 → ℝ) (t : System) (hfac : VonNeumannFactor.IsFactor t.2.algebra)
    (hta : AmplificationTest t.2.trace 5) : ScalarTransfer C b t := by
  intro n m hn hm γ L η hγ hγ' hL f U V hu hv hs
  exact face_transfer_step C γ L η b f t U V hu hv hs (h n m hn hm γ L hγ hγ' hL) hfac hta

/-- The residual obligation of Lemma 15.1 after restricting the response
forms to the selected labels is a limit of mixed coefficients. -/
theorem block_transfers_of_limits {C : Moments (Fin 4)}
    (h : MixedLimits (fun _ => FaceTransfers) C) : BlockTransfers C := by
  intro n m hn hm γ L hγ hγ' hL
  obtain ⟨A,ht,ha⟩ := h n m hn hm γ L hγ hγ' hL
  exact face_limit_off_diagonal (fun _ => L/4+1) ht ha

open Dual.Clusters

/-- Transfer of the reflection objective on each tested source factor. -/
theorem competitor (K : Moments (Fin 4)) (hK : BlockTransfers K)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (N : VonNeumannAlgebra G) (θ : N.toStarSubalgebra →ₚ[ℂ] ℂ)
    (hθ : θ 1 = 1) (cyc : ∀ a b, θ (a*b) = θ (b*a))
    (faith : ∀ a, θ (star a*a) = 0 → a = 0)
    (hn : VonNeumannProjection.NormalOnPositive N θ)
    (hfac : VonNeumannFactor.IsFactor N) (hta : AmplificationTest θ 5)
    {S : Fin 4 → N.toStarSubalgebra} (hs : Symmetries S) :
    ∃ w ∈ Band.matrixLimits, (∀ k : ℕ, (w.2.trace ((∑ i, Band.reflection w i)^k)).re =
      (θ ((∑ i, S i)^k)).re) ∧
      objective K w.2.trace (Band.reflection w) ≤ objective K θ S := by
  let P (i) := positiveProjection (S i)
  let m : Moments (Fin 4) := fun i j => (θ (P i * P j)).re
  let z : Band.System := ⟨m,{
    Hilbert := G
    algebra := N
    trace := θ
    normalized := hθ
    cyclic := cyc
    faithful := faith
    normal := hn
    finite := mul_star_eq_one_of_faithful_trace θ.toLinearMap.toAddMonoidHom cyc faith
    projections := P
    isProjection := fun i => positive_projection (hs i).1 (hs i).2
    moments := fun _ _ => rfl
  }⟩
  obtain ⟨w,hw,hlaw,_,hc⟩ := Band.proposition_15_2_of_scalar_transfer K
    (Band.cancelField K) z (scalar_of_block_transfers hK _ z hfac hta)
  have hl (k : ℕ) : (w.2.trace ((∑ i, Band.reflection w i)^k)).re =
      (z.2.trace ((∑ i, Band.reflection z i)^k)).re := by
    rw [Band.reflection_moments, Band.reflection_moments, hlaw]
  have he : Band.reflectionCost K w ≤ Band.reflectionCost K z := by
    rw [Band.reflection_cost,Band.reflection_cost]
    linarith
  have href : Band.reflection z = S := funext fun i => reflection_positive (S i)
  unfold Band.reflectionCost at he
  rw [href] at he hl
  exact ⟨w,hw,hl,he⟩

end SynchronousBinary.Tsirelson.Restricted
