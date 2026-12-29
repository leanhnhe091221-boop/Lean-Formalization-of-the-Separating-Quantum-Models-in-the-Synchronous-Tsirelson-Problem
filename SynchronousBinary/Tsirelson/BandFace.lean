import SynchronousBinary.Tsirelson.BandLaw
import SynchronousBinary.Tsirelson.Response

/-! §§13–15. Assemble the four central, cut, and end groups as a single
finite moment problem. Only the off-diagonal limits are needed. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SynchronousBinary.Tsirelson.Band
open MatrixAnalysis Filter Topology Response
open scoped ComplexOrder CStarAlgebra

variable {n m : ℕ}

abbrev slots (n m : ℕ) := 4 + (n+m)

def join {A : Type*} (P : Fin 4 → A) (U : Fin n → A) (V : Fin m → A) :=
  Fin.append P (Fin.append U V)

theorem join_sum {A : Type*} [AddCommMonoid A] (P : Fin 4 → A) (U : Fin n → A)
    (V : Fin m → A) :
    ∑ i, join P U V i = (∑ i, P i) + (∑ i, U i) + ∑ i, V i := by
  simp only [join,Fin.sum_univ_add,Fin.append_left,Fin.append_right,add_assoc]

theorem join_proj {A : Type*} [Ring A] [StarRing A] {P : Fin 4 → A} {U : Fin n → A}
    {V : Fin m → A} (hp : ∀ i, IsStarProjection (P i)) (hu : ∀ i, IsStarProjection (U i))
    (hv : ∀ i, IsStarProjection (V i)) (j : Fin (slots n m)) :
    IsStarProjection (join P U V j) := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [join,Fin.append_left] using hp i
  · intro k
    refine Fin.addCases ?_ ?_ k
    · intro i
      simpa only [join,Fin.append_left,Fin.append_right] using hu i
    · intro i
      simpa only [join,Fin.append_right] using hv i

/-- We first place each mixed term in a single row, then symmetrize. -/
def rows (n m : ℕ) (C : Moments (Fin 4)) (γ L : ℝ) : Response.Data (slots n m) :=
  join (fun i => join (fun j => C i j + (L/4 - 1))
    (fun _ : Fin n => 0) (fun _ : Fin m => 0))
    (fun j : Fin n => join (fun _ => -(2*γ)) (fun i : Fin n => if i < j then -(2*γ) else 0)
      (fun _ : Fin m => 0)) (fun _ : Fin m => 0)

def block (n m : ℕ) (C : Moments (Fin 4)) (γ L : ℝ) : Response.Data (slots n m) :=
  fun i j => (rows n m C γ L i j + rows n m C γ L j i)/2

theorem symmetrize {d : ℕ} (R p : Response.Data d) (hp : ∀ i j, p i j = p j i) :
    quad (fun i j => (R i j + R j i)/2) p = quad R p := by
  have he : (∑ i, ∑ j, R j i * p i j) = ∑ i, ∑ j, R i j * p i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hp j i]
  simp only [quad,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,he]
  ring

def momentsOf (t : System) (U : Fin n → t.2.algebra.toStarSubalgebra)
    (V : Fin m → t.2.algebra.toStarSubalgebra) : Response.Data (slots n m) :=
  fun i j => (t.2.trace (join t.2.projections U V i * join t.2.projections U V j)).re

theorem block_score (C : Moments (Fin 4)) (γ L : ℝ) (b : Fin 4 → ℝ) (f : Fin n → ℝ)
    (t : System) (U : Fin n → t.2.algebra.toStarSubalgebra)
    (V : Fin m → t.2.algebra.toStarSubalgebra) (hu : ∀ i, IsStarProjection (U i)) :
    combined (join b f (fun _ : Fin m => 0)) (block n m C γ L) (momentsOf t U V) =
      interaction C b γ L f t U := by
  have hs (i j) : momentsOf t U V i j = momentsOf t U V j i := by
    unfold momentsOf
    rw [t.2.cyclic]
  have he (j : Fin n) : (∑ i : Fin n, (if i < j then -(2*γ) else 0) *
      (t.2.trace (U j * U i)).re) = -(2*γ)*(∑ i ∈ Finset.Iio j, (t.2.trace (U i * U j)).re) := by
    rw [Finset.mul_sum,show Finset.Iio j = Finset.univ.filter (fun i => i < j) by ext; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rw [ite_mul,zero_mul,t.2.cyclic]
  have hS : (t.2.trace (sumOp t ^ 2)).re =
      ∑ i, ∑ j, (t.2.trace (t.2.projections i * t.2.projections j)).re := by
    simp only [sumOp,sq,Finset.sum_mul_sum,map_sum,Complex.re_sum]
  have hU (j : Fin n) : (t.2.trace (U j * sumOp t)).re =
      ∑ i, (t.2.trace (U j * t.2.projections i)).re := by
    simp only [sumOp,Finset.mul_sum,map_sum,Complex.re_sum]
  unfold combined block
  rw [symmetrize _ _ hs]
  simp only [quad,lin,rows,join,momentsOf,slots,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,he,interaction,cost,
    Threshold.auxiliary,hS,hU,fun i => (t.2.isProjection i).isIdempotentElem.eq,
    fun i => (hu i).isIdempotentElem.eq]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,add_mul,← Finset.mul_sum,neg_mul,
    Finset.sum_neg_distrib]
  ring


theorem join_surjective {A : Type*} (Q : Fin (slots n m) → A) :
    ∃ (P : Fin 4 → A) (U : Fin n → A) (V : Fin m → A), Q = join P U V := by
  refine ⟨fun i => Q (Fin.castAdd (n+m) i),
    fun j => Q (Fin.natAdd 4 (Fin.castAdd m j)),
    fun k => Q (Fin.natAdd 4 (Fin.natAdd n k)),?_⟩
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [join,Fin.append_left]
  · intro j
    refine Fin.addCases ?_ ?_ j <;> intro k <;>
      simp only [join,Fin.append_right,Fin.append_left]

theorem face_transfer_step (C : Moments (Fin 4)) (γ L η : ℝ) (b : Fin 4 → ℝ)
    (f : Fin n → ℝ) (t : System) (U : Fin n → t.2.algebra.toStarSubalgebra)
    (V : Fin m → t.2.algebra.toStarSubalgebra)
    (hu : ∀ i, IsStarProjection (U i)) (hv : ∀ i, IsStarProjection (V i))
    (hs : sumOp t + ∑ i, U i + ∑ i, V i = η • (1:t.2.algebra.toStarSubalgebra))
    (ht : FaceTransfers (block n m C γ L)) :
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
  obtain ⟨p,hp,hscalar,hcost⟩ := ht η l _ hsum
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
    (b : Fin 4 → ℝ) (t : System) : ScalarTransfer C b t := by
  intro n m hn hm γ L η hγ hγ' hL f U V hu hv hs
  exact face_transfer_step C γ L η b f t U V hu hv hs (h n m hn hm γ L hγ hγ' hL)

theorem four_of_block_transfers {C : Moments (Fin 4)} (h : BlockTransfers C)
    (b : Fin 4 → ℝ) (t : System) :
    ∃ w ∈ matrixLimits, law w = law t ∧
      (∀ k : ℕ, (w.2.trace (sumOp w ^ k)).re = (t.2.trace (sumOp t ^ k)).re) ∧
      cost C b w ≤ cost C b t :=
  proposition_15_2_of_scalar_transfer C b t (scalar_of_block_transfers h b t)


variable {d : ℕ}

/-- Diagonal terms are linear on projection tuples. -/
theorem face_diagonal {A B : Response.Data d} (ht : FaceTransfers A)
    (h : ∀ i j, i ≠ j → A i j = B i j) : FaceTransfers B := by
  intro η l m hm
  let v i := l i + B i i - A i i
  have he (p : Response.Data d) : quad B p + lin l p = quad A p + lin v p := by
    simp only [quad,lin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ (fun j => B i j * p i j) (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j => A i j * p i j) (Finset.mem_univ i)]
    have hx : (∑ j ∈ Finset.univ.erase i, B i j * p i j) =
        ∑ j ∈ Finset.univ.erase i, A i j * p i j :=
      Finset.sum_congr rfl fun j hj => by rw [h i j (Finset.ne_of_mem_erase hj).symm]
    rw [hx]
    unfold v
    ring
  obtain ⟨p,hp,hp',hc⟩ := ht η v m hm
  exact ⟨p,hp,hp',by rw [he,he]; exact hc⟩

theorem face_limit {A : ℕ → Response.Data d} {M : Response.Data d}
    (ht : ∀ k, FaceTransfers (A k)) (ha : Tendsto A atTop (𝓝 M)) : FaceTransfers M := by
  intro η l p hp
  choose q hq hs hc using fun k => ht k η l p hp
  have hk : IsCompact {q : Response.Data d | MatrixApproximable q} := matrixApproximable_isCompact
  obtain ⟨u,hu,φ,hφ,hlim⟩ := hk.tendsto_subseq (x := q) hq
  have hD : u ∈ D d :=
    (binary_commuting_iff u).mp (Cqa_sub_Cqc d ((binary_approx_iff u).mpr hu))
  refine ⟨u,hu,(loss_zero_iff η hD).mp ?_,?_⟩
  · have hcont : Continuous (loss η (d := d)) := by unfold loss; fun_prop
    refine tendsto_nhds_unique ((hcont.tendsto _).comp hlim)
      (tendsto_const_nhds.congr' (.of_forall fun k => ?_))
    exact ((loss_zero_iff η (show q (φ k) ∈ D d from ⟨(hs (φ k)).choose⟩)).mpr
      (hs (φ k))).symm
  · have hA := ha.comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto' (combined_limit l hA hlim)
      (combined_limit l hA (tendsto_const_nhds (x := p))) (fun k => hc (φ k))

/-- Off-diagonal limits modulo a common scalar shift suffice. The shift
is removed before the limit, so it need not be bounded. -/
theorem face_limit_off_diagonal {A : ℕ → Response.Data d} {M : Response.Data d}
    (c : ℕ → ℝ) (ht : ∀ k, FaceTransfers (A k))
    (ha : ∀ i j, i ≠ j → Tendsto (fun k => A k i j - c k) atTop (𝓝 (M i j))) :
    FaceTransfers M := by
  let B := fun k i j => if i = j then M i i else A k i j - c k
  apply face_limit (A := B)
  · intro k
    have hf : FaceTransfers (fun i j => A k i j - c k) :=
      (ht k).congr (fun i j => by ring)
    exact face_diagonal hf (fun i j hij => by simp [B,hij])
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases h : i = j
    · subst j
      simp [B]
    · simpa [B,h] using ha i j h

/-- The residual obligation of Lemma 15.1 after restricting the response
forms to the selected labels is a limit of mixed coefficients. -/
theorem block_transfers_of_limits {C : Moments (Fin 4)}
    (h : ∀ n m : ℕ, 0 < n → 0 < m → ∀ γ L : ℝ, 0 < γ → γ < 1 → 20 < L →
      ∃ (A : ℕ → Response.Data (slots n m)), (∀ k, FaceTransfers (A k)) ∧
        ∀ i j, i ≠ j → Tendsto (fun k => A k i j - (L/4+1)) atTop
          (𝓝 (block n m C γ L i j))) : BlockTransfers C := by
  intro n m hn hm γ L hγ hγ' hL
  obtain ⟨A,ht,ha⟩ := h n m hn hm γ L hγ hγ' hL
  exact face_limit_off_diagonal (fun _ => L/4+1) ht ha

end SynchronousBinary.Tsirelson.Band

