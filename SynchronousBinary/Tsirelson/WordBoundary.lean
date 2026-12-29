import SynchronousBinary.Tsirelson.WordBlockMoments
import SynchronousBinary.Tsirelson.ScalarTransport

/-! From the scalar partial trace transfer on the final face to (10.4)
on arbitrary projection blocks, preserving the normalization on both sides. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
namespace SynchronousBinary.Tsirelson.Word.Force
open Finset Filter ScalarTrace MatrixAnalysis
open Six.Front.DoubleLimit (U flatU flatU_atTop)
open scoped ComplexOrder Topology
open Level
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {n : ℕ}
variable (D E : Option ι → Option ι → ℝ) (f : Option ι → ℝ)

omit [DecidableEq ι] in
lemma objective_block {A : Type*} [Ring A] [Algebra ℝ A]
    (σ : A →ₗ[ℝ] ℝ) (P : Matrix (Pos m) (Pos m) A) :
    positionObjective D E n f (lin σ P) (mat σ P) (dual σ P) =
      blockScore σ P (B D) (Cstar (D none none) E)
        (fun u => f (some u.1) + 2*phiAt D n u) := by
  simp only [positionObjective,blockScore,lin,mat,dual,sum_add_distrib,add_assoc]

variable [Fintype (low m n)] [Fintype (high m n)]
variable {η r : ℝ} {𝒞 : Model → Prop} (hn : ∀ i, 2*m i < n)

lemma objective_frame {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (σ : A →ₗ[ℝ] ℝ) (cyc : ∀ a b, σ (a*b) = σ (b*a))
    (F : Frame (labelCost m n) 1 η A) (he : σ F.e = 1)
    (hD : ∀ a b, D a b = D b a) (hE : ∀ a, E a a = 0)
    (hf : f none = 0) (hr : 0 < r) :
    cornerScore (r • σ) (F.W r) D E (fun a => r*f a) =
      r^3 * (positionConst D m n f +
        blockScore σ (Matrix.reindex (highEquiv hn).symm (highEquiv hn).symm F.Q)
          (B D) (Cstar (D none none) E) (fun u => f (some u.1) + 2*phiAt D n u)) := by
  rw [frame_position_score F hn σ D E he cyc hD hE f hf hr,← objective_block]
  have hr' : innerMom σ (topColumn F hn) =
      dual σ (Matrix.reindex (highEquiv hn).symm (highEquiv hn).symm F.Q) :=
    funext fun i => funext fun j => (traceQ F hn σ cyc i j).symm
  rw [hr']
  rfl


include hn
theorem transport_face (hD : ∀ a b, D a b = D b a) (hE : ∀ a, E a a = 0)
    (hf : f none = 0) (hr : r * (Fintype.card (low m n) + η) = 1) (rp : 0 < r)
    (face : FaceTransfer 𝒞 (labelCost m n) 1 η r D E Set.univ)
    (N : Model) (hN : 𝒞 N) (F : Frame (labelCost m n) 1 η N.A) (he : 0 < N.real F.e) :
    let ℓ := fun u : Pos m => f (some u.1) + 2*phiAt D n u
    let e := (highEquiv hn).symm
    ∃ (T : MatrixState flatU) (G : Frame (labelCost m n) 1 η T.A), T.real G.e = r ∧
      blockScore ((T.real G.e)⁻¹ • T.real) (Matrix.reindex e e G.Q)
        (B D) (Cstar (D none none) E) ℓ ≤
      blockScore ((N.real F.e)⁻¹ • N.real) (Matrix.reindex e e F.Q)
        (B D) (Cstar (D none none) E) ℓ := by
  intro ℓ e
  obtain ⟨g,hg,T,G,te,le⟩ := face N hN F he (fun a => r*f a)
  have eq : g = fun a => r*f a := funext fun a => hg _ (Set.mem_univ a)
  let σ := (N.real F.e)⁻¹ • N.real
  let τ := (T.real G.e)⁻¹ • T.real
  have hσ : σ F.e = 1 := inv_mul_cancel₀ he.ne'
  have hτ : τ G.e = 1 := inv_mul_cancel₀ (te.trans_ne rp.ne')
  have s (x y) : σ (x*y) = σ (y*x) := by
    simp only [σ,LinearMap.smul_apply,N.cyc x y]
  have t (x y) : τ (x*y) = τ (y*x) :=
    congrArg ((T.real G.e)⁻¹ * ·) (congrArg Complex.re (T.tr x y))
  have h1 : T.real = r • τ := by
    dsimp only [τ]
    rw [te,smul_inv_smul₀ rp.ne']
  have h2 : (N.real F.p)⁻¹ • N.real = r • σ := by
    dsimp only [σ]
    rw [smul_smul,F.trace_mass _ N.cyc,mul_inv,← eq_inv_of_mul_eq_one_left hr]
  rw [eq,h1,h2,objective_frame D E f hn τ t G hτ hD hE hf rp,
    objective_frame D E f hn σ s F hσ hD hE hf rp] at le
  exact ⟨T,G,te,le_of_add_le_add_left ((mul_le_mul_iff_right₀ (pow_pos rp 3)).mp le)⟩


theorem boundary_to_position (amp : HasAmplifications 𝒞) (hη : 0 < η)
    (hD : ∀ a b, D a b = D b a) (hE : ∀ a, E a a = 0)
    (hf : f none = 0) (hr : r * (Fintype.card (low m n) + η) = 1) (rp : 0 < r)
    (face : FaceTransfer 𝒞 (labelCost m n) 1 η r D E Set.univ)
    (N : Model) (hN : 𝒞 N) (P : Matrix (Pos m) (Pos m) N.A) (hp : Solution N η P) :
    ∃ (T : MatrixState U) (Q : Matrix (Pos m) (Pos m) T.A), Solution (ofMatrix T) η Q ∧
      positionObjective D E n f (lin T.real Q) (mat T.real Q) (dual T.real Q) ≤
      positionObjective D E n f (lin N.real P) (mat N.real P) (dual N.real P) := by
  let e := highEquiv hn
  let ℓ := fun u : Pos m => f (some u.1) + 2*phiAt D n u
  have hc (i : Option ι) : 0 < labelCost m n i := by
    cases i with
    | none => simp only [labelCost]; positivity
    | some i =>
      have h : (m i:ℝ) < n := by exact_mod_cast (by have := hn i; omega : m i < n)
      rw [labelCost,sub_pos,div_lt_iff₀ (by positivity)]
      linarith
  obtain ⟨L,F,φ,hL,he,tr,eq⟩ := model_frame amp hN hc zero_lt_one hη (Matrix.reindex e e P)
    (reindex_projection e P hp.1 _ hp.2)
  obtain ⟨T,G,te,le⟩ := transport_face D E f hn hD hE hf hr rp face L hL F he
  have h (i j) : Matrix.reindex e.symm e.symm F.Q i j =
      φ (Matrix.single (rootNode (labelCost m n) zero_lt_one)
        (rootNode (labelCost m n) zero_lt_one) (P i j)) := by
    change F.Q (e i) (e j) = _
    rw [eq,Matrix.reindex_apply,Matrix.submatrix_apply,e.symm_apply_apply,e.symm_apply_apply]
  have hs := single_score N L φ tr _ F.e P _ h hp.2
    (reindex_projection e.symm F.Q F.Q_projection _ F.Q_trace).2 hη
    (B D) (Cstar (D none none) E) ℓ
  obtain ⟨q,s⟩ := reindex_projection e.symm G.Q G.Q_projection _ G.Q_trace
  obtain ⟨T',Q,hQ,eqQ⟩ := matrix_score_corner T G.e G.ep (te.symm ▸ rp) _ q
    (fun i j => G.Q_corner (e i) (e j)) s (B D) (Cstar (D none none) E) ℓ
  refine ⟨T',Q,hQ,?_⟩
  rw [objective_block,objective_block]
  exact eqQ.trans_le (le.trans_eq hs)

end SynchronousBinary.Tsirelson.Word.Force
