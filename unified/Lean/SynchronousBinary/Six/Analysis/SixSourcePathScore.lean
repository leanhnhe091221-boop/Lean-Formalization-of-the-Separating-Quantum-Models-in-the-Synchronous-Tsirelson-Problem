import SynchronousBinary.Six.Analysis.SixPhysicalColumns
import SynchronousBinary.Six.Analysis.SixMatrixScoreMap

/-! One tridiagonal formula for both the physical source and matrix competitor.
The normalization on an unpaired coordinate is 1/(2K−1), whereas the block
trace on the K sites is a sum, not an average. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section
namespace SynchronousBinary.Six.Front
open Finset Matrix
open scoped CStarAlgebra ComplexOrder Classical
variable {I : Type} [Fintype I] [DecidableEq I] {N M : FiniteModel}
variable (φ : Matrix (Site I) (Site I) (Coeff N) →⋆ₐ[ℂ] Coeff M)

def spot : Coeff N →⋆ₙₐ[ℂ] Coeff M where
  toFun := cell φ (.inl none) (.inl none)
  map_zero' := cell_zero ..
  map_add' _ _ := cell_add ..
  map_mul' _ _ := (cell_mul ..).symm
  map_star' _ := (cell_star ..).symm
  map_smul' c x := by simp only [cell,←Matrix.smul_single,map_smul]; rfl
lemma spot_trace (pres : ∀ z,(M.trace (φ z)).re=ampTrace N.trace z) (x : Coeff N) :
    (M.trace (spot φ x)).re=(Fintype.card (Site I):ℝ)⁻¹*(N.trace x).re := by
  let i : Site I := .inl none
  change (M.trace (φ (single i i x))).re= _; rw [pres]; change _*(∑ t,N.trace (single i i x t t)).re=_
  rw [sum_eq_single i]
  · rw [single_apply_same]
  · intro j _ ne; simp [single,Ne.symm ne]
  · simp
end SynchronousBinary.Six.Front

namespace SynchronousBinary.Six.Path
open Flow Front Finset
open scoped CStarAlgebra ComplexOrder Classical
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
variable {M : VonNeumannAlgebra V} {B : VonNeumannAlgebra V'} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d α : ℝ} {K : ℕ}
lemma mapped_coordinates (G : Geometry M σ γ r d α) (tr : ∀ a b,σ (a*b)=σ (b*a)) (ph : G.Phases (Fin K)) (orb : ∀ i,ph.q i=G.orbit i.val)
    (ψ : B.toStarSubalgebra →⋆ₙₐ[ℂ] M.toStarSubalgebra) (τ : B.toStarSubalgebra →ₗ[ℝ] ℝ) (scale : ℝ) (pres : ∀ x,G.trace (ψ x)=scale*τ x)
    (s : Fin K → SiteData (1:B.toStarSubalgebra)) (unit : ψ 1=G.m₀.root) (d0 : 0<d) (d1 : d≤1)
    (level : ∀ i,G.atRoot i.val G.D=ψ ((s i).pvm.field (s i).x)) (bit : ∀ i,G.atRoot i.val G.S.B=ψ ((s i).pvm.field (s i).bit)) (vu a b c : ℝ) :
    G.trace (G.pathPencil vu a b c)⁺=scale*positiveScore τ (pathMatrix s d vu a b c) := by
  have move {e : M.toStarSubalgebra} (h : ψ 1=e) : ∃ t : Fin K → SiteData e,
      (∀ i,(t i).pvm.field (t i).x=ψ ((s i).pvm.field (s i).x)) ∧
      (∀ i,(t i).pvm.field (t i).bit=ψ ((s i).pvm.field (s i).bit)) ∧ pathMatrix t d vu a b c=matrixMap ψ (pathMatrix s d vu a b c) := by
    subst e; exact ⟨fun i=>mapSite ψ (s i),fun i=>map_field ..,fun i=>map_field ..,matrixMap_path ..⟩
  obtain ⟨t,l,p,mat⟩ := move unit
  rw [tridiagonal_score G tr ph orb d0 d1 t (fun i=>(level i).trans (l i).symm) (fun i=>(bit i).trans (p i).symm),mat]; exact score_map ψ τ G.trace pres _ (path_selfAdjoint (IsSelfAdjoint.one _) ..)

variable {I J : Type} [Fintype I] [Fintype J]
/-- Scalar data of the path in root chronology, common to both operator models. -/
structure Chart (I J : Type) (K : ℕ) where
  side : Fin K → Prop
  x : I → J → Fin K → ℝ
  b : I → J → Fin K → ℝ
  lo : ∀ i j t,0<x i j t
  hi : ∀ i j t,x i j t≤1

namespace Chart
variable (C : Chart I J K) {A : Type*} [CStarAlgebra A] {e : A} (F : CornerPVM e I) (E : CornerPVM e J) (i₀ : I) (j₀ : J)
def sites (n : Fin K) : SiteData e := if C.side n then ⟨J,E,fun j=>C.x i₀ j n,fun j=>C.b i₀ j n,fun j=>C.lo i₀ j n,fun j=>C.hi i₀ j n⟩ else
  ⟨I,F,fun i=>C.x i j₀ n,fun i=>C.b i j₀ n,fun i=>C.lo i j₀ n,fun i=>C.hi i j₀ n⟩
lemma read_level (n : Fin K) : (C.sites F E i₀ j₀ n).pvm.field (C.sites F E i₀ j₀ n).x=if C.side n then E.field (fun j=>C.x i₀ j n) else F.field (fun i=>C.x i j₀ n) := by
  by_cases h : C.side n
  · have eq : C.sites F E i₀ j₀ n=⟨J,E,fun j=>C.x i₀ j n,fun j=>C.b i₀ j n,fun j=>C.lo i₀ j n,fun j=>C.hi i₀ j n⟩ := if_pos h
    rw [eq,if_pos h]
  · have eq : C.sites F E i₀ j₀ n=⟨I,F,fun i=>C.x i j₀ n,fun i=>C.b i j₀ n,fun i=>C.lo i j₀ n,fun i=>C.hi i j₀ n⟩ := if_neg h
    rw [eq,if_neg h]
lemma read_digit (n : Fin K) : (C.sites F E i₀ j₀ n).pvm.field (C.sites F E i₀ j₀ n).bit=if C.side n then E.field (fun j=>C.b i₀ j n) else F.field (fun i=>C.b i j₀ n) := by
  by_cases h : C.side n
  · have eq : C.sites F E i₀ j₀ n=⟨J,E,fun j=>C.x i₀ j n,fun j=>C.b i₀ j n,fun j=>C.lo i₀ j n,fun j=>C.hi i₀ j n⟩ := if_pos h
    rw [eq,if_pos h]
  · have eq : C.sites F E i₀ j₀ n=⟨I,F,fun i=>C.x i j₀ n,fun i=>C.b i j₀ n,fun i=>C.lo i j₀ n,fun i=>C.hi i j₀ n⟩ := if_neg h
    rw [eq,if_neg h]
end Chart
end SynchronousBinary.Six.Path

namespace SynchronousBinary.Six.Word.Atlas
open Front Flow SynchronousBinary.Six.Path Finset MatrixAnalysis Filter
open scoped CStarAlgebra ComplexOrder Classical
variable {m N : ℕ} {W : AlgebraicWord m N} {S T : Finset ℕ} (A : Atlas W S T) {M : ℝ} {a : ℕ} (i₀ : S) (j₀ : T)
abbrev Bounds (M : ℝ) := ∀ i j n,n≤A.K → 0<backwards (A.word i j) W.gamma (A.start i₀ j₀) n ∧ backwards (A.word i j) W.gamma (A.start i₀ j₀) n≤M

def chart (a : ℕ) (M : ℝ) (ak : a≤A.K) (mp : 0<M) (bounds : A.Bounds i₀ j₀ M) : Chart S T A.K where
  side n := position A.K a n.val<8*A.c
  x i j n := M⁻¹*backwards (A.word i j) W.gamma (A.start i₀ j₀) (position A.K a n.val+1)
  b i j n := if position A.K a n.val∈A.word i j then 1 else 0
  lo i j n := mul_pos (inv_pos.mpr mp) (bounds i j _ (position_lt ak n.isLt)).1
  hi i j n := by rw [mul_comm,←div_eq_mul_inv,div_le_one mp]; exact (bounds i j _ (position_lt ak n.isLt)).2

/-- The source in the trace inequality is the *specified* arbitrary PVM pair
in the user's coefficient model, with the actual 2K−1 trace normalization. -/
theorem source_score {B Source : FiniteModel} (F : Resolution S (Coeff B)) (E : Resolution T (Coeff B)) (g : Gluing S T W.gamma M) {d : ℝ}
    (P : Prepared B A.K W.gamma M⁻¹ d) (φ : Matrix (Site (Fin (A.K-1))) (Site (Fin (A.K-1))) (Coeff B) →⋆ₐ[ℂ] Coeff Source) (src : SourceClock φ P.π P.x P.bit W.gamma M⁻¹ d)
    (ak : a≤A.K) (mp : 0<M) (bounds : A.Bounds i₀ j₀ M) (root : (P.index none).val+1=a) (d0 : 0<d) (d1 : d≤1)
    (p : src.G.Phases (Fin A.K)) (ep : ∀ i,p.q i=src.G.orbit i.val) (pres : ∀ x,(Source.trace (φ x)).re=ampTrace B.trace x)
    (seam : g.c=8*A.c) (ys : ∀ i j n,g.Y i j n=backwards (A.word i j) W.gamma (A.start i₀ j₀) n) (bs : ∀ i j n,g.b i j n=if n∈A.word i j then 1 else 0)
    (id : ∀ o,level P.x o=g.X F E i₀ j₀ ((P.index o).val+1)) (digit : ∀ o,P.bit o=g.B F E i₀ j₀ (P.index o).val) (vu a' b c : ℝ) :
    src.G.trace (src.G.pathPencil vu a' b c)⁺=(Fintype.card (Site (Fin (A.K-1))):ℝ)⁻¹*positiveScore (realPartTrace B.trace.toLinearMap)
      (pathMatrix ((A.chart i₀ j₀ a M ak mp bounds).sites (fullPVM F) (fullPVM E) i₀ j₀) d vu a' b c) := by
  let h := A.chart i₀ j₀ a M ak mp bounds; let phys := P.physicalSite a ak
  obtain ⟨none,others,turn⟩ := P.physical_laws ak root
  have col := src.physical_columns phys none others turn
  have index (n : Fin A.K) : (P.index (phys n)).val=position A.K a n.val := congrArg Fin.val (P.index.apply_symm_apply _)
  apply Path.mapped_coordinates src.G Source.cyclic p ep (spot φ) (realPartTrace B.trace.toLinearMap) _ (spot_trace φ pres) _ src.roots.1.symm d0 d1 _ _
  · intro n; have e := (src.read_columns phys col n).1; rw [id,index] at e; rw [e,h.read_level]
    change spot φ (g.X F E i₀ j₀ (position A.K a n.val+1))=spot φ _; apply congrArg (spot φ)
    rw [Gluing.X,seam]; by_cases low : position A.K a n.val<8*A.c
    · rw [if_pos (show position A.K a n.val+1≤8*A.c from low),if_pos (show h.side n from low)]
      change (diagonal E) _=diagonal E _; congr 1; funext j; exact congrArg (M⁻¹*·) (ys i₀ j _)
    · rw [if_neg (by omega : ¬position A.K a n.val+1≤8*A.c),if_neg (show ¬h.side n from low)]
      change (diagonal F) _=diagonal F _; congr 1; funext i; exact congrArg (M⁻¹*·) (ys i j₀ _)
  · intro n; have e := (src.read_columns phys col n).2; rw [digit,index] at e; rw [e,h.read_digit]
    change spot φ (g.B F E i₀ j₀ (position A.K a n.val))=spot φ _; apply congrArg (spot φ)
    rw [Gluing.B,seam]; by_cases low : position A.K a n.val<8*A.c
    · rw [if_pos low,if_pos (show h.side n from low)]; change (diagonal E) _=diagonal E _; congr 1; funext j; exact bs i₀ j _
    · rw [if_neg low,if_neg (show ¬h.side n from low)]; change (diagonal F) _=diagonal F _; congr 1; funext i; exact bs i j₀ _
end SynchronousBinary.Six.Word.Atlas
