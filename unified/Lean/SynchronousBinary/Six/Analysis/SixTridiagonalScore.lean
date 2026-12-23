import SynchronousBinary.Six.Clocks.SixPathCoefficients

/-! The horizontal pencil as the open tridiagonal matrix. Entry (i,i+1) is
computed from the incoming level i+1. The potential return edge (K−1,0)
vanishes, independently of the return unitary. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
noncomputable section
namespace SynchronousBinary.Six.Path
open Finset Front Flow VonNeumannOrder
open scoped CStarAlgebra ComplexOrder Classical

variable {A : Type*} [CStarAlgebra A] {e : A} {K : ℕ}
def upper (w : Fin K → A) : Matrix (Fin K) (Fin K) A := fun i j=>if i.val+1=j.val then w j else 0
/-- The two-sided deletion, diagonal affine/inverse potential and signed
nearest-neighbor coefficient from the manuscript. -/
def pathMatrix (s : Fin K → SiteData e) (d vu a b c : ℝ) : Matrix (Fin K) (Fin K) A :=
  let P := Matrix.diagonal fun i=>(s i).keep
  let U := upper fun i=>(s i).weight d
  P*(Matrix.diagonal (fun i=>(s i).potential a b c)-vu • (U+star U))*P

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {M : VonNeumannAlgebra V} {σ : M.toStarSubalgebra →ₚ[ℂ] ℂ} {γ r d α : ℝ}
variable (G : Geometry M σ γ r d α)
private lemma phase_orth (ph : G.Phases (Fin K)) {i j : Fin K} (ne : i≠j) : ph.q i*ph.q j=0 := by
  have sum : (∑ t∈univ.erase i,ph.q t)=G.S.E-ph.q i := eq_sub_of_add_eq ((sum_erase_add univ ph.q (mem_univ i)).trans ph.sum)
  have le : ph.q j≤1-ph.q i := (single_le_sum (f := ph.q) (fun t _=>(ph.proj t).nonneg) (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)).trans (sum ▸ sub_le_sub_right G.S.eP.le_one _)
  have eq := ((ph.proj j).le_iff_mul_eq_right (ph.proj i).one_sub).mp le; rw [sub_mul,one_mul] at eq; exact sub_eq_self.mp eq

private lemma diag_coordinates (ph : G.Phases (Fin K)) (orb : ∀ i,ph.q i=G.orbit i.val) (z : M.toStarSubalgebra) (comm : ∀ i,Commute (ph.q i) z) :
    blocks (fun i : Fin K=>G.column i.val) z=Matrix.diagonal fun i : Fin K=>G.atRoot i.val z := by
  apply Matrix.ext; intro i j; by_cases e : i=j
  · subst j; rw [Matrix.diagonal_apply_eq]; rfl
  · rw [Matrix.diagonal_apply_ne _ e]; exact G.entry_offdiag (n := i.val) (m := j.val) (by rw [←orb,←orb]; exact phase_orth G ph e) z (orb j ▸ comm j)

private lemma mix_coordinates (ph : G.Phases (Fin K)) (orb : ∀ i,ph.q i=G.orbit i.val) (d0 : 0<d) (d1 : d≤1) (s : Fin K → SiteData G.m₀.root)
    (read : ∀ i,G.atRoot i.val G.D=(s i).pvm.field (s i).x) :
    let W := fun i : Fin K=>G.column i.val; let U := upper fun i=>(s i).weight d
    blocks W (G.mix G.yi)=U+star U := by
  let W := fun i : Fin K=>G.column i.val; let U := upper fun i=>(s i).weight d
  let Z := star G.W*G.yi*G.W₀; let D := CFC.sqrt (G.S.E-G.D^2)*G.di*G.w₀
  have gram : G.mix G.yi=Z+star Z := by simp only [Geometry.mix,gram₁,Z,star_mul,star_star,(G.yInv d0 d1).positive.isSelfAdjoint.star_eq,mul_assoc]
  have ret := G.orbit_return (by simpa only [orb] using ph.sum)
  have cc (j : Fin K) : Commute (G.orbit j.val) D := by rw [←orb]; exact G.weight_commutes (ph.proj j) (ph.le j) (ph.base j) 0 G.di (by simpa only [zero_smul,add_zero] using G.dInv d0 d1)
  have zblocks : blocks W Z=U := by
    apply Matrix.ext; intro i j; change G.entry i.val j.val Z=(if i.val+1=j.val then _ else _)
    have h := G.mixed_entry (n := i.val) (m := j.val) d0 d1 0 (i := G.di) (j := G.yi) (by simpa using G.dInv d0 d1) (by simpa using G.yInv d0 d1)
    change G.entry i.val j.val Z=G.entry (i.val+1) j.val D at h; rw [h]; split_ifs with next
    · rw [next]; exact (coeff_columns G d0 d1 j.val (orb j ▸ ph.base j) (s j) (read j) 0 0 0).2
    · by_cases inside : i.val+1<K
      · let l : Fin K := ⟨i.val+1,inside⟩; have ne : l≠j := fun eq=>next (congrArg Fin.val eq)
        have ort := phase_orth G ph ne; rw [orb,orb] at ort; exact G.entry_offdiag ort D (cc j)
      · have last : i.val+1=K := by omega
        rw [last]
        by_cases zero : j.val=0
        · let f := G.m₀.root
          have unit : G.S.E*f=f := (G.m₀.hp.le_iff_mul_eq_right G.S.eP).mp G.m₀.le
          have at1 : (G.D+(1-G.S.E))*f=(1:ℝ) • f := by rw [add_mul,sub_mul,one_mul,unit,sub_self,add_zero,one_smul]; exact G.m₀.at_one
          have lo : d • (1:M.toStarSubalgebra)≤G.D+(1-G.S.E) := by
            calc _ = d • G.S.E+d • (1-G.S.E) := by rw [←smul_add,add_sub_cancel]
                 _ ≤ _ := add_le_add G.dl (by simpa only [one_smul] using smul_le_smul_of_nonneg_right d1 G.S.eP.one_sub.nonneg)
          have dead : G.w₀*f=0 := by rw [show G.w₀*f=_ from edge_column _ f (G.dp.isSelfAdjoint.add G.S.eP.one_sub.isSelfAdjoint) d 1 d0 lo at1]; simp
          change star (G.column K)*D*G.column j.val=0; rw [zero]; change star (G.column K)*(CFC.sqrt _*G.di*G.w₀)*f=0; rw [mul_assoc,mul_assoc _ G.w₀,dead,mul_zero,mul_zero]
        · let z : Fin K := ⟨0,by omega⟩; have ne : z≠j := fun eq=>zero (congrArg Fin.val eq).symm
          have ort := phase_orth G ph ne; rw [orb,orb] at ort
          apply G.entry_offdiag _ D (cc j); rw [ret]; exact ort
  change blocks W _=U+star U; rw [gram,←zblocks,←blocks_star]; ext i j; simp only [blocks,Matrix.add_apply,mul_add,add_mul]

/-- The full positive-part trace, not just the relevant coefficients. No
periodic edge is silently inserted between site K−1 and the root. -/
theorem tridiagonal_score (tr : ∀ a b,σ (a*b)=σ (b*a)) (ph : G.Phases (Fin K)) (orb : ∀ i,ph.q i=G.orbit i.val) (d0 : 0<d) (d1 : d≤1)
    (s : Fin K → SiteData G.m₀.root) (level : ∀ i,G.atRoot i.val G.D=(s i).pvm.field (s i).x) (bit : ∀ i,G.atRoot i.val G.S.B=(s i).pvm.field (s i).bit) (vu a b c : ℝ) :
    G.trace (G.pathPencil vu a b c)⁺=positiveScore G.trace (pathMatrix s d vu a b c) := by
  let W := fun i : Fin K=>G.column i.val; let P := G.S.P; let Z := a • G.S.E+b • G.D+c • G.di; let X := G.mix G.yi
  have sum : ∑ i,W i*star (W i)=G.S.E := by simpa only [W,(G.column_spec _).2.2.2,←orb] using ph.sum
  have cyc (a b) : G.trace (a*b)=G.trace (b*a) := congrArg Complex.re (tr a b)
  have hE (i : Fin K) : G.atRoot i.val G.S.E=G.m₀.root := by change star (W i)*G.S.E*W i=_; rw [mul_assoc,(G.column_spec i.val).1]; exact (G.column_spec i.val).2.2.1
  have p : blocks W P=Matrix.diagonal fun i=>(s i).keep := by
    have comm (i : Fin K) : Commute (ph.q i) P := by
      have a : Commute (ph.q i) G.S.E := ((ph.proj i).le_iff_mul_eq_left G.S.eP).mp (ph.le i) |>.trans (((ph.proj i).le_iff_mul_eq_right G.S.eP).mp (ph.le i)).symm
      exact a.sub_right (ph.bit i)
    rw [show blocks W P=_ from diag_coordinates G ph orb P comm]; congr 1; funext i
    change star (W i)*(G.S.E-G.S.B)*W i=_; rw [mul_sub,sub_mul,show star (W i)*G.S.E*W i=_ from hE i,show star (W i)*G.S.B*W i=_ from bit i]; rfl
  have diag : blocks W Z=Matrix.diagonal fun i=>(s i).potential a b c := by
    have ci (i : Fin K) : Commute (ph.q i) G.di := by
      have l := ((ph.proj i).le_iff_mul_eq_left G.S.eP).mp (ph.le i); have e := ((ph.proj i).le_iff_mul_eq_right G.S.eP).mp (ph.le i)
      exact (rect_inverse_transport (Rect.mk e l) (ph.base i).eq (G.dInv d0 d1) (G.dInv d0 d1)).symm
    have ed (i : Fin K) : Commute (ph.q i) G.S.E := ((ph.proj i).le_iff_mul_eq_left G.S.eP).mp (ph.le i) |>.trans (((ph.proj i).le_iff_mul_eq_right G.S.eP).mp (ph.le i)).symm
    rw [show blocks W Z=_ from diag_coordinates G ph orb Z (fun i=>(((ed i).smul_right a).add_right ((ph.base i).smul_right b)).add_right ((ci i).smul_right c))]; congr 1; funext i; exact (coeff_columns G d0 d1 i.val (orb i ▸ ph.base i) (s i) (level i) a b c).1
  let h := G.pathPencil vu a b c; have selfZ : IsSelfAdjoint Z := (((IsSelfAdjoint.all _).smul G.S.eP.isSelfAdjoint).add ((IsSelfAdjoint.all _).smul G.dp.isSelfAdjoint)).add ((IsSelfAdjoint.all _).smul (G.dInv d0 d1).positive.isSelfAdjoint)
  have selfX : IsSelfAdjoint X := by change star (gram₁ G.yi G.W G.W₀)=_; simp only [gram₁,star_add,star_mul,star_star,(G.yInv d0 d1).positive.isSelfAdjoint.star_eq,mul_assoc]; rw [add_comm]; rfl
  have sa : IsSelfAdjoint h := by change star (P*(Z-vu • X)*P)=P*(Z-vu • X)*P; simp only [star_mul,show star P=P from G.S.pP.isSelfAdjoint.star_eq,(selfZ.sub ((IsSelfAdjoint.all vu).smul selfX)).star_eq,mul_assoc]
  have fix : h*G.S.E=h := by change (P*(Z-vu • X)*P)*_=_; rw [mul_assoc,G.S.pe]; rfl
  rw [score_blocks G.trace cyc W G.S.eP sum h sa fix]; apply congrArg (positiveScore G.trace)
  have mid : blocks W (Z-vu • X)=Matrix.diagonal (fun i=>(s i).potential a b c)-vu • (upper (fun i=>(s i).weight d)+star (upper (fun i=>(s i).weight d))) := by
    have sm : blocks W (vu • X)=vu • blocks W X := by ext i j; simp only [blocks,mul_smul_comm,smul_mul_assoc,Matrix.smul_apply]
    rw [blocks_sub,sm,diag,show blocks W X=_ from mix_coordinates G ph orb d0 d1 s level]
  change blocks W (P*(Z-vu • X)*P)=_; rw [pathMatrix,←p,←mid,blocks_mul W sum,blocks_mul W sum,G.S.pe,mul_assoc _ G.S.E P,G.S.ep]
end SynchronousBinary.Six.Path
