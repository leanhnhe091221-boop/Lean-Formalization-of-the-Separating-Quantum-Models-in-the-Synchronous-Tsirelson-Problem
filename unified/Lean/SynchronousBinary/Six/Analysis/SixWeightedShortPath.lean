import SynchronousBinary.Six.Analysis.SixFactoredEdge

/-! The short-path order bound applied to the exact weighted, two-sided
matrix. Its hypotheses are just the binary digit and affine level recursion;
there is no invertibility assumption on any site mass. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SynchronousBinary.Six.Path.ShortPath
open Real Finset Matrix BlockTrace Coefficient
open scoped Real CStarAlgebra ComplexOrder MatrixOrder Classical
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {m : ℕ}

lemma diagonal_upper (p q b : Fin m→A) : Matrix.diagonal p*upper b*Matrix.diagonal q=fun i j=>if i.val+1=j.val then p i*b j*q j else 0 := by
  apply Matrix.ext; intro i j; rw [Matrix.mul_diagonal,Matrix.diagonal_mul]; dsimp only [upper]; split_ifs <;> simp

/-- Exact zero contribution outside the selected holes. A whole-component
comparison is proved, not entrywise positivity of a noncommuting pencil. -/
theorem weighted_short (s : Fin m→SiteData (1:A)) {γ r₀ d θ : ℝ} (g : 1≤γ) (zeroOne : ∀ n i,(s n).bit i=0 ∨ (s n).bit i=1)
    (step : ∀ i j : Fin m,i.val+1=j.val → (s j).D=γ • (s i).D-r₀ • (s i).pvm.field (s i).bit)
    (t0 : 0≤θ) (tπ : θ≤π/8) (short : m≤7) : (block (weighted s d θ))⁺=0 := by
  let p := fun i=>(s i).keep; let D := fun i=>p i*(s i).massRoot
  have pp (i) : p i*p i=p i := ((s i).keep_eq (zeroOne i)).isIdempotentElem.eq
  have psa (i) : IsSelfAdjoint (p i) := ((s i).keep_eq (zeroOne i)).isSelfAdjoint
  have rs (i) : IsSelfAdjoint ((s i).massRoot) := (s i).pvm.field_sa _
  have comm (i) : p i*(s i).massRoot=(s i).massRoot*p i := ((s i).keep_commutes _).eq
  have ds (i) : IsSelfAdjoint (D i) := by change star (p i*(s i).massRoot)=_; rw [star_mul,(psa i).star_eq,(rs i).star_eq]; exact (comm i).symm
  have fac (j : Fin m) : ∃ b : A,‖b‖≤1 ∧ ∀ i : Fin m,i.val+1=j.val → D i*b*D j=p i*(s j).weight d*p j := by
    by_cases z : j.val=0
    · exact ⟨0,by simp,fun i ij=>by omega⟩
    · let i : Fin m := ⟨j.val-1,by omega⟩; have eq : i.val+1=j.val := by dsimp [i]; omega
      obtain ⟨b,h,e⟩ := (s i).factored_edge (s j) γ r₀ d g (zeroOne i) (step i j eq)
      exact ⟨b,h,fun a ha=>by rw [show a=i from Fin.ext (by omega)]; exact e⟩
  choose b hb re using fac
  let P := Matrix.diagonal p; let L := Matrix.diagonal D; let U := upper (fun i=>(s i).weight d); let T := upper b
  have selfD (f : Fin m→A) (sa : ∀ i,IsSelfAdjoint (f i)) : star (Matrix.diagonal f)=Matrix.diagonal f := by rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]; congr 1; funext i; exact (sa i).star_eq
  have e : L*T*L=P*U*P := by rw [show L*T*L=_ from diagonal_upper D D b,show P*U*P=_ from diagonal_upper p p (fun i=>(s i).weight d)]; apply Matrix.ext; intro i j; split_ifs with ij; exact re j i ij; rfl
  have se := congrArg star e; simp only [star_mul,show star L=L from selfD _ ds,show star P=P from selfD _ psa] at se
  change L*(star T*L)=P*(star U*P) at se; simp only [←mul_assoc] at se
  have E : L*(T+star T)*L=P*(U+star U)*P := by rw [mul_add,add_mul,e,se,←add_mul,←mul_add]
  let M := Matrix.diagonal (fun i=>(s i).pvm.field (fun j=>mass ((s i).x j)))
  have diag : L*L=P*M*P := by
    dsimp only [L,P,M]; simp only [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    rw [←(s i).root_square]; change (p i*(s i).massRoot)*(p i*(s i).massRoot)=_; rw [show (p i*(s i).massRoot)*(p i*(s i).massRoot)=(p i*(s i).massRoot)*((s i).massRoot*p i) from congrArg (_*·) (comm i)]; simp only [mul_assoc]
  have total : weighted s d θ=L*((T+star T)-(2*cos θ) • (1:Matrix (Fin m) (Fin m) A))*L := by
    rw [weighted_formula]; change P*((-2*cos θ) • M+(U+star U))*P=_
    rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,diag,←E,neg_mul,neg_smul]; abel
  rw [total]; exact short_positive_zero b D hb ds t0 tπ short

end SynchronousBinary.Six.Path.ShortPath
