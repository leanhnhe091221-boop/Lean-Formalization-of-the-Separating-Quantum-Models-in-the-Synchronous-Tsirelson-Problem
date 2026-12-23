import SynchronousBinary.Six.Analysis.SixExteriorOrder

/-! Quotients of adjacent scalar weights need not be taken in the same
projection algebra. The outgoing zero-digit projection and the intertwining
of the two actual level operators suffice to build a contraction. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
noncomputable section
namespace SynchronousBinary.Six.Path.SiteData
open Real Finset Flow Coefficient ShortPath ClockIntegral
open scoped Real CStarAlgebra ComplexOrder Ring Classical
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (s : SiteData (1:A))
private def resolution : Resolution s.Label A := ⟨⟨s.pvm.proj,fun i=>(s.pvm.projection i).isIdempotentElem.eq,fun i j ne=>s.pvm.orth ne,s.pvm.total⟩,fun i=>(s.pvm.projection i).isSelfAdjoint⟩
def D := s.pvm.field s.x
def massRoot := s.pvm.field (fun i=>sqrt (mass (s.x i)))
def massInvRoot := s.pvm.field (fun i=>(sqrt (mass (s.x i)))⁻¹)
def loading (d : ℝ) := s.pvm.field (fun i=>sqrt (1-(d/s.x i)^2))

lemma product (v w : s.Label →ℝ) : s.pvm.field v*s.pvm.field w=s.pvm.field (fun i=>v i*w i) := (map_mul (Word.diagonal s.resolution) v w).symm
lemma root_square : s.massRoot*s.massRoot=s.pvm.field (fun i=>mass (s.x i)) := by rw [massRoot,s.product]; congr 1; funext i; exact Real.mul_self_sqrt (mass_nonneg (s.lower i) (s.upper i))
lemma root_weight (d : ℝ) : s.massRoot*s.massRoot*s.loading d=s.weight d := by rw [s.root_square,loading,s.product]; rfl
lemma root_inverse (strict : ∀ i,s.x i<1) : s.massRoot*s.massInvRoot=1 := by
  rw [massRoot,massInvRoot,s.product,show (fun i=>sqrt (mass (s.x i))*(sqrt (mass (s.x i)))⁻¹)=fun _=> (1:ℝ) by funext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (mass_strict (s.lower i) (strict i))).ne']
  exact (map_one (Word.diagonal s.resolution))
lemma commute_fields (v w : s.Label→ℝ) : Commute (s.pvm.field v) (s.pvm.field w) := by rw [Commute,SemiconjBy,s.product,s.product]; congr 1; funext i; exact mul_comm ..
lemma keep_field : s.keep=s.pvm.field (fun i=>1-s.bit i) := by
  change 1-Word.diagonal s.resolution s.bit=Word.diagonal s.resolution (1-s.bit); rw [map_sub,map_one]
lemma keep_eq (zeroOne : ∀ i,s.bit i=0 ∨ s.bit i=1) : IsStarProjection s.keep := by rw [s.keep_field]; exact Word.diagonal_bit s.resolution _ (fun i=>by rcases zeroOne i with h|h <;> simp [h])
lemma keep_commutes (v : s.Label→ℝ) : Commute s.keep (s.pvm.field v) := by rw [s.keep_field]; exact s.commute_fields _ _

lemma eigen_field {v : A} {r : ℝ} (ev : s.D*v=r • v) (f : ℝ→ℝ) : s.pvm.field (fun i=>f (s.x i))*v=f r • v := by
  have piece (i) : s.pvm.proj i*s.D=s.x i • s.pvm.proj i := by simpa only [star_mul,(s.pvm.field_sa s.x).star_eq,(s.pvm.projection i).isSelfAdjoint.star_eq,star_smul,star_trivial,D] using congrArg star (s.pvm.field_proj s.x i)
  have sum : (∑ i,s.pvm.proj i*v)=v := by rw [←sum_mul,s.pvm.total,one_mul]
  rw [show s.pvm.field (fun i=>f (s.x i))*v=∑ i,f (s.x i) • (s.pvm.proj i*v) by simp only [CornerPVM.field,sum_mul,smul_mul_assoc],show f r • v=∑ i,f r • (s.pvm.proj i*v) by rw [←Finset.smul_sum,sum]]; apply sum_congr rfl; intro i _
  by_cases eq : s.x i=r; · rw [eq]
  · have e : s.x i • (s.pvm.proj i*v)=r • (s.pvm.proj i*v) := by rw [←smul_mul_assoc,←piece,mul_assoc,ev,mul_smul_comm]
    have n : (s.x i-r) • (s.pvm.proj i*v)=0 := by rw [sub_smul,e,sub_self]
    rw [(smul_eq_zero.mp n).resolve_left (sub_ne_zero.mpr eq),smul_zero,smul_zero]

lemma field_bound (v : s.Label→ℝ) {D : ℝ} (d0 : 0≤D) (le : ∀ i,|v i|≤D) : ‖s.pvm.field v‖≤D := by
  have h : diagonalField s.resolution (fun i=>(v i:ℂ))=s.pvm.field v := by simp [diagonalField,CornerPVM.field,resolution,Complex.coe_smul]
  rw [←h]; apply (diagonal_contraction _ _).trans ((pi_norm_le_iff_of_nonneg d0).mpr ?_); intro i; simpa only [Complex.norm_real,Real.norm_eq_abs] using le i

/-- Edge from the previous site `s` to the incoming site `t`. The middle
factor is a contraction; the displayed equality retains both deletions. -/
theorem factored_edge (t : SiteData (1:A)) (γ r₀ d : ℝ) (g : 1≤γ) (bits : ∀ i,s.bit i=0 ∨ s.bit i=1)
    (rec : t.D=γ • s.D-r₀ • s.pvm.field s.bit) :
    ∃ b : A,‖b‖≤1 ∧ (s.keep*s.massRoot)*b*(t.keep*t.massRoot)=s.keep*t.weight d*t.keep := by
  let B := t.loading d*t.massRoot*s.keep*s.massInvRoot
  let f (i : s.Label) := if s.bit i=0 then Real.sqrt (mass (γ*s.x i))/Real.sqrt (mass (s.x i))*Real.sqrt (1-(d/(γ*s.x i))^2) else 0
  have on (i) : t.D*s.pvm.proj i=(γ*s.x i-r₀*s.bit i) • s.pvm.proj i := by rw [rec,sub_mul,smul_mul_assoc,smul_mul_assoc,D,s.pvm.field_proj,s.pvm.field_proj,smul_smul,smul_smul,sub_smul]
  have kin (i) : s.keep*s.pvm.proj i=(1-s.bit i) • s.pvm.proj i := by rw [s.keep_field,s.pvm.field_proj]
  have value (i) : B*s.pvm.proj i=f i • s.pvm.proj i := by
    have hi : s.massInvRoot*s.pvm.proj i=(Real.sqrt (mass (s.x i)))⁻¹ • s.pvm.proj i := s.pvm.field_proj ..
    have hr : t.massRoot*s.pvm.proj i=Real.sqrt (mass (γ*s.x i-r₀*s.bit i)) • s.pvm.proj i := t.eigen_field (on i) (fun x=>Real.sqrt (mass x))
    have hl : t.loading d*s.pvm.proj i=Real.sqrt (1-(d/(γ*s.x i-r₀*s.bit i))^2) • s.pvm.proj i := t.eigen_field (on i) (fun x=>Real.sqrt (1-(d/x)^2))
    simp only [B,mul_assoc,hi,mul_smul_comm,kin,hr,hl,smul_smul]
    rcases bits i with h|h
    · simp only [f,h,if_true,mul_zero,sub_zero,one_mul,div_eq_mul_inv]; congr 1; ring
    · simp [f,h]
  have id : B=s.pvm.field f := s.pvm.expand_on _ (mul_one _) _ value
  have hbound : ‖B‖≤1 := by
    rw [id]; apply s.field_bound _ zero_le_one; intro i; by_cases h : s.bit i=0
    · dsimp [f]; rw [if_pos h]; by_cases zero : s.pvm.proj i=0
      · have positive := (s.lower i); have xp := mul_pos (zero_lt_one.trans_le g) positive
        by_cases cap : γ*s.x i≤1
        · exact (edge_contraction g positive (s.upper i) cap rfl).1
        · have mass_le : mass (γ*s.x i)≤0 := by rw [mass_eq xp.ne']; have e : 1<γ*s.x i := lt_of_not_ge cap; have a := inv_le_one_of_one_le₀ e.le; linarith
          simp only [Real.sqrt_eq_zero_of_nonpos mass_le,zero_div,zero_mul,abs_zero,zero_le_one]
      · have top : γ*s.x i≤1 := by
          by_contra! bad; have eq := t.eigen_field (on i) (fun y=>if y≤1 then (1:ℝ) else 0)
          have funid : (fun j=>if t.x j≤1 then (1:ℝ) else 0)=fun _=>1 := funext (fun j=>if_pos (t.upper j))
          rw [funid,show t.pvm.field (fun _=>1)=1 from map_one (Word.diagonal t.resolution),one_mul,h,mul_zero,sub_zero,if_neg bad.not_ge,zero_smul] at eq; exact zero eq
        exact (edge_contraction g (s.lower i) (s.upper i) top rfl).1
    · simp [f,h]
  refine ⟨star B,by simpa only [norm_star] using hbound,?_⟩
  have st (u : SiteData (1:A)) : IsSelfAdjoint u.massRoot := u.pvm.field_sa _
  have si : IsSelfAdjoint s.massInvRoot := s.pvm.field_sa _; have tl : IsSelfAdjoint (t.loading d) := t.pvm.field_sa _
  have sk := (s.keep_eq bits).isSelfAdjoint.star_eq
  have ck : t.keep*t.massRoot=t.massRoot*t.keep := (t.keep_commutes _).eq
  have sh : t.loading d*t.massRoot=t.massRoot*t.loading d := (t.commute_fields _ _).eq
  let D := s.keep*s.massRoot; have sd : IsSelfAdjoint D := by change star (s.keep*s.massRoot)=_; rw [star_mul,(st _).star_eq,sk]; exact (s.keep_commutes (fun i=>sqrt (mass (s.x i)))).eq.symm
  have lower : B*D=t.loading d*t.massRoot*s.keep := by
    let v (i : s.Label) := if s.bit i=0 then Real.sqrt (mass (γ*s.x i))*Real.sqrt (1-(d/(γ*s.x i))^2) else 0
    have dcol (i) : D*s.pvm.proj i=(Real.sqrt (mass (s.x i))*(1-s.bit i)) • s.pvm.proj i := by dsimp only [D]; rw [mul_assoc,show s.massRoot*s.pvm.proj i=_ from s.pvm.field_proj (fun i=>sqrt (mass (s.x i))) i,mul_smul_comm,kin,smul_smul]
    have lhs : B*D=s.pvm.field v := by
      apply s.pvm.expand_on _ (mul_one _) _; intro i; rw [mul_assoc,dcol,mul_smul_comm,value,smul_smul]; congr 1
      rcases bits i with h|h
      · simp only [v,f,h,if_true,sub_zero,mul_one]; by_cases mass0 : mass (s.x i)=0
        · have le := mass_decay (s.lower i) g; rw [mass0] at le; rw [mass0,Real.sqrt_zero,Real.sqrt_eq_zero_of_nonpos le]; simp
        · have root0 : Real.sqrt (mass (s.x i))≠0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (mass_nonneg (s.lower i) (s.upper i)) (Ne.symm mass0))).ne'; field_simp
      · simp [v,f,h]
    rw [lhs]; symm; apply s.pvm.expand_on _ (mul_one _) _; intro i; rw [mul_assoc,kin,mul_smul_comm,mul_assoc,show t.massRoot*s.pvm.proj i=_ from t.eigen_field (on i) (fun x=>Real.sqrt (mass x)),mul_smul_comm,show t.loading d*s.pvm.proj i=_ from t.eigen_field (on i) (fun x=>Real.sqrt (1-(d/x)^2)),smul_smul,smul_smul]
    rcases bits i with h|h <;> simp [v,h]
  have e := congrArg star lower
  simp only [star_mul,sd.star_eq,sk,(st _).star_eq,tl.star_eq] at e
  change D*star B*(t.keep*t.massRoot)=_; rw [e,ck]; simp only [mul_assoc]
  rw [←mul_assoc (t.loading d) t.massRoot,sh,←mul_assoc t.massRoot (t.massRoot*t.loading d) t.keep,←mul_assoc t.massRoot t.massRoot,t.root_weight]

end SynchronousBinary.Six.Path.SiteData
