import SynchronousBinary.Eight.Words.CyclicWordScalarData
import SynchronousBinary.Eight.Words.BinaryWordRotation

/-! A cyclic word with its unique maximal reading at zero has the exact
normalized levels used by the interval-word construction. -/
noncomputable section
namespace SynchronousBinary.BinaryWord

theorem normalized_cyclic_scalar_data (w : List Bool) (hw : 0<w.length)
    (ht : true∈w) (hf : false∈w)
    (hmax : ∀ i : ℕ, 0 < i → i < w.length → periodicFraction (w.rotate i) < periodicFraction w) :
    let x := fun i : Fin w.length => periodicFraction (w.rotate i.val)/periodicFraction w
    let r := 1/periodicFraction w
    1<r ∧ r<2 ∧ (∀ i, 0<x i) ∧ (∀ i, x i≤1) ∧ Function.Injective x ∧
      (∀ i, x (finRotate w.length i)=2*x i-r*(if w.get i then 1 else 0)) ∧
      x ⟨0,hw⟩=1 ∧
      Function.Injective (fun n : Fin w.length => (finRotate w.length^(n:ℕ)) ⟨0,hw⟩) := by
  obtain ⟨it,hit⟩ := List.mem_iff_get.mp ht
  obtain ⟨iz,hiz⟩ := List.mem_iff_get.mp hf
  obtain ⟨r,x,i₀,hrdef,hxdef,hr,hr2,hx,hx1,hinj,hrec,h₀,hcycle⟩ :=
    primitive_cyclic_scalar_data w.length w.get (primitive_of_unique_maximum w hmax)
      ⟨iz,hiz⟩ ⟨it,hit⟩
  have hd := periodic_denominator_pos w hw
  have hn : (0:ℝ)<numeral (w.rotate i₀.val) := by
    exact_mod_cast numeral_pos _ (by simpa using ht : true∈w.rotate i₀.val)
  have hzero : i₀=(⟨0,hw⟩ : Fin w.length) := by
    apply Fin.ext
    change i₀.val=0
    by_contra hne
    have hh := hmax i₀.val (by omega) i₀.isLt
    have hle := hx1 ⟨0,hw⟩
    rw [hxdef,orbitWord_eq_rotate,orbitWord_eq_rotate] at hle
    simp only [List.rotate_zero] at hle
    have hnum := (div_le_one hn).mp hle
    simp only [periodicFraction,List.length_rotate] at hh
    exact (not_lt_of_ge hnum) ((div_lt_div_iff_of_pos_right hd).mp hh)
  subst i₀
  have hnum : (numeral w:ℝ)≠0 := ne_of_gt (by exact_mod_cast numeral_pos w ht)
  have hx_eq : x=(fun i : Fin w.length => periodicFraction (w.rotate i.val)/periodicFraction w) := by
    funext i
    rw [hxdef,orbitWord_eq_rotate,orbitWord_eq_rotate]
    simp only [List.rotate_zero,periodicFraction,List.length_rotate]
    field_simp
  have hr_eq : r=1/periodicFraction w := by
    rw [hrdef,orbitWord_eq_rotate]
    simp only [List.rotate_zero,periodicFraction]
    have hpow : 1≤(2:ℕ)^w.length := Nat.succ_le_of_lt (pow_pos (by norm_num) _)
    rw [Nat.cast_sub hpow]
    simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    field_simp
  rw [hx_eq] at hx hx1 hinj hrec h₀
  rw [hr_eq] at hr hr2 hrec
  exact ⟨hr,hr2,hx,hx1,hinj,hrec,h₀,hcycle⟩

end SynchronousBinary.BinaryWord
