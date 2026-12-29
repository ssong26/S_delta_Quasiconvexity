import EDense
open Filter Topology MeasureTheory Set
noncomputable section
namespace Morrey
theorem antiCountable (f : ℝ → ℝ) {E : Set ℝ} (cE : E.Countable)
    (right : ∀ x > 1, rightUpper f x) (left : ∀ x > 1, leftLower f x)
    {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (h : ∀ x ∈ Ioo a b, x ∉ E → regularAnti f x) : f b ≤ f a := by
  classical
  obtain ⟨g,hg⟩ := Set.countable_iff_exists_injOn.mp cE
  refine le_of_forall_pos_le_add fun ε he => ?_
  -- jump budget
  let w : ℕ → ℝ := fun n => ε/2*(1/2)^n/2
  have sw : HasSum w (ε/2) := by
    have := (hasSum_geometric_two.mul_left (ε/2)).div_const 2
    convert this using 1;ring
  have wp (n) : 0 < w n := by positivity
  let J := fun y : ℝ => ∑' n, if ∃ e ∈ E, g e = n ∧ e < y then w n else 0
  have sJ (y) : Summable fun n => if ∃ e ∈ E, g e = n ∧ e < y then w n else 0 := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) sw.summable <;> split_ifs <;> simp [(wp n).le]
  have mJ {x y} (l : x ≤ y) : J x ≤ J y := by
    refine Summable.tsum_le_tsum (fun n => ?_) (sJ x) (sJ y)
    split_ifs with p q
    · exact le_rfl
    · obtain ⟨e,m,r,s⟩ := p;exact (q ⟨e,m,r,s.trans_le l⟩).elim
    · exact (wp n).le
    · exact le_rfl
  have jump {x y} (m : x ∈ E) (l : x < y) : J x+w (g x) ≤ J y := by
    have e : HasSum (fun n => if n = g x then w (g x) else 0) (w (g x)) := hasSum_ite_eq _ _
    unfold J
    rw [← e.tsum_eq,← (sJ x).tsum_add e.summable]
    refine Summable.tsum_le_tsum (fun n => ?_) ((sJ x).add e.summable) (sJ y)
    by_cases r : n = g x
    · subst r
      have a : ¬∃ e ∈ E, g e = g x ∧ e < x := by
        rintro ⟨e,me,q,s⟩
        exact s.ne (hg me m q)
      rw [if_neg a,if_pos rfl,if_pos ⟨x,m,rfl,l⟩,zero_add]
    · rw [if_neg r,add_zero]
      split_ifs with p q
      · exact le_rfl
      · obtain ⟨e,m,r,s⟩ := p;exact (q ⟨e,m,r,s.trans l⟩).elim
      · exact (wp n).le
      · exact le_rfl
  have topJ (y) : 0 ≤ J y ∧ J y ≤ ε/2 := by
    constructor
    · exact tsum_nonneg fun n => by split_ifs;exacts [(wp n).le,le_rfl]
    · rw [← sw.tsum_eq]
      exact Summable.tsum_le_tsum (fun n => by split_ifs;exacts [le_rfl,(wp n).le]) (sJ y) sw.summable
  let B := fun y => f a+ε/2+J y
  let S := {x ∈ Ioc a b | f x ≤ B x}
  have start : ∃ x ∈ Ioo a b, f x ≤ B x := by
    obtain ⟨x,p,q⟩ := ((right a ha (f a+ε/2) (by linarith)).and (Ioo_mem_nhdsGT hab)).exists
    exact ⟨x,q,by unfold B;linarith [(topJ x).1]⟩
  obtain ⟨x₀,m₀,l₀⟩ := start
  have h₀ : x₀ ∈ S := ⟨⟨m₀.1,m₀.2.le⟩,l₀⟩
  have ub : b ∈ upperBounds S := fun x hx => hx.1.2
  let z := sSup S
  have xz : x₀ ≤ z := le_csSup ⟨b,ub⟩ h₀
  have zb : z ≤ b := csSup_le ⟨x₀,h₀⟩ ub
  have az : a < z := m₀.1.trans_le xz
  have zS : z ∈ S := by
    refine ⟨⟨az,zb⟩,?_⟩
    by_contra! lt
    have ev := left z (ha.trans az) (B z) lt
    obtain ⟨l,hl,sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).mp ev
    obtain ⟨x,hx,lx⟩ := exists_lt_of_lt_csSup ⟨x₀,h₀⟩ (show l < sSup S from hl)
    rcases (le_csSup ⟨b,ub⟩ hx).eq_or_lt with e | r
    · exact lt.not_ge (by have := hx.2;rwa [show x = z from e] at this)
    · have : B z < f x := sub ⟨lx,r⟩
      exact this.not_ge (hx.2.trans (by unfold B;linarith [mJ (show x ≤ z from r.le)]))
  have done : z = b := by
    by_contra ne
    have lt := lt_of_le_of_ne zb ne
    have next : ∃ y ∈ Ioo z b, f y ≤ B y := by
      by_cases m : z ∈ E
      · obtain ⟨y,p,q⟩ := ((right z (ha.trans az) (f z+w (g z)) (by linarith [wp (g z)])).and (Ioo_mem_nhdsGT lt)).exists
        refine ⟨y,q,p.le.trans ?_⟩
        have := jump m q.1
        have := zS.2
        unfold B at this ⊢;linarith
      · obtain ⟨r,hr,q⟩ := h z ⟨az,lt⟩ m
        obtain ⟨y,p,q'⟩ := exists_between (show z < min b (z+r) from lt_min lt (by linarith))
        have u := q'.trans_le (min_le_left _ _)
        have v := q'.trans_le (min_le_right _ _)
        refine ⟨y,⟨p,u⟩,?_⟩
        have := q ⟨by linarith,by linarith⟩ ⟨by linarith,v.le⟩ p.le
        exact this.trans (zS.2.trans (by unfold B;linarith [mJ p.le]))
    obtain ⟨y,hy,l⟩ := next
    exact hy.1.not_ge (le_csSup ⟨b,ub⟩ ⟨⟨az.trans hy.1,hy.2.le⟩,l⟩)
  have := zS.2
  rw [done] at this
  unfold B at this
  linarith [(topJ b).2]
#print axioms antiCountable
