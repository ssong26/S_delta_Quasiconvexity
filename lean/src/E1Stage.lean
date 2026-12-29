import E1Class
import E1Select
open Set MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Morrey

set_option maxHeartbeats 2000000 in
theorem E1proof {u : Plane → Plane} (hs : ContDiff ℝ ∞ u)
    {a B m g r : ℝ} (HAB : a ≤ B) (ha : 1 < a) (hm : 0 < m) (hg : 0 < g) (hr : 0 < r)
    (N1 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      g ≤ X (jacobian u p)-|Y (jacobian u p)|)
    (N2 : ∀ c ∈ Icc a B, ∀ p, |X (jacobian u p)-c| < r →
      m ≤ ‖fderiv ℝ (fun x => X (jacobian u x)) p‖) :
    let f := fun x => X (jacobian u x)
    let near := closest8 f
    ∀ᶠ C : ℝ in atTop, ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
    ∀ C₀ > (0:ℝ), ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ᶠ β in 𝓝[>] (0:ℝ),
    ∀ c ∈ Icc a B, ∀ K, allowed u c K → (∀ p ∈ K, f p ≤ c) →
    ∀ ε ∈ Ioo (0:ℝ) 1,
    let U := drop8 u c ε β K
    let A := high8 u c ε β γ K
    let T := tang8 u c ε β γ Λ K (alpha8 u) (near c)
    let Z := thin8 u c ε C₀
    ∃ (raw : Plane → Plane) (side : Plane → Bool) (axis : Plane → Plane)
      (P : ℕ → ℕ → Set (Plane × Plane)) (I : ℕ → Finset Plane),
      let π := fun p => if gap8 u c p ≤ C₀*Real.sqrt ε then near c p else raw p
      (∀ i, (↑(I i) : Set Plane).PairwiseDisjoint (fun e => closedBall e (η*Real.sqrt (dy8 i)/2))) ∧
      (∀ i j, IsSigmaCompact (P i j)) ∧
      (∀ i j o, IsSigmaCompact {s | (i,j) ∈ hits8 P π side o s}) ∧
      (∀ p ∈ (U \ (A ∪ T)) \ Z, ∃ i j q, (p,q) ∈ P i j) ∧
      ∀ i j, ∀ z ∈ P i j, let p := z.1; let s := π p
        z ∈ class8 u c ε β γ C₀ Λ K (alpha8 u) (near c) i j ∧
        axis p ∈ I i ∧ ‖axis p‖ = 1 ∧ dist (axis p) (rayDir p z.2) ≤ η*Real.sqrt (dy8 i) ∧
        projection8 (axis p) (side p) p s ∧ s ∈ band8 u c ∧
        m*alpha8 u s ≤ psi8 u s ∧ psi8 u s ≤ C*alpha8 u s ∧
        |gap8 u c p-psi8 u s*dist p s| ≤ psi8 u s*dist p s/10 ∧
        dist p s ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p s ≤ C*alpha8 u s/Λ^2 ∧
        Λ*Real.sqrt (dy8 i)/2 ≤ alpha8 u s := by
  intro f near
  obtain ⟨L,hL,lip⟩ := alphaLip8 hs ha hm hg hr N1 N2
  filter_upwards [pointClass8 hs HAB ha hm hg hr N1 N2,
    eventually_ge_atTop (Real.sqrt (12/g)),eventually_gt_atTop (0:ℝ)] with C g₁ big cp
  have big' : 12 ≤ g*C^2 := by
    rw [mul_comm]
    exact (div_le_iff₀ hg).mp (Real.sqrt_le_iff.mp big).2
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with η hη
  obtain ⟨I,net⟩ := nets8 hη.1
  filter_upwards [g₁] with Λ point
  obtain ⟨δ,hδ,pt⟩ := point
  intro C₀ pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (δ^2/2) 1 by positivity)] with γ g₂
  filter_upwards [Ioo_mem_nhdsGT hr] with β lb
  intro c hc K hk reg ε he U A T Z
  have ec : ε < c := by linarith [he.2,hc.1]
  have co : ContinuousOn (alpha8 u) (band8 u c) := by
    have w : LipschitzOnWith ⟨L,hL⟩ (alpha8 u) (band8 u c) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x i y j
      rw [Real.dist_eq,abs_le]
      have v := lip c hc y j x i
      rw [dist_comm] at v
      change -(L*dist x y) ≤ _ ∧ _ ≤ L*dist x y
      constructor <;> linarith [lip c hc x i y j]
    exact w.continuousOn
  let H := candidates8 u K c ε β γ C₀ Λ η
  have geo (p q : Plane) (i : ℕ) (e : Plane) (v : e ∈ I i)
      (z : (p,q) ∈ pairs8 u c ε β K) (out : p ∉ Z)
      (b : tilt u c p q ∈ bin8 i) (lt : tilt u c p q < γ)
      (d : dist e (rayDir p q) ≤ η*Real.sqrt (dy8 i)) :
      (p ∈ above8 u c (Λ*Real.sqrt (dy8 i)) ↔ Λ*Real.sqrt (dy8 i) < alpha8 u (near c p)) ∧
      (Λ*Real.sqrt (dy8 i) < alpha8 u (near c p) →
      ∃ (s : Plane) (o : Bool), s ∈ band8 u c ∧ projection8 e o p s ∧ dist p s ≤ Real.sqrt (dy8 i) ∧
        m*alpha8 u s ≤ psi8 u s ∧ psi8 u s ≤ C*alpha8 u s ∧
        |gap8 u c p-psi8 u s*dist p s| ≤ psi8 u s*dist p s/10 ∧
        dist p s ≤ C*Real.sqrt (dy8 i)/Λ ∧ dist p s ≤ C*alpha8 u s/Λ^2 ∧
        Λ*Real.sqrt (dy8 i)/2 ≤ alpha8 u s ∧
        ∀ y ∈ band8 u c, ∀ o', projection8 e o' p y → dist p y ≤ Real.sqrt (dy8 i) → y = s) := by
    have gp : 0 < dy8 i := by unfold dy8;positivity
    have small : Real.sqrt (dy8 i) < δ := by
      have j := b.1
      unfold dy8 at j
      rw [pow_succ] at j
      rw [Real.sqrt_lt gp.le hδ.le]
      unfold dy8;linarith [(lt_min_iff.mp g₂.2).1]
    have b₁ : f p < c := by
      have w : C₀*Real.sqrt ε < c-f p := lt_of_not_ge out
      linarith [show 0 < C₀*Real.sqrt ε by have := he.1;positivity]
    have upper := (gapTilt8 ec (p,q) z).trans b.2
    have t := pt c hc p z.1.2 _ ⟨by positivity,small⟩ b₁
      (by rw [Real.sq_sqrt gp.le];exact upper)
    refine ⟨t.1,fun l => ?_⟩
    have j : c-β < X (jacobian u p) := lt_of_not_ge z.1.1.2
    have n := N1 c hc p (by unfold f at b₁;rw [abs_lt];constructor <;> linarith [lb.2])
    obtain ⟨x,y,hx,hy,sat,close⟩ := B2proof hs ec hg big' cp.le reg (p,q) z n
    have xp : 0 < X (jacobian u p) := by linarith [abs_nonneg (Y (jacobian u p))]
    have top : ‖fderiv ℝ u p x‖ = f p := by
      change fderiv ℝ u p x = X (jacobian u p) • y at sat
      rw [sat,norm_smul,hy,mul_one,Real.norm_eq_abs,abs_of_pos xp]
    refine t.2 l x e hx top ((net i).1 e v) ?_
    have a := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt b.2) cp.le
    have h := mul_le_mul_of_nonneg_right hη.2.le (Real.sqrt_nonneg (dy8 i))
    dsimp only at close
    linarith [dist_triangle_right e x (rayDir p q),
      dist_nonneg (x := y) (y := rayDir (u p) (u q))]
  have single : ∀ i j, ∀ e ∈ I i, ∀ o, ∀ x ∈ H i j e o, ∀ y ∈ H i j e o,
      base8 x = base8 y → x.2 = y.2 := by
    intro i j e v o x a y b eq
    obtain ⟨⟨z,w,line,r,out,_,m⟩,l,h,k,d⟩ := a
    have t := geo _ _ i e v z out ⟨h,l⟩ k d
    obtain ⟨s,_,_,_,_,_,_,_,_,_,_,uniq⟩ := t.2 (t.1.mp m)
    have u := uniq _ w o line r
    change x.1.1 = y.1.1 at eq
    rw [u]
    exact (uniq _ b.1.2.1 o (eq.symm ▸ b.1.2.2.1) (eq.symm ▸ b.1.2.2.2.1)).symm
  have cov : ∀ p ∈ (U \ (A ∪ T)) \ Z, ∃ i j, ∃ e ∈ I i, ∃ o q s, ((p,q),s) ∈ H i j e o := by
    intro p l
    have pk : p ∈ K := l.1.1.1.1.1
    have ex : ∃ q ∈ K, (c-ε)*dist p q < dist (u p) (u q) := by
      by_contra! h;exact l.1.1.1.1.2 ⟨pk,h⟩
    obtain ⟨q,m,y⟩ := ex
    have z : (p,q) ∈ pairs8 u c ε β K := ⟨l.1.1,m,by change slack u c p q < ε*dist p q;unfold slack;linarith⟩
    have v : tilt u c p q < γ := lt_of_not_ge fun w => l.1.2 (Or.inl ⟨q,z,w⟩)
    have pp : 0 < gap8 u c p := lt_trans (by have := he.1;positivity :
      0 < C₀*Real.sqrt ε) (lt_of_not_ge l.2)
    have a : gap8 u c p ≤ tilt u c p q := gapTilt8 ec (p,q) z
    have t := v.trans (lt_min_iff.mp g₂.2).2
    obtain ⟨i,b⟩ := binExists8 (pp.trans_le a) t.le
    obtain ⟨j,w⟩ := binExists8 pp (a.trans t.le)
    obtain ⟨e,h,d⟩ := (net i).2.2.2 _ (rayUnit (pair8Nonzero ec z).1)
    have g := geo p q i e h z l.2 b v d
    have al : Λ*Real.sqrt (dy8 i) < alpha8 u (near c p) :=
      lt_of_not_ge fun r => l.1.2 (Or.inr ⟨q,z,v,i,b,r⟩)
    obtain ⟨s,o,k,j₁,j₂,_⟩ := g.2 al
    exact ⟨i,j,e,h,o,q,s,⟨z,k,j₁,j₂,l.2,w,g.1.mpr al⟩,b.2,b.1,v,d⟩
  obtain ⟨raw,side,axis,P,ps,hits,cover,sel⟩ := assemble8 I (fun i => (net i).2.1) H _
    (candidatesSigma8 hs hk.1 ec co β γ C₀ Λ η) single cov
  let π := fun p => if gap8 u c p ≤ C₀*Real.sqrt ε then near c p else raw p
  have eq (i j) (z) (m : z ∈ P i j) : π z.1 = raw z.1 :=
    ite_eq_right (sel i j z m).2.1.2.2.2.2.1
  refine ⟨raw,side,axis,P,I,fun i => (net i).2.2.1,ps,?_,cover,?_⟩
  · intro i j o
    have e : {s | (i,j) ∈ hits8 P π side o s} = {s | (i,j) ∈ hits8 P raw side o s} := by
      ext s
      constructor <;> rintro ⟨z,m,w,t⟩
      · exact ⟨z,m,(eq i j z m).symm.trans w,t⟩
      · exact ⟨z,m,(eq i j z m).trans w,t⟩
    exact e.symm ▸ hits i j o
  · intro i j z m
    obtain ⟨h,⟨zz,w,line,r,out,gap,b⟩,l,a,k,d⟩ := sel i j z m
    have t := geo _ _ i _ h zz out ⟨a,l⟩ k d
    have v := t.1.mp b
    obtain ⟨s,_,_,_,_,y₁,y₂,y₃,y₄,y₅,y₆,uniq⟩ := t.2 v
    have e : π z.1 = s := (eq i j z m).trans (uniq _ w _ line r)
    dsimp only
    generalize hx : (if gap8 u c z.1 ≤ C₀ * Real.sqrt ε then near c z.1 else raw z.1) = X₁
    change π z.1 = X₁ at hx
    rw [← hx]
    refine ⟨⟨zz,out,k,⟨a,l⟩,gap,v⟩,h,(net i).1 _ h,d,?_,?_,?_⟩
    · rw [eq i j z m];exact line
    · rw [eq i j z m];exact w
    · rw [e];exact ⟨y₁,y₂,y₃,y₄,y₅,y₆⟩
#print axioms E1proof
