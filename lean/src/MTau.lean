import MLength
import MTwoSide
import KPatch
import KTurn
import KLock
import JRatio
import GammaTau
import KSelect
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey
notation "F[" u "]" => (fun x => X (jacobian u x))

/-- the top stretch direction pointing out of the high side -/
def tauOut (u : Plane → Plane) (s : Plane) : Plane := by
  classical
  exact if h : ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u s t‖ = X (jacobian u s) ∧ fderiv ℝ F[u] s t < 0
    then h.choose else 0

structure Curve (u : Plane → Plane) (K S : Set Plane) (c : ℝ) : Prop where
  hs : ContDiff ℝ ∞ u
  hc : 1 < c
  hk : allowed u c K
  reg : ∀ p ∈ K, X (jacobian u p) ≤ c
  k : IsCompact S
  lev : ∀ s ∈ S, X (jacobian u s) = c
  gap : ∀ s ∈ S, |Y (jacobian u s)| < c
  trans : ∀ s ∈ S, ∀ t : Plane, ‖t‖ = 1 → ‖fderiv ℝ u s t‖ = c → fderiv ℝ F[u] s t ≠ 0
  exT : ∀ s ∈ S, ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u s t‖ = c
  n1 : ∀ x, X (jacobian u x) = c → |Y (jacobian u x)| < c
  n2 : ∀ x, X (jacobian u x) = c → 0 < ‖fderiv ℝ F[u] x‖

variable {u : Plane → Plane} {K S : Set Plane} {c : ℝ}

theorem Curve.cp (h : Curve u K S c) : 0 < c := one_pos.trans h.hc
theorem Curve.gap' (h : Curve u K S c) (s : Plane) (m : s ∈ S) :
    |Y (jacobian u s)| < X (jacobian u s) := (h.gap s m).trans_eq (h.lev s m).symm
theorem Curve.sm (h : Curve u K S c) (s : Plane) (m : s ∈ S) : ContDiffAt ℝ 2 F[u] s :=
  levelSmoothTwo h.hs (h.gap' s m)
theorem Curve.cf (h : Curve u K S c) : Continuous F[u] := Xc.comp (jacSmooth (h.hs.of_le (by simp)))
theorem Curve.mono (h : Curve u K S c) {P : Set Plane} (k : IsCompact P) (sub : P ⊆ S) : Curve u K P c :=
  ⟨h.hs,h.hc,h.hk,h.reg,k,fun s m => h.lev s (sub m),fun s m => h.gap s (sub m),
    fun s m => h.trans s (sub m),fun s m => h.exT s (sub m),h.n1,h.n2⟩

theorem Curve.tauSpec (h : Curve u K S c) {s : Plane} (m : s ∈ S) :
    ‖tauOut u s‖ = 1 ∧ ‖fderiv ℝ u s (tauOut u s)‖ = c ∧ fderiv ℝ F[u] s (tauOut u s) < 0 := by
  have ex : ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u s t‖ = X (jacobian u s) ∧ fderiv ℝ F[u] s t < 0 := by
    obtain ⟨t,a,b⟩ := h.exT s m
    rcases lt_or_gt_of_ne (h.trans s m t a b) with l|l
    · exact ⟨t,a,b.trans (h.lev s m).symm,l⟩
    · exact ⟨-t,by rwa [norm_neg],by rw [map_neg,norm_neg];exact b.trans (h.lev s m).symm,by rw [map_neg];linarith⟩
  have e : tauOut u s = ex.choose := by unfold tauOut;rw [dite_eq_left ex]
  rw [e]
  exact ⟨ex.choose_spec.1,ex.choose_spec.2.1.trans (h.lev s m),ex.choose_spec.2.2⟩

theorem Curve.tauUnique (h : Curve u K S c) {s t : Plane} (m : s ∈ S) (ht : ‖t‖ = 1)
    (a : ‖fderiv ℝ u s t‖ = c) (b : fderiv ℝ F[u] s t ≤ 0) : t = tauOut u s := by
  obtain ⟨x,y,z⟩ := h.tauSpec m
  rcases topUnique h.cp (h.lev s m) (h.gap s m) x ht y a with e|e
  · exact e
  · rw [e,map_neg] at b;linarith

theorem Curve.normPos (h : Curve u K S c) {s : Plane} (m : s ∈ S) : 0 < ‖fderiv ℝ F[u] s‖ := by
  have a := (h.tauSpec m).2.2
  refine norm_pos_iff.mpr fun e => ?_
  rw [e] at a;simp at a

theorem Curve.tauSmooth (h : Curve u K S c) {s : Plane} (m : s ∈ S) : ContDiffAt ℝ 2 (tauOut u) s := by
  obtain ⟨τ,v⟩ := smoothTau h.hs (h.gap' s m)
  have v0 := v.self_of_nhds
  have ne := h.trans s m (τ s) v0.2.1 (v0.2.2.trans (h.lev s m))
  have cd : ContinuousAt (fun x => fderiv ℝ F[u] x (τ x)) s :=
    ((h.sm s m).continuousAt_fderiv (by simp)).clm_apply v0.1.continuousAt
  have J := jacSmooth (h.hs.of_le (by simp) : ContDiff ℝ 1 u)
  have g : ∀ᶠ x in 𝓝 s, |Y (jacobian u x)| < X (jacobian u x) :=
    (isOpen_lt (Yc.comp J).abs (Xc.comp J)).mem_nhds (h.gap' s m)
  have key (o : ℝ) (ho : o = 1 ∨ o = -1) (l : fderiv ℝ F[u] s (o • τ s) < 0) :
      ContDiffAt ℝ 2 (tauOut u) s := by
    have c1 : ContDiffAt ℝ 2 (fun x => o • τ x) s := v0.1.const_smul o
    refine c1.congr_of_eventuallyEq ?_
    have l' : ∀ᶠ x in 𝓝 s, fderiv ℝ F[u] x (o • τ x) < 0 := by
      have : ContinuousAt (fun x => o*fderiv ℝ F[u] x (τ x)) s := continuousAt_const.mul cd
      rw [map_smul,smul_eq_mul] at l
      filter_upwards [this.eventually (gt_mem_nhds l)] with x hx
      rw [map_smul,smul_eq_mul];exact hx
    filter_upwards [v,g,l'] with x a b d
    have xp : 0 < X (jacobian u x) := (abs_nonneg _).trans_lt b
    have o1 : |o| = 1 := by rcases ho with rfl|rfl <;> simp
    have e1 : ‖o • τ x‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,o1,one_mul,a.2.1]
    have e2 : ‖fderiv ℝ u x (o • τ x)‖ = X (jacobian u x) := by
      rw [map_smul,norm_smul,Real.norm_eq_abs,o1,one_mul,a.2.2]
    have ex : ∃ t : Plane, ‖t‖ = 1 ∧ ‖fderiv ℝ u x t‖ = X (jacobian u x) ∧ fderiv ℝ F[u] x t < 0 :=
      ⟨_,e1,e2,d⟩
    have e : tauOut u x = ex.choose := by unfold tauOut;rw [dite_eq_left ex]
    rw [e]
    obtain ⟨p,q,r⟩ := ex.choose_spec
    rcases topUnique xp rfl b e1 p e2 q with w|w
    · exact w
    · rw [w,map_neg] at r;linarith
  rcases lt_or_gt_of_ne ne with l|l
  · exact key 1 (Or.inl rfl) (by rwa [one_smul])
  · exact key (-1) (Or.inr rfl) (by rw [neg_one_smul,map_neg];linarith)

theorem Curve.tauCont (h : Curve u K S c) : ContinuousOn (tauOut u) S :=
  fun _ m => (h.tauSmooth m).continuousAt.continuousWithinAt

/-- uniform size of the slope along tau -/
theorem Curve.slope (h : Curve u K S c) : ∃ m > (0:ℝ), ∀ s ∈ S, m ≤ -fderiv ℝ F[u] s (tauOut u s) :=
  compactThreshold h.k (f := fun s => -fderiv ℝ F[u] s (tauOut u s)) (fun s m =>
    ((((h.sm s m).continuousAt_fderiv (by simp)).clm_apply (h.tauSmooth m).continuousAt).neg).continuousWithinAt)
    (fun s m => by have := (h.tauSpec m).2.2;linarith)

theorem Curve.angle (h : Curve u K S c) {η : ℝ} (he : 0 < η) :
    ∃ γ > (0:ℝ), ∀ s ∈ S, ∀ t : Plane, ‖t‖ = 1 → c-γ ≤ ‖fderiv ℝ u s t‖ →
      fderiv ℝ F[u] s t ≤ 0 → dist t (tauOut u s) < η := by
  let T := {z : Plane × Plane | z ∈ S ×ˢ sphere (0:Plane) 1 ∧ 0 ≤ -fderiv ℝ F[u] z.1 z.2 ∧ η ≤ dist z.2 (tauOut u z.1)}
  have kp : IsCompact (S ×ˢ sphere (0:Plane) 1) := h.k.prod (isCompact_sphere _ _)
  have c1 : ContinuousOn (fun z : Plane × Plane => -fderiv ℝ F[u] z.1 z.2) (S ×ˢ sphere (0:Plane) 1) := by
    intro z m
    have df := (h.sm z.1 m.1).continuousAt_fderiv (by simp)
    exact ((df.comp continuousAt_fst).clm_apply continuousAt_snd).neg.continuousWithinAt
  have c2 : ContinuousOn (fun z : Plane × Plane => dist z.2 (tauOut u z.1)) (S ×ˢ sphere (0:Plane) 1) := by
    intro z m
    have a : ContinuousAt (fun z : Plane × Plane => tauOut u z.1) z :=
      ContinuousAt.comp (g := tauOut u) (f := Prod.fst) (h.tauSmooth m.1).continuousAt continuousAt_fst
    have b : ContinuousAt (fun z : Plane × Plane => dist z.2 (tauOut u z.1)) z := continuousAt_snd.dist a
    exact b.continuousWithinAt
  have kT : IsCompact T := by
    have a := c1.preimage_isClosed_of_isClosed kp.isClosed isClosed_Ici (t := Ici 0)
    have b := c2.preimage_isClosed_of_isClosed kp.isClosed isClosed_Ici (t := Ici η)
    refine kp.of_isClosed_subset ?_ (fun z m => m.1)
    convert a.inter b using 1
    ext z;constructor
    · rintro ⟨x,y,w⟩;exact ⟨⟨x,y⟩,x,w⟩
    · rintro ⟨⟨x,y⟩,_,w⟩;exact ⟨x,y,w⟩
  have cd := h.hs.continuous_fderiv (by simp)
  obtain ⟨r,hr,b⟩ := compactThreshold kT (f := fun z => c-‖fderiv ℝ u z.1 z.2‖) (by fun_prop) (by
    rintro ⟨s,t⟩ ⟨⟨ms,mt⟩,y,w⟩
    have ht : ‖t‖ = 1 := mem_sphere_zero_iff_norm.mp mt
    have l := (fderiv ℝ u s).le_opNorm t
    rw [ht,mul_one] at l
    have j := l.trans ((jacOp _).trans (h.lev _ ms).le)
    refine sub_pos.mpr (lt_of_le_of_ne j fun e => ?_)
    have := h.tauUnique ms ht e (by linarith)
    rw [this,dist_self] at w;linarith)
  refine ⟨r/2,by positivity,?_⟩
  intro s ms t ht l d
  by_contra! w
  have := b (s,t) ⟨⟨ms,mem_sphere_zero_iff_norm.mpr ht⟩,by simpa using d,w⟩
  simp only at this
  linarith

/-- a tight partner of zero tilt lies along tau -/
theorem Curve.inDir (h : Curve u K S c) {s q : Plane} (m : s ∈ S) (n : s ≠ q)
    (t : slack u c s q = 0) (d : levelDir u s q ≤ 0) (z : tilt u c s q ≤ 0) :
    rayDir s q = tauOut u s ∧ fderiv ℝ u s (rayDir s q) = c • rayDir (u s) (u q) := by
  have a := tiltZero h.cp (h.lev s m).le n t z
  have ne : u s ≠ u q := dist_pos.mp ((mul_pos h.cp (dist_pos.mpr n)).trans_eq (sub_eq_zero.mp t))
  exact ⟨h.tauUnique m (rayUnit n) (by rw [a,norm_smul,rayUnit ne,mul_one,Real.norm_eq_abs,abs_of_pos h.cp]) d,a⟩

theorem Curve.outDir (h : Curve u K S c) {s q : Plane} (m : s ∈ S) (n : s ≠ q)
    (t : slack u c s q = 0) (d : 0 ≤ levelDir u s q) (z : tilt u c s q ≤ 0) :
    rayDir s q = -tauOut u s ∧ fderiv ℝ u s (rayDir s q) = c • rayDir (u s) (u q) := by
  have a := tiltZero h.cp (h.lev s m).le n t z
  have ne : u s ≠ u q := dist_pos.mp ((mul_pos h.cp (dist_pos.mpr n)).trans_eq (sub_eq_zero.mp t))
  have e := h.tauUnique m (t := -rayDir s q) (by rw [norm_neg,rayUnit n])
    (by rw [map_neg,norm_neg,a,norm_smul,rayUnit ne,mul_one,Real.norm_eq_abs,abs_of_pos h.cp])
    (by rw [map_neg];unfold levelDir at d;linarith)
  exact ⟨by rw [← e,neg_neg],a⟩

/-- on tangent points of a zero tilt inward partner every partner of small tilt lies on the same ray -/
theorem Curve.lock (h : Curve u K S c) : ∃ γ > (0:ℝ), ∀ s ∈ S, TangentTight u K c F[u] s →
    ∀ r ∈ K, s ≠ r → slack u c s r = 0 → levelDir u s r ≤ 0 → tilt u c s r ≤ 0 →
    ∀ q ∈ K, s ≠ q → slack u c s q = 0 → levelDir u s q ≤ 0 → tilt u c s q ≤ γ →
      rayDir s q = rayDir s r ∧ rayDir (u s) (u q) = rayDir (u s) (u r) := by
  have J := jacSmooth (h.hs.of_le (by simp) : ContDiff ℝ 1 u)
  obtain ⟨g,hg,b⟩ := compactThreshold h.k
    (f := fun s => (c-|Y (jacobian u s)|)*(-(‖fderiv ℝ F[u] s‖⁻¹*fderiv ℝ F[u] s (tauOut u s)))) (by
      intro s m
      have d := (h.sm s m).continuousAt_fderiv (by simp)
      have y : Continuous (fun s => c-|Y (jacobian u s)|) := continuous_const.sub (Yc.comp J).abs
      exact (y.continuousAt.mul ((d.norm.inv₀ (h.normPos m).ne').mul
        (d.clm_apply (h.tauSmooth m).continuousAt)).neg).continuousWithinAt) (by
      intro s m
      have a := (h.tauSpec m).2.2
      have := inv_pos.mpr (h.normPos m)
      exact mul_pos (sub_pos.mpr (h.gap s m)) (by nlinarith))
  obtain ⟨γ,hγ,ang⟩ := h.angle (show 0 < g/c from div_pos hg h.cp)
  refine ⟨γ,hγ,?_⟩
  rintro s m ⟨T,hT,tT,tan⟩ r mr nr sr dr zr q mq nq sq dq zq
  obtain ⟨e,sat⟩ := h.inDir m nr sr dr zr
  have ner : u s ≠ u r := dist_pos.mp ((mul_pos h.cp (dist_pos.mpr nr)).trans_eq (sub_eq_zero.mp sr))
  have neq : u s ≠ u q := dist_pos.mp ((mul_pos h.cp (dist_pos.mpr nq)).trans_eq (sub_eq_zero.mp sq))
  have ta := tan q mq nq sq
  rw [slackLinear (h.hs.of_le (by simp)) nq neq] at ta
  refine nearLock h.cp (h.lev s m) sat (rayUnit nr) (rayUnit ner) (rayUnit nq) (rayUnit neq) hT
    (rayContraction h.cp h.hk mq mr nq nr sq sr) (sub_eq_zero.mp ta) ?_
  have a := ang s m (rayDir s q) (rayUnit nq) (by have := tiltNorm (c := c) neq;linarith) dq
  rw [← e] at a
  rw [lt_div_iff₀ h.cp] at a
  have low := b s m
  -- area of tau and T equals the normal component
  let N := levelNormal F[u] s
  have uN : ‖N‖ = 1 := normalUnit (h.normPos m)
  have NT : ⟪N,T⟫ = 0 := by unfold N;rw [normalInner,tT,mul_zero]
  have f1 := frameDot hT (rayDir s r) (rayDir s r)
  have f2 := frameDot uN T T
  have f3 := frameDot uN (rayDir s r) T
  have ar : |areaSign 0 (rayDir s r) T| = |⟪N,rayDir s r⟫| := by
    have x1 : areaSign 0 (rayDir s r) T = ⟪N,rayDir s r⟫*areaSign 0 N T-areaSign 0 N (rayDir s r)*⟪N,T⟫ := by
      have nn := real_inner_self_eq_norm_sq N
      rw [uN] at nn
      simp only [dot,areaSign,PiLp.zero_apply,sub_zero] at nn ⊢
      linear_combination -(rayDir s r 0*T 1-rayDir s r 1*T 0)*nn
    have x2 : |areaSign 0 N T| = 1 := by
      rw [NT,real_inner_self_eq_norm_sq,hT] at f2
      have : areaSign 0 N T^2 = 1 := by nlinarith
      rw [← sq_abs] at this;nlinarith [abs_nonneg (areaSign 0 N T)]
    rw [x1,NT,mul_zero,sub_zero,abs_mul,x2,mul_one]
  rw [ar]
  have z : -(‖fderiv ℝ F[u] s‖⁻¹*fderiv ℝ F[u] s (tauOut u s)) ≤ |⟪N,rayDir s r⟫| := by
    unfold N;rw [normalInner,e];exact neg_le_abs _
  have := mul_le_mul_of_nonneg_left z (sub_pos.mpr (h.gap s m)).le
  simp only at low
  linarith
#print axioms Curve.tauSmooth
#print axioms Curve.angle
#print axioms Curve.lock
