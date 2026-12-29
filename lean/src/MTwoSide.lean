import MChart
import LBoth
import GTangent
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal
noncomputable section
namespace Morrey

def TwoSided (f : Plane → ℝ) (c : ℝ) (P S : Set Plane) :=
  ∀ ν > (0:ℝ), ∃ δ > (0:ℝ), ∀ s ∈ P, ∀ x, f x = c → ∀ d ∈ Ioo (0:ℝ) δ, dist x s ≤ d →
    ∃ y ∈ S, ∃ z ∈ S, dist y x ≤ ν*d ∧ dist z x ≤ ν*d ∧
      areaSign 0 (levelNormal f x) (y-x) < 0 ∧ 0 < areaSign 0 (levelNormal f x) (z-x)

theorem lipNull {σ : ℝ → Plane} {B E : Set ℝ} {M : NNReal} (l : LipschitzOnWith M σ B)
    (sub : E ⊆ B) : μH[1] (σ '' E) ≤ M*volume E := by
  have := (l.mono sub).hausdorffMeasure_image_le (d := 1) zero_le_one
  rwa [ENNReal.rpow_one,hausdorffMeasure_real] at this

theorem chartPiece {f : Plane → ℝ} {S : Set Plane} (k : IsCompact S) {p : Plane}
    (lev : ∀ s ∈ S, f s = f p) (g : ArcChart f p) :
    let A := (fun x : Plane => x g.i) '' (S ∩ closedBall p (g.r/2))
    IsCompact A ∧ A ⊆ ball (p g.i) g.r ∧ g.σ '' A = S ∩ closedBall p (g.r/2) ∧
      ∀ w ∈ A, g.σ w ∈ S := by
  intro A
  have hr := g.hr
  have b (x) (m : x ∈ S ∩ closedBall p (g.r/2)) : g.σ (x g.i) = x :=
    g.back x (by have := mem_closedBall.mp m.2;linarith) (lev x m.1)
  refine ⟨(k.inter_right isClosed_closedBall).image (by fun_prop),?_,?_,?_⟩
  · rintro _ ⟨x,m,rfl⟩
    have := (coordDist x p g.i).trans (mem_closedBall.mp m.2)
    exact mem_ball.mpr (by linarith)
  · ext y;constructor
    · rintro ⟨_,⟨x,m,rfl⟩,rfl⟩;change g.σ (x g.i) ∈ _;rw [b x m];exact m
    · intro m;exact ⟨y g.i,⟨y,m,rfl⟩,b y m⟩
  · rintro _ ⟨x,m,rfl⟩;change g.σ (x g.i) ∈ _;rw [b x m];exact m.1

theorem twoSide {f : Plane → ℝ} {c : ℝ} {S : Set Plane} (k : IsCompact S)
    (lev : ∀ s ∈ S, f s = c) (sm : ∀ s ∈ S, ContDiffAt ℝ 2 f s)
    (n : ∀ s ∈ S, 0 < ‖fderiv ℝ f s‖) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ P ⊆ S, IsCompact P ∧ μH[1] (S \ P) ≤ ε ∧ TwoSided f c P S := by
  suffices h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ P ⊆ S, IsCompact P ∧ μH[1] ((S ∩ S) \ P) ≤ ε ∧ TwoSided f c P S by
    simpa only [inter_self] using h
  refine k.induction_on (p := fun T => ∀ ε : ℝ≥0∞, 0 < ε → ∃ P ⊆ S, IsCompact P ∧
    μH[1] ((S ∩ T) \ P) ≤ ε ∧ TwoSided f c P S) ?_ ?_ ?_ ?_
  · intro ε _
    exact ⟨∅,empty_subset _,isCompact_empty,by simp,fun ν _ => ⟨1,one_pos,by simp⟩⟩
  · intro T T' sub h ε he
    obtain ⟨P,a,b,d,e⟩ := h ε he
    exact ⟨P,a,b,(measure_mono (diff_subset_diff_left (inter_subset_inter_right _ sub))).trans d,e⟩
  · intro T T' h h' ε he
    obtain ⟨P,a,b,d,e⟩ := h (ε/2) (ENNReal.half_pos he.ne')
    obtain ⟨P',a',b',d',e'⟩ := h' (ε/2) (ENNReal.half_pos he.ne')
    refine ⟨P ∪ P',union_subset a a',b.union b',?_,?_⟩
    · refine (measure_mono (t := ((S ∩ T) \ P) ∪ ((S ∩ T') \ P')) ?_).trans
        ((measure_union_le _ _).trans ((add_le_add d d').trans_eq (ENNReal.add_halves ε)))
      rintro x ⟨⟨m,l|l⟩,z⟩
      · exact Or.inl ⟨⟨m,l⟩,fun q => z (Or.inl q)⟩
      · exact Or.inr ⟨⟨m,l⟩,fun q => z (Or.inr q)⟩
    · intro ν hν
      obtain ⟨δ,hd,q⟩ := e ν hν
      obtain ⟨δ',hd',q'⟩ := e' ν hν
      refine ⟨min δ δ',lt_min hd hd',?_⟩
      rintro s (m|m) x l d ⟨d0,d1⟩ j
      · exact q s m x l d ⟨d0,d1.trans_le (min_le_left _ _)⟩ j
      · exact q' s m x l d ⟨d0,d1.trans_le (min_le_right _ _)⟩ j
  · intro p mp
    obtain ⟨g⟩ := arcChart (sm p mp) (n p mp)
    have hr := g.hr
    refine ⟨S ∩ closedBall p (g.r/2),inter_mem_nhdsWithin _ (closedBall_mem_nhds _ (by linarith)),?_⟩
    intro ε he
    obtain ⟨kA,sA,iA,mA⟩ := chartPiece k (fun s m => (lev s m).trans (lev p mp).symm) g
    set A := (fun x : Plane => x g.i) '' (S ∩ closedBall p (g.r/2))
    obtain ⟨e,e0,es⟩ := ENNReal.exists_pos_sum_of_countable
      (ENNReal.div_pos he.ne' (show ((g.M:ℝ≥0∞)+1) ≠ ⊤ by finiteness)).ne' ℕ
    have ch (j : ℕ) := arcBothSides kA (ν := 1/((j:ℝ)+1)) (C := 1) (by positivity)
      (by rw [div_le_one (by positivity)];linarith [show (0:ℝ) ≤ j from Nat.cast_nonneg j]) one_pos
      (ε := e j) (by exact_mod_cast e0 j)
    choose Q qs qk qv q using ch
    let R := ⋂ j, Q j
    have RA : R ⊆ A := (iInter_subset _ 0).trans (qs 0)
    have kR : IsCompact R := (qk 0).of_isClosed_subset (isClosed_iInter fun j => (qk j).isClosed) (iInter_subset _ 0)
    have cσ : ContinuousOn g.σ A := (g.lip.continuousOn).mono sA
    refine ⟨g.σ '' R,?_,kR.image_of_continuousOn (cσ.mono RA),?_,?_⟩
    · rintro _ ⟨w,m,rfl⟩;exact mA w (RA m)
    · have s1 : (S ∩ (S ∩ closedBall p (g.r/2))) \ g.σ '' R ⊆ g.σ '' (A \ R) := by
        rintro x ⟨⟨_,m⟩,h⟩
        rw [← iA] at m
        obtain ⟨w,l,rfl⟩ := m
        exact ⟨w,⟨l,fun z => h ⟨w,z,rfl⟩⟩,rfl⟩
      have s2 : volume (A \ R) ≤ ε/((g.M:ℝ≥0∞)+1) := by
        rw [show A \ R = ⋃ j, A \ Q j from diff_iInter _ _]
        exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j => (qv j).le).trans es.le)
      refine (measure_mono s1).trans ((lipNull g.lip (diff_subset.trans sA)).trans ?_)
      exact (mul_le_mul' le_self_add s2).trans ENNReal.mul_div_le
    · intro ν hν
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < ν/((g.M:ℝ)+1) by positivity)
      obtain ⟨δ,hd,h⟩ := q j
      refine ⟨min δ (g.r/2),lt_min hd (by linarith),?_⟩
      rintro _ ⟨w,m,rfl⟩ x l d ⟨d0,d1⟩ dx
      have mw := sA (RA m)
      have σw := (iA.subset ⟨w,RA m,rfl⟩).2
      have near : dist x p < g.r := by
        have := dist_triangle x (g.σ w) p
        have := mem_closedBall.mp σw
        have := d1.trans_le (min_le_right _ _)
        linarith
      have ex : g.σ (x g.i) = x := g.back x near (l.trans (lev p mp).symm)
      have mx : x g.i ∈ ball (p g.i) g.r := mem_ball.mpr ((coordDist x p g.i).trans_lt near)
      have dc : dist (x g.i) w ≤ 1*d := by
        have := (coordDist x (g.σ w) g.i).trans dx
        rwa [(g.smooth w mw).2.1,← one_mul d] at this
      obtain ⟨a,ma,b,mb,a1,a2,b1,b2⟩ := h w (mem_iInter.mp m j) d ⟨d0,d1.trans_le (min_le_left _ _)⟩ _ dc
      have small : (g.M:ℝ)*(1/((j:ℝ)+1)*d) ≤ ν*d := by
        have := hj.le
        rw [le_div_iff₀ (by positivity)] at this
        have z : (0:ℝ) < 1/((j:ℝ)+1) := by positivity
        nlinarith [mul_nonneg z.le d0.le]
      have da : dist (g.σ a) x ≤ ν*d := by
        have := g.lip.dist_le_mul a (sA ma) _ mx
        rw [ex] at this
        refine this.trans (le_trans ?_ small)
        gcongr
        rw [Real.dist_eq,abs_of_nonpos (by linarith)];linarith
      have db : dist (g.σ b) x ≤ ν*d := by
        have := g.lip.dist_le_mul b (sA mb) _ mx
        rw [ex] at this
        refine this.trans (le_trans ?_ small)
        gcongr
        rw [Real.dist_eq,abs_of_nonneg (by linarith)];linarith
      have oa := g.orient _ mx a (sA ma) a2.ne'
      have ob := g.orient _ mx b (sA mb) b1.ne
      rw [ex] at oa ob
      have wa : a-x g.i < 0 := by linarith
      have wb : 0 < b-x g.i := by linarith
      rcases lt_trichotomy g.o 0 with s|s|s
      · refine ⟨_,mA b mb,_,mA a ma,db,da,?_,?_⟩
        · by_contra! t
          exact absurd ob (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg s.le wb.le) t))
        · by_contra! t
          exact absurd oa (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg_of_nonpos_of_nonpos s.le wa.le) t))
      · rw [s] at oa;simp at oa
      · refine ⟨_,mA a ma,_,mA b mb,da,db,?_,?_⟩
        · by_contra! t
          exact absurd oa (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos s.le wa.le) t))
        · by_contra! t
          exact absurd ob (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg s.le wb.le) t))

def TangentTight (u : Plane → Plane) (K : Set Plane) (c : ℝ) (f : Plane → ℝ) (s : Plane) :=
  ∃ T : Plane, ‖T‖ = 1 ∧ fderiv ℝ f s T = 0 ∧ ∀ q ∈ K, s ≠ q → slack u c s q = 0 →
    fderiv ℝ (fun y => slack u c y q) s T = 0

theorem tangentAE {u : Plane → Plane} {K : Set Plane} {f : Plane → ℝ} {c a : ℝ}
    (hs : ContDiff ℝ 1 u) (hc : 0 < c) (hk : allowed u c K)
    {S : Set Plane} (k : IsCompact S) (sK : S ⊆ K)
    (lev : ∀ s ∈ S, f s = a) (sm : ∀ s ∈ S, ContDiffAt ℝ 2 f s)
    (n : ∀ s ∈ S, 0 < ‖fderiv ℝ f s‖) :
    ∃ N, μH[1] N = 0 ∧ ∀ s ∈ S \ N, TangentTight u K c f s := by
  suffices h : ∃ N, μH[1] N = 0 ∧ ∀ s ∈ (S ∩ S) \ N, TangentTight u K c f s by
    simpa only [inter_self] using h
  refine k.induction_on (p := fun T => ∃ N, μH[1] N = 0 ∧ ∀ s ∈ (S ∩ T) \ N, TangentTight u K c f s) ?_ ?_ ?_ ?_
  · exact ⟨∅,by simp,by simp⟩
  · rintro T T' sub ⟨N,a,b⟩
    exact ⟨N,a,fun s m => b s ⟨⟨m.1.1,sub m.1.2⟩,m.2⟩⟩
  · rintro T T' ⟨N,a,b⟩ ⟨N',a',b'⟩
    refine ⟨N ∪ N',measure_union_null a a',?_⟩
    rintro s ⟨⟨m,l|l⟩,z⟩
    · exact b s ⟨⟨m,l⟩,fun q => z (Or.inl q)⟩
    · exact b' s ⟨⟨m,l⟩,fun q => z (Or.inr q)⟩
  · intro p mp
    obtain ⟨g⟩ := arcChart (sm p mp) (n p mp)
    have hr := g.hr
    refine ⟨S ∩ closedBall p (g.r/2),inter_mem_nhdsWithin _ (closedBall_mem_nhds _ (by linarith)),?_⟩
    obtain ⟨kA,sA,iA,mA⟩ := chartPiece k (fun s m => (lev s m).trans (lev p mp).symm) g
    set A := (fun x : Plane => x g.i) '' (S ∩ closedBall p (g.r/2))
    have t := endpointTangent hs hc hk (S := A) (p := g.σ) (fun w m => sK (mA w m))
    let E := {w ∈ A | ¬∀ d : Plane, HasDerivAt g.σ d w →
      ∀ q ∈ K, g.σ w ≠ q → slack u c (g.σ w) q = 0 → fderiv ℝ (fun y => slack u c y q) (g.σ w) d = 0}
    have E0 : volume E = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp t)
      rintro w ⟨m,h⟩ z
      exact h (z m)
    refine ⟨g.σ '' E,?_,?_⟩
    · have := lipNull g.lip (show E ⊆ _ from fun w m => sA m.1)
      rw [E0,mul_zero] at this
      exact le_antisymm this bot_le
    rintro s ⟨⟨_,m⟩,z⟩
    rw [← iA] at m
    obtain ⟨w,l,rfl⟩ := m
    have h : ∀ d : Plane, HasDerivAt g.σ d w →
      ∀ q ∈ K, g.σ w ≠ q → slack u c (g.σ w) q = 0 → fderiv ℝ (fun y => slack u c y q) (g.σ w) d = 0 := by
      by_contra h
      exact z ⟨w,⟨l,h⟩,rfl⟩
    have mw := sA l
    have ds := ((g.smooth w mw).1.differentiableAt (by simp)).hasDerivAt
    let T := deriv g.σ w
    have hT : T g.i = 1 := by
      have a : HasDerivAt (fun w => g.σ w g.i) (T g.i) w := coordDeriv g.i ds
      have b' : HasDerivAt (fun w => g.σ w g.i) 1 w := by
        refine (hasDerivAt_id' w).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds mw] with y m using (g.smooth y m).2.1
      exact a.unique b'
    have T0 : 0 < ‖T‖ := by
      have := PiLp.norm_apply_le T g.i
      rw [hT,norm_one] at this;linarith
    have tan : fderiv ℝ f (g.σ w) T = 0 := by
      have a : HasDerivAt (fun w => f (g.σ w)) (fderiv ℝ f (g.σ w) T) w :=
        ((sm _ (mA w l)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt w ds
      have b' : HasDerivAt (fun w => f (g.σ w)) 0 w := by
        refine (hasDerivAt_const w (f p)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds mw] with y m using (g.smooth y m).2.2
      exact a.unique b'
    refine ⟨‖T‖⁻¹ • T,by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ T0.ne'],?_,?_⟩
    · rw [map_smul,tan,smul_zero]
    · intro q mq ne sl
      rw [map_smul,h T ds q mq ne sl,smul_zero]
#print axioms twoSide
#print axioms tangentAE
