import ColProof
import RoutesProof
import MatrixProof
open R3.Magic R3.Magic.Certificate
namespace Q6
set_option maxHeartbeats 1200000
set_option maxRecDepth 1400

lemma verify_eq (ds c w : String) (qs : List (ℕ × ℕ)) (xs ys : List Bin) :
    verify ds c w qs xs ys =
      Compute.accept (matrix (table ds.toUTF8) ds.toUTF8)
        (vec (obj (table ds.toUTF8) qs xs)) (vec (norms (table ds.toUTF8) ys))
        (columns c) (wei w).1 (wei w).2 := by
  unfold verify matrix vec columns
  rfl

lemma checks (b t : ByteArray) (d : Table) (c s w : String)
    (hc : classes = true)
    (hf : ∀ g : Fin 729, affineTest (image g) = true)
    (rep : reps b d = true) (tri : checkTri b t d = true)
    (cov : complete b d ((codeList 10).map Prod.fst) = true)
    (hcol : ∀ j : J, compareRow t (lines s) (lines c) j = true)
    (ok : Compute.accept (matrix d b) (vec (obj d quadList (codeList 6)))
      (vec (norms d (codeList 10))) (columns c) (wei w).1 (wei w).2 = true)
    (tr : String) (e : tr.toUTF8 = t) : QutritClaim := by
  subst t
  have hlegal := legal b d hc hf cov
  have hrep := valid b d rep
  rw [matrix_eq,h_eq b,n_eq b,columns_eq b tr s c d tri hcol] at ok
  apply (routes b d).of_check (squares b s) (wei w).1 (wei w).2
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
    ⟨hrep,beq_iff_eq.mpr ((routes b d).violations_iff.mpr hlegal)⟩,ok⟩

/-- Algebraic and combinatorial soundness. No native evaluation is used in this lemma. -/
theorem sound
    (ds t s c w : String)
    (hc : classes = true)
    (hf : ∀ g : Fin 729, affineTest (image g) = true)
    (hr : checkRoutes ds t ((codeList 10).map Prod.fst) = true)
    (hcol : ∀ j : J, compareRow t.toUTF8 (lines s) (lines c) j = true)
    (hv : verify ds c w quadList (codeList 6) (codeList 10) = true) :
    QutritClaim := by
  rw [verify_eq] at hv
  simp only [checkRoutes,Bool.and_eq_true] at hr
  exact checks ds.toUTF8 t.toUTF8 (table ds.toUTF8) c s w hc hf hr.1.1 hr.1.2 hr.2 hcol hv t rfl

#print axioms sound
end Q6
