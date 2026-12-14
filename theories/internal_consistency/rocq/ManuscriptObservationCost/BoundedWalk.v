(** A mutual bounded course-of-values induction. The index is the physical
    code. The other fields of either row vary at each recursive call. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ManuscriptObservationCost Require Export CostProgram.
From PTSrk.SelfConsistency Require Export ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticBoundedBlockSubstitution ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Definition bind (x:term) (e:env) i:=match i with 0=>x|S i=>e i end.
Definition join n (v e:env) i:=if i <? n then v i else e (i-n).
Definition at_index A e d:=subst_formula (bind d e) A.
Definition prop A e:=at_index A (act S e) (Var 0).
Definition past A e d:=ArithmeticInductionSyntax.before (prop A e) d.
Lemma at_ren A e d f:rename_formula f(at_index A e d)=at_index A(act f e)(rn f d).
Proof. unfold at_index;rewrite rename_subst_formula;apply subst_formula_ext;intros [|i];reflexivity. Qed.
Lemma prop_inst A e d:inst d(prop A e)=at_index A e d.
Proof. unfold inst,prop,at_index;rewrite ArithmeticSubstitutionComposition.formula_comp;apply subst_formula_ext;
 intros [|i];[reflexivity|apply instantiate_shift_term]. Qed.
Lemma prop_ren A e f:rename_formula(lift_rename f)(prop A e)=prop A(act f e).
Proof. unfold prop;rewrite at_ren;apply subst_formula_ext;intros [|i];[reflexivity|apply rename_shift]. Qed.
Lemma past_ren A e d f:rename_formula f(past A e d)=past A(act f e)(rn f d).
Proof. unfold past;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Definition layer n (B:bool->formula) b:=alls n (Var 1)(B b).
Definition both n B:=And(layer n B true)(layer n B false).
Definition instance n (B:bool->formula) b e d v:=subst_formula (join n v (bind d e)) (B b).
Lemma selected G n B b e d (D:derives G(at_index(both n B)e d)): derives G(at_index(layer n B b)e d).
Proof. destruct b;[exact(and_left _ _ _ D)|exact(and_right _ _ _ D)]. Qed.
Lemma read G n B b e d v (D:derives G(at_index(both n B)e d))
 (room:forall i,i<n->derives G(Le (v i)(e 0))):derives G(instance n B b e d v).
Proof.
 pose proof(selected _ _ _ b _ _ D) as L;unfold at_index,layer in L;rewrite ArithmeticUniversalBlocks.block_subst in L.
 pose proof(ArithmeticUniversalBlocks.assigned n G _ _ v room L) as F.
 rewrite ArithmeticSubstitutionComposition.formula_comp in F;unfold instance.
 refine (eq_rect _ (derives _) F _ _). apply subst_formula_ext;intro i;unfold join.
 destruct (i <? n) eqn:E.
 - apply Nat.ltb_lt in E;rewrite ArithmeticGroundHornSyntax.lifts_before by exact E;
   cbn [subst_term];apply ArithmeticLocalAssignments.assign_before,E.
 - apply Nat.ltb_ge in E;replace i with (n+(i-n)) at 1 by lia.
   rewrite ArithmeticGroundHornSyntax.lifts_after;apply ArithmeticLocalAssignments.assign_up.
Qed.
Lemma child G n B b e d c v (P:derives G(past(both n B)e d)) (lt:derives G(Le(Succ c)d))
 (room:forall i,i<n->derives G(Le(v i)(e 0))):derives G(instance n B b e c v).
Proof. pose proof(ArithmeticPrefixRules.use_row _ _ _ _ P lt) as I;rewrite prop_inst in I;eapply read;eassumption. Qed.
Section Induction.
Variable n:nat.
Variable B:bool->formula.
Variable A:formula.
Hypothesis small:forall b,bounded(B b).
Hypothesis advance:forall G e d b,derives G(subst_formula e A)->derives G(past(both n B)e d)->
 derives G(instance n B b e d Var).
(** In advance the locals must be arbitrary, while boundedness assumptions about
    them can be obtained directly from accepted rows. *)
Lemma introduce G e d b (M:derives G(subst_formula e A))(P:derives G(past(both n B)e d)):
 derives G(at_index(layer n B b)e d).
Proof.
 unfold at_index,layer;rewrite ArithmeticUniversalBlocks.block_subst;apply ArithmeticBoundedQuantifierBlocks.introduce.
 pose (f:=fun j=>n+j).
 pose proof(push n (e 0) _ _ M) as m;unfold ArithmeticQuantifierBlocks.raise in m;rewrite rename_subst_formula in m.
 pose proof(push n (e 0) _ _ P) as p;unfold ArithmeticQuantifierBlocks.raise in p;rewrite past_ren in p.
 pose proof(advance _ (act f e)(rn f d)b m p) as F.
 unfold instance in F;refine (eq_rect _ (derives _) F _ _).
 apply subst_formula_ext;intro i;unfold join;destruct (i <? n)eqn:E.
 - symmetry;apply ArithmeticGroundHornSyntax.lifts_before,Nat.ltb_lt,E.
 - apply Nat.ltb_ge in E;replace i with (n+(i-n)) at 2 by lia.
   rewrite ArithmeticGroundHornSyntax.lifts_after;destruct(i-n);reflexivity.
Qed.
Theorem all G e (M:derives G(subst_formula e A)) : derives G(All(prop(both n B)e)).
Proof.
 apply ArithmeticStrongInduction.course_of_values.
 - apply ArithmeticFiniteSetActions.substitution_bounded,bounded_and;apply alls_bounded,small.
 - pose proof(renaming _ _ S M) as m;rewrite rename_subst_formula in m.
   apply all_intro,imp_intro,and_intro;apply introduce;[apply under;exact m| |apply under;exact m|];
   unfold past,ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here.
Qed.
End Induction.
