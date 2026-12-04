(** The bounded induction predicate quantifies the cutoff, the active
    replacement and the two actual outputs of original substitutions. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticAdditionOrder ArithmeticCallBounds.
From ManuscriptObservationCost Require Import RowInduction Payment.
From ManuscriptSignedSubstitution Require Export Operand Answer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation rn:=rename_term.
Local Abbreviation mapenv:=RoundLogic.mapped. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Definition point e b N d s t n k u x y:=Imp(Eq N(Succ n))(Imp(active e n k u)
 (Imp(cut e k u s x)(Imp(cut e k u t y)(answer e b n d x y)))).
Definition goal e b N d s t:=alls 5(e 6)(point(mapenv(up 5)e)b(up 5 N)(up 5 d)(up 5 s)(up 5 t)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)).
Definition pattern b:=goal(fun i=>Var(4+i))b(Var 0)(Var 1)(Var 2)(Var 3).
Lemma point_sub e b N d s t n k u x y f:subst_formula f(point e b N d s t n k u x y)=
 point(mapenv(subst_term f)e)b(subst_term f N)(subst_term f d)(subst_term f s)(subst_term f t)(subst_term f n)
 (subst_term f k)(subst_term f u)(subst_term f x)(subst_term f y).
Proof. unfold point,cut;cbn[subst_formula];rewrite active_sub,!fact_subst,answer_sub;reflexivity. Qed.
Lemma point_ext e f b N d s t n k u x y(E:forall i,e i=f i):point e b N d s t n k u x y=point f b N d s t n k u x y.
Proof. unfold point,active,credit,cut,sc,answer,price,written,trace,Rewrite.row,RoundLogic.mapped;rewrite !E;reflexivity. Qed.
Lemma goal_sub e b N d s t f:subst_formula f(goal e b N d s t)=goal(mapenv(subst_term f)e)b(subst_term f N)(subst_term f d)(subst_term f s)(subst_term f t).
Proof. unfold goal;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up.
 f_equal;apply point_ext;intro;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma exact_at e b N d s t:subst_formula(with_fields[N;d;s;t]e)(pattern b)=goal e b N d s t.
Proof. unfold pattern;rewrite goal_sub;reflexivity. Qed.
Lemma small b:bounded(pattern b).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point;repeat apply bounded_imp;try constructor;try apply fact_bounded;try apply Answer.small.
 all:unfold active,sc,cut;repeat first[apply bounded_and|apply fact_bounded|constructor]. Qed.
Lemma read G e b N d s t n k u x y (I:derives G(goal e b N d s t))(fit:derives G(Le n(e 6)))
 (E:derives G(Eq N(Succ n)))(A:derives G(active e n k u))(L:derives G(cut e k u s x))(R:derives G(cut e k u t y)):
 derives G(answer e b n d x y).
Proof. pose(v:=fun j=>nth j[n;k;u;x;y]Zero).
 pose proof(ArithmeticUniversalBlocks.assigned 5 G (e 6) _ v ltac:(intros [|[|[|[|[|j]]]]] bound;try lia;first[exact fit|
 exact(Payment.within _ _ _ _ _ 0 L)|exact(Payment.within _ _ _ _ _ 1 L)|exact(Payment.within _ _ _ _ _ 3 L)|exact(Payment.within _ _ _ _ _ 3 R)]) I)as p.
 rewrite point_sub,!ArithmeticLocalAssignments.assign_up in p.
 change(derives G(point(mapenv(subst_term(ArithmeticLocalAssignments.assign 5 v))(mapenv(up 5)e))b N d s t n k u x y))in p.
 erewrite point_ext in p;[exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ p E)A)L)R)|intros;apply ArithmeticLocalAssignments.assign_up].
Qed.
Lemma intro G e b N d s t (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall n k u x y,
 derives J(Eq(rn f N)(Succ n))->derives J(active(mapenv(rn f)e)n k u)->
 derives J(cut(mapenv(rn f)e)k u(rn f s)x)->derives J(cut(mapenv(rn f)e)k u(rn f t)y)->
 derives J(answer(mapenv(rn f)e)b n(rn f d)x y)):derives G(goal e b N d s t).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 refine(go _ (fun i=>5+i) _ (Var 0)(Var 1)(Var 2)(Var 3)(Var 4) _ _ _ _);[intros A p;do 4 apply under;apply ArithmeticBoundedQuantifierBlocks.push,p|
 do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Print Assumptions read.
