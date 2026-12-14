(** The cutoff, replacement, endpoints and economic heights may all change
    on a recursive call. The same receiving tables are used throughout. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments
 ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation ArithmeticTermTowerBounds
 ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticEquality.
From ManuscriptObservationCost Require Import RowInduction Payment.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptPricedLift Require Profile.
From ManuscriptSignedSubstitution Require Import Operand Answer Write Spec.
From ManuscriptConversionSigned Require Ticket.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation rn:=rename_term.
Local Abbreviation mapenv:=RoundLogic.mapped. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition fees e u d r h:=And(Le u(Q r))(And(Le d(Q h))(Le(Profile.limit r h)(price e))).
Lemma fees_ren e u d r h f:rename_formula f(fees e u d r h)=fees(mapenv(rn f)e)(rn f u)(rn f d)(rn f r)(rn f h).
Proof. unfold fees,price;cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition point e b N d s t n k u x y r h:=Imp(Eq N(Succ n))(Imp(active e n k u)
 (Imp(cut e k u s x)(Imp(cut e k u t y)(Imp(fees e u d r h)(Ticket.packet e b n x y r h))))).
Definition goal e b N d s t:=alls 7(price e)(point(mapenv(up 7)e)b(up 7 N)(up 7 d)(up 7 s)(up 7 t)
 (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)).
Definition pattern b:=goal(fun i=>Var(4+i))b(Var 0)(Var 1)(Var 2)(Var 3).
Lemma point_sub e b N d s t n k u x y r h f:subst_formula f(point e b N d s t n k u x y r h)=
 point(mapenv(subst_term f)e)b(subst_term f N)(subst_term f d)(subst_term f s)(subst_term f t)(subst_term f n)
 (subst_term f k)(subst_term f u)(subst_term f x)(subst_term f y)(subst_term f r)(subst_term f h).
Proof. unfold point,cut,fees,price;cbn[subst_formula];rewrite active_sub,!fact_subst,Ticket.sub,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma point_ext e f b N d s t n k u x y r h(E:forall i,e i=f i):point e b N d s t n k u x y r h=point f b N d s t n k u x y r h.
Proof. unfold point,active,credit,cut,sc,fees,price,Ticket.packet,written,RoundLogic.mapped;rewrite !E;reflexivity. Qed.
Lemma goal_sub e b N d s t f:subst_formula f(goal e b N d s t)=goal(mapenv(subst_term f)e)b(subst_term f N)(subst_term f d)(subst_term f s)(subst_term f t).
Proof. unfold goal,price;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up,ArithmeticTermTowerBounds.iterate_subst.
 f_equal;apply point_ext;intro;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma exact_at e b N d s t:subst_formula(with_fields[N;d;s;t]e)(pattern b)=goal e b N d s t.
Proof. unfold pattern;rewrite goal_sub;reflexivity. Qed.
Lemma goal_ext e f b N d s t(E:forall i,e i=f i):goal e b N d s t=goal f b N d s t.
Proof. unfold goal,price;rewrite(E 14);f_equal;apply point_ext;intro;unfold mapenv;rewrite E;reflexivity. Qed.
Lemma goal_ren e b N d s t f:rename_formula f(goal e b N d s t)=goal(mapenv(rn f)e)b(rn f N)(rn f d)(rn f s)(rn f t).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,goal_sub,!ArithmeticSubstitutionComposition.term_variables.
 apply goal_ext;intro;apply ArithmeticSubstitutionComposition.term_variables. Qed.
Lemma small b:bounded(pattern b).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point;repeat apply bounded_imp;try constructor;try apply fact_bounded.
 all:unfold active,sc,cut,fees,Ticket.packet;repeat first[apply bounded_ex|apply fact_bounded|apply bounded_and|constructor]. Qed.
Lemma read G e b N d s t n k u x y r h (F:derives G(setup e))(I:derives G(goal e b N d s t))(fit:le G n(e 6))
 (E:derives G(Eq N(Succ n)))(A:derives G(active e n k u))(L:derives G(cut e k u s x))(R:derives G(cut e k u t y))
 (pr:derives G(fees e u d r h)):derives G(Ticket.packet e b n x y r h).
Proof.
 pose(v:=fun j=>nth j[n;k;u;x;y;r;h]Zero).
 pose(cap:=and_right _ _ _(and_right _ _ _ pr)).
 pose(rawfit:=transitive _ _ _ _ (Write.raw_bound _ _ F)(ArithmeticTermTowerBounds.increasing 32 G(e 14))).
 assert(local:le G(Profile.base r h)(price e)).
 { eapply transitive;[|exact cap]. eapply transitive;[apply (Physical.steps_grow 24)|apply (ArithmeticTermTowerBounds.increasing 2)]. }
 pose proof(ArithmeticUniversalBlocks.assigned 7 G (price e) _ v ltac:(
  intros [|[|[|[|[|[|[|j]]]]]]] bound;try lia;
  first[exact(transitive _ _ _ _ fit rawfit)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 L)rawfit)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 L)rawfit)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 3 L)rawfit)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 3 R)rawfit)|exact(transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right _ _ _)local)|
    exact(transitive _ _ _ _(Profile.raw _ _ _)local)]) I)as p.
 rewrite point_sub,!ArithmeticLocalAssignments.assign_up in p.
 change(derives G(point(mapenv(subst_term(ArithmeticLocalAssignments.assign 7 v))(mapenv(up 7)e))b N d s t n k u x y r h))in p.
 erewrite point_ext in p;[exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ p E)A)L)R)pr)|intros;apply ArithmeticLocalAssignments.assign_up].
Qed.
Lemma intro G e b N d s t (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall n k u x y r h,
 derives J(Eq(rn f N)(Succ n))->derives J(active(mapenv(rn f)e)n k u)->
 derives J(cut(mapenv(rn f)e)k u(rn f s)x)->derives J(cut(mapenv(rn f)e)k u(rn f t)y)->
 derives J(fees(mapenv(rn f)e)u(rn f d)r h)->derives J(Ticket.packet(mapenv(rn f)e)b n x y r h)):derives G(goal e b N d s t).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro.
 refine(go _ (fun i=>7+i) _ (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6) _ _ _ _ _);[intros B p;do 5 apply under;apply ArithmeticBoundedQuantifierBlocks.push,p|
 do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
